#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# VERIGROUND DeFi v0.1 — one-command Base Sepolia deployment.
#
# Deploys the full machine clearinghouse (token, keys, vault, guard, cds)
# with env-driven configuration, then verifies the wiring on-chain and
# writes a deployment record + a ready-to-source vg-proxy env file.
#
# Required environment:
#   DEPLOYER_KEY          0x… private key of the funded deployer
#                         (Base Sepolia faucet ETH; deployer becomes the
#                         initial GUARDIAN unless DEPLOY_GUARDIAN is set)
#   DEPLOY_SIGNER_ADDRESS 0x… the vg-proxy underwriter signer address
#                         (`GET /health` → signerAddress). NEVER the
#                         deterministic local-dev key on a live network.
#
# Optional environment (defaults in parentheses):
#   RPC_URL               (https://sepolia.base.org) — chain id MUST be 84532
#   DEPLOY_TOKEN_ADDRESS  (0x0 → deploys the VGUSD demo token) — live
#                         settlement token (USDC-style) instead
#   DEPLOY_GUARDIAN       (deployer) — the RBAC trust root
#   DEPLOY_SIGNER_EPOCH   (1)  — the epoch the proxy signs under
#   DEPLOY_SELF_FREEZE_THRESHOLD (500_000e18) — autonomous freeze threshold
#   DEPLOY_PAYOUT_WINDOW  (86400) — rolling window, seconds
#   DEPLOY_PAYOUT_PER_TX_BPS  (100) — per-tx cap, bps of vault TVL (1%)
#   DEPLOY_ROLLING_PAYOUT_BPS (500) — rolling cap, bps of TVL (5%)
#   EXTRA_FORGE_ARGS      ("" ) — e.g. verification flags for forge script
#
# Rehearsal: point RPC_URL at a local `anvil --chain-id 84532 --port 8545`
# and use an anvil funded key — the script is network-agnostic.
#
# Toolchains (exact prefixes, all project-local):
#   ELAN_HOME=/home/z/my-project/.elan          PATH+=/home/z/my-project/.elan/bin
#   RUSTUP_HOME=/home/z/my-project/.rustup      PATH+=/home/z/my-project/.cargo/bin
#   CARGO_HOME=/home/z/my-project/.cargo
#   Foundry 1.10.1 at /home/z/my-project/.foundry
# ---------------------------------------------------------------------------
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CONTRACTS="$REPO/contracts"

export ELAN_HOME="${ELAN_HOME:-/home/z/my-project/.elan}"
export RUSTUP_HOME="${RUSTUP_HOME:-/home/z/my-project/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/home/z/my-project/.cargo}"
export PATH="$ELAN_HOME/bin:$CARGO_HOME/bin:/home/z/my-project/.foundry:$PATH"

# Keep every forge/cast cache write inside the repository (repo-local HOME,
# seeded with the pinned solc 0.8.24 from sim/.demo-home).
DEPLOY_HOME="$REPO/deploy/.foundry-home"
mkdir -p "$DEPLOY_HOME/.local/share"
if [ ! -e "$DEPLOY_HOME/.local/share/svm" ] && [ -d "$REPO/sim/.demo-home/.local/share/svm" ]; then
    cp -r "$REPO/sim/.demo-home/.local/share/svm" "$DEPLOY_HOME/.local/share/svm"
fi
export HOME="$DEPLOY_HOME"

RPC_URL="${RPC_URL:-https://sepolia.base.org}"
DEPLOYER_KEY="${DEPLOYER_KEY:?DEPLOYER_KEY (funded private key, 0x…) must be set}"
DEPLOY_SIGNER_ADDRESS="${DEPLOY_SIGNER_ADDRESS:?DEPLOY_SIGNER_ADDRESS (vg-proxy /health signerAddress) must be set}"
DEPLOY_TOKEN_ADDRESS="${DEPLOY_TOKEN_ADDRESS:-0x0000000000000000000000000000000000000000}"
DEPLOY_GUARDIAN="${DEPLOY_GUARDIAN:-}"
DEPLOY_SIGNER_EPOCH="${DEPLOY_SIGNER_EPOCH:-1}"
DEPLOY_PAYOUT_PER_TX_BPS="${DEPLOY_PAYOUT_PER_TX_BPS:-100}"
DEPLOY_ROLLING_PAYOUT_BPS="${DEPLOY_ROLLING_PAYOUT_BPS:-500}"
DEPLOY_PAYOUT_WINDOW="${DEPLOY_PAYOUT_WINDOW:-86400}"
DEPLOY_SELF_FREEZE_THRESHOLD="${DEPLOY_SELF_FREEZE_THRESHOLD:-500000000000000000000000}"
EXTRA_FORGE_ARGS="${EXTRA_FORGE_ARGS:-}"

# vm.envOr reads the forge process environment — plain exports.
export DEPLOY_TOKEN_ADDRESS DEPLOY_SIGNER_ADDRESS DEPLOY_SIGNER_EPOCH
export DEPLOY_PAYOUT_PER_TX_BPS DEPLOY_ROLLING_PAYOUT_BPS
export DEPLOY_PAYOUT_WINDOW DEPLOY_SELF_FREEZE_THRESHOLD
if [ -n "$DEPLOY_GUARDIAN" ]; then export DEPLOY_GUARDIAN; fi

log()  { printf '[deploy] %s\n' "$*"; }
fail() { printf '[deploy][FAIL] %s\n' "$*" >&2; exit 1; }

# ---------------------------------------------------------------- pre-flight
log "toolchains"
command -v forge >/dev/null || fail "forge not found at /home/z/my-project/.foundry"
forge --version | head -1

log "target chain $RPC_URL"
CHAIN_ID_RAW="$(cast chain-id --rpc-url "$RPC_URL")" || fail "RPC unreachable: $RPC_URL"
CHAIN_ID_RAW="$(echo "$CHAIN_ID_RAW" | tail -1)"
case "$CHAIN_ID_RAW" in
    84532|0x14a34|0x14A34) log "chain id 84532 ✓" ;;
    8453|0x2105|0x210D) fail "chain id is $CHAIN_ID_RAW — that is BASE MAINNET. This script deploys the v0.2 audited wiring ONLY to Base Sepolia (84532); a mainnet cutover follows the runbook checklist (Safe multisig + KMS + fork dry-run), never this script." ;;
    1|0x1) fail "chain id is 1 — that is Ethereum mainnet. Refusing (see mainnet cutover checklist)." ;;
    *) fail "chain id is $CHAIN_ID_RAW, expected 84532 / 0x14a34 (Base Sepolia)" ;;
esac

log "pre-flight build + test suite (local, no broadcast)"
(cd "$CONTRACTS" && forge build) >/dev/null || fail "forge build failed"
(cd "$CONTRACTS" && forge test) | tail -1

# ---------------------------------------------------------------- deploy
log "broadcasting Deploy.s.sol"
DEPLOY_LOG="$REPO/deploy/.last-deploy.log"
(cd "$CONTRACTS" && forge script script/Deploy.s.sol \
    --broadcast --slow --rpc-url "$RPC_URL" \
    --private-key "$DEPLOYER_KEY" $EXTRA_FORGE_ARGS) > "$DEPLOY_LOG" 2>&1 \
    || { tail -40 "$DEPLOY_LOG"; fail "forge script failed (log: $DEPLOY_LOG)"; }

# Parse the stable console labels (pipefail-safe: a missing label yields
# an empty string that the explicit check below reports).
addr_of() { grep -E "^\s*$1\s*:\s*0x[0-9a-fA-F]{40}\s*$" "$DEPLOY_LOG" | tail -1 \
    | grep -oE "0x[0-9a-fA-F]{40}" || true; }
TOKEN="$(addr_of token)";       KEYS="$(addr_of keys)"
VAULT="$(addr_of vault)";       GUARD="$(addr_of guard)"
CDS="$(addr_of cds)"
[ -n "$TOKEN" ] && [ -n "$KEYS" ] && [ -n "$VAULT" ] && [ -n "$GUARD" ] && [ -n "$CDS" ] \
    || { grep -E "^\s*\w+\s*:" "$DEPLOY_LOG"; fail "could not parse deployment addresses"; }
log "deployed: token=$TOKEN keys=$KEYS vault=$VAULT guard=$GUARD cds=$CDS"

# ---------------------------------------------------------------- readback
PASS=0; FAIL=0
check() { # name, actual, expected
    if [ "$2" = "$3" ]; then PASS=$((PASS+1)); log "  ok: $1";
    else FAIL=$((FAIL+1)); log "  FAIL: $1 — got '$2' want '$3'"; fi
}
cast_hex() { { cast call "$1" "$2" ${3:-} --rpc-url "$RPC_URL" 2>/dev/null | tail -1; } || true; }
word_dec() { python3 -c "print(int('$(cast_hex "$@")', 16))"; }
addr_word() { printf '0x%024d%s' 0 "$(echo "$1" | sed 's/^0x//' | tr 'A-F' 'a-f')"; }
ONE="0x$(printf '%063d' 0)1"
ZERO="0x$(printf '%064d' 0)"

log "on-chain wiring readback"
# vault executor is exactly the deployed guard
check "vault.guard == guard" "$(cast_hex "$VAULT" 'guard()')" "$(addr_word "$GUARD")"

# the guard holds SETTLEMENT_ROLE on the key manager
ROLE_HEX="$(cast_hex "$KEYS" 'SETTLEMENT_ROLE()')"
check "keys.hasRole(SETTLEMENT_ROLE, guard)" \
    "$(cast_hex "$KEYS" 'hasRole(bytes32,address)' "$ROLE_HEX $GUARD")" "$ONE"

# the proxy signer is registered at the configured epoch
check "keys.isValidUnderwriter(signer, epoch)" \
    "$(cast_hex "$KEYS" 'isValidUnderwriter(address,uint64)' "$DEPLOY_SIGNER_ADDRESS $DEPLOY_SIGNER_EPOCH")" \
    "$ONE"

# risk caps wired as configured
check "guard.payoutPerTxCapBps"   "$(word_dec "$GUARD" 'payoutPerTxCapBps()')"   "$DEPLOY_PAYOUT_PER_TX_BPS"
check "guard.rollingPayoutCapBps" "$(word_dec "$GUARD" 'rollingPayoutCapBps()')" "$DEPLOY_ROLLING_PAYOUT_BPS"
check "guard.payoutWindowLength"  "$(word_dec "$GUARD" 'payoutWindowLength()')"  "$DEPLOY_PAYOUT_WINDOW"

# settlement not paused
check "guard.paused == false" "$(cast_hex "$GUARD" 'paused()')" "$ZERO"

# the settlement token is live code
TOKEN_CODE="$(cast code "$TOKEN" --rpc-url "$RPC_URL")"
if [ "$TOKEN_CODE" = "0x" ] || [ -z "$TOKEN_CODE" ]; then
    FAIL=$((FAIL+1)); log "  FAIL: token has no code"
else
    PASS=$((PASS+1)); log "  ok: token is deployed code"
fi

# ---------------------------------------------------------------- record
STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
RECORD="$REPO/deploy/records/deploy-$STAMP.md"
mkdir -p "$(dirname "$RECORD")"
# Transaction hashes: authoritative from the broadcast JSON, with the
# console log as fallback (pipefail-safe in both).
TX_HASHES="$(python3 - "$CONTRACTS/broadcast/Deploy.s.sol/84532/run-latest.json" <<'PY' || true
import json, sys
try:
    with open(sys.argv[1]) as f:
        d = json.load(f)
    for t in d.get("transactions", []):
        if t.get("hash"):
            print("  -", t["hash"])
except Exception:
    pass
PY
)"
if [ -z "$TX_HASHES" ]; then
    TX_HASHES="$(grep -oE "transactionHash '0x[0-9a-fA-F]{64}'" "$DEPLOY_LOG" 2>/dev/null \
        | grep -oE "0x[0-9a-fA-F]{64}" | sed 's/^/  - /' || true)"
fi
cat > "$RECORD" <<EOF
# VERIGROUND DeFi v0.1 — deployment record $STAMP

- rpc: \`$RPC_URL\` (chain id 84532 — Base Sepolia)
- deployed contracts:
  - token: \`$TOKEN\` $([ "$DEPLOY_TOKEN_ADDRESS" != "0x0000000000000000000000000000000000000000" ] && echo "(pre-existing settlement token)" || echo "(fresh VGUSD demo token)")
  - keys (UnderwriterKeyManager): \`$KEYS\`
  - vault (PrimeCreditVault): \`$VAULT\`
  - guard (ParametricGuard, EIP-712 verifyingContract): \`$GUARD\`
  - cds (AgentCDSMarket): \`$CDS\`
- configuration:
  - underwriter signer: \`$DEPLOY_SIGNER_ADDRESS\` @ epoch $DEPLOY_SIGNER_EPOCH
  - guardian: \`${DEPLOY_GUARDIAN:-<deployer>}\`
  - per-tx payout cap: $DEPLOY_PAYOUT_PER_TX_BPS bps of TVL
  - rolling payout cap: $DEPLOY_ROLLING_PAYOUT_BPS bps of TVL
  - payout window: $DEPLOY_PAYOUT_WINDOW s
  - self-freeze threshold: $DEPLOY_SELF_FREEZE_THRESHOLD (token units)
- post-deploy readback: $PASS passed, $FAIL failed
- transactions:
$TX_HASHES

## vg-proxy environment (source this for the airlock)
\`\`\`bash
export VG_LISTEN=127.0.0.1:8547
export VG_CHAIN_ID=84532
export VG_VERIFYING_CONTRACT=$GUARD
export VG_SIGNER_EPOCH=$DEPLOY_SIGNER_EPOCH
export VG_SIGNER_KEY=<the private key of $DEPLOY_SIGNER_ADDRESS — NEVER the dev key>
export VG_WHITELISTED_TOKENS=$TOKEN
export VG_WHITELISTED_ROUTERS=<approved router addresses, comma-separated>
export VG_REFUSALS_FILE=/var/log/veriground/refusals.jsonl
\`\`\`
EOF
log "record written: $RECORD"

if [ "$FAIL" -gt 0 ]; then
    fail "$FAIL readback check(s) failed — see above; record kept at $RECORD"
fi
log "SUCCESS — $PASS checks passed. Next: docs/DEPLOYMENT.md §3 (fund tranches, start vg-proxy)."
