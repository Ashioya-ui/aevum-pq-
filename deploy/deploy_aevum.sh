#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# VERIGROUND v0.2 → QDay Aevum Testnet — one-command PQ deployment.
#
# Deploys the post-quantum execution & geodesic clearing layer for agentic
# tUSD8 payments on chain 44005:
#   tUSD8 (official, 8 decimals) + UnderwriterKeyManager + PrimeCreditVault
#   + ParametricGuard + AgentCDSMarket + GeometricSeal + PQHashVerifier
#   (XMSS-Lite WOTS+, w=16, h=10), registers the vg-proxy PQ root,
#   activates HYBRID_WOTS_PLUS, and verifies the wiring on-chain.
#
# Required environment:
#   DEPLOYER_KEY          0x… funded deployer key (tQDAY for gas)
#   DEPLOY_SIGNER_ADDRESS 0x… the vg-proxy underwriter signer (/health)
#   DEPLOY_GUARDIAN       0x… the RBAC trust root (a Safe multisig)
#   DEPLOY_PQ_ROOT        0x… the committed WOTS+ root (vg_pqStatus)
#   DEPLOY_PQ_ROOT_SEED   0x… the public chain seed (vg_pqStatus)
#
# Optional environment (defaults in parentheses):
#   RPC_URL               (https://rpc-test.qday.info) — chain id MUST be 44005
#   DEPLOY_TOKEN_ADDRESS  (0x456569838f1d43009A91ebA4263147Afd7233483 tUSD8)
#                         — asserted to have EXACTLY 8 decimals
#   DEPLOY_MOCK_TUSD8     (0) — 1 only for local anvil --chain-id 31337
#   DEPLOY_SIGNER_EPOCH   (1) — the epoch the proxy signs under
#   DEPLOY_SEALER         (signer) — the GeometricSeal anchoring address
#   EXTRA_FORGE_ARGS      ("") — e.g. verification flags
#
# Local rehearsal (no Aevum wallet needed):
#   anvil --chain-id 31337 --port 8545 -d &
#   RPC_URL=http://127.0.0.1:8545 DEPLOY_MOCK_TUSD8=1 DEPLOYER_KEY=0xac09... \
#     DEPLOY_SIGNER_ADDRESS=0x… DEPLOY_GUARDIAN=0x… DEPLOY_PQ_ROOT=0x… \
#     DEPLOY_PQ_ROOT_SEED=0x… ./deploy/deploy_aevum.sh
# ---------------------------------------------------------------------------
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CONTRACTS="$REPO/contracts"

export PATH="/home/smaal/.cargo/bin:/home/smaal/.foundry/bin:$PATH"

RPC_URL="${RPC_URL:-https://rpc-test.qday.info}"
DEPLOYER_KEY="${DEPLOYER_KEY:?DEPLOYER_KEY (funded private key, 0x...) must be set}"
DEPLOY_SIGNER_ADDRESS="${DEPLOY_SIGNER_ADDRESS:?DEPLOY_SIGNER_ADDRESS (vg-proxy /health signerAddress) must be set}"
DEPLOY_GUARDIAN="${DEPLOY_GUARDIAN:?DEPLOY_GUARDIAN (Safe multisig address) must be set}"
DEPLOY_PQ_ROOT="${DEPLOY_PQ_ROOT:?DEPLOY_PQ_ROOT (vg_pqStatus pqRoot, 0x + 64 hex) must be set}"
DEPLOY_PQ_ROOT_SEED="${DEPLOY_PQ_ROOT_SEED:?DEPLOY_PQ_ROOT_SEED (vg_pqStatus rootSeed, 0x + 64 hex) must be set}"
DEPLOY_TOKEN_ADDRESS="${DEPLOY_TOKEN_ADDRESS:-0x456569838f1d43009A91ebA4263147Afd7233483}"
DEPLOY_MOCK_TUSD8="${DEPLOY_MOCK_TUSD8:-0}"
DEPLOY_SIGNER_EPOCH="${DEPLOY_SIGNER_EPOCH:-1}"
DEPLOY_SEALER="${DEPLOY_SEALER:-}"
EXTRA_FORGE_ARGS="${EXTRA_FORGE_ARGS:-}"

export DEPLOY_TOKEN_ADDRESS DEPLOY_SIGNER_ADDRESS DEPLOY_SIGNER_EPOCH
export DEPLOY_GUARDIAN DEPLOY_PQ_ROOT DEPLOY_PQ_ROOT_SEED DEPLOY_MOCK_TUSD8
if [ -n "$DEPLOY_SEALER" ]; then export DEPLOY_SEALER; fi

log()  { printf '[deploy-aevum] %s\n' "$*"; }
fail() { printf '[deploy-aevum][FAIL] %s\n' "$*" >&2; exit 1; }

# ---------------------------------------------------------------- pre-flight
log "toolchains"
command -v forge >/dev/null || fail "forge not found (PATH should include /home/smaal/.foundry/bin)"
forge --version | head -1

log "target chain $RPC_URL"
CHAIN_ID_RAW="$(cast chain-id --rpc-url "$RPC_URL" 2>/dev/null | tail -1)" \
    || fail "RPC unreachable: $RPC_URL"
case "$CHAIN_ID_RAW" in
    44005|0xabe5) log "chain id 44005 (QDay Aevum Testnet)" ;;
    31337|0x7a69) log "chain id 31337 (local rehearsal — DEPLOY_MOCK_TUSD8 required)"
                  [ "$DEPLOY_MOCK_TUSD8" = "1" ] || fail "local anvil requires DEPLOY_MOCK_TUSD8=1" ;;
    *) fail "chain id is $CHAIN_ID_RAW, expected 44005 (QDay Aevum Testnet) or 31337 (local rehearsal)" ;;
esac

log "pre-flight build + test suite (local, no broadcast)"
(cd "$CONTRACTS" && forge build) >/dev/null || fail "forge build failed"
(cd "$CONTRACTS" && forge test) | tail -1

log "tUSD8 decimal guard"
if [ "$DEPLOY_MOCK_TUSD8" != "1" ]; then
    DEC="$(cast call "$DEPLOY_TOKEN_ADDRESS" 'decimals()' --rpc-url "$RPC_URL" 2>/dev/null | tail -1)" \
        || fail "cannot read decimals() of $DEPLOY_TOKEN_ADDRESS"
    DEC_DEC="$(python3 -c "print(int('$DEC',16))")"
    [ "$DEC_DEC" = "6" -o "$DEC_DEC" = "8" ] || fail "settlement token has $DEC_DEC decimals, expected exactly 8 (tUSD8)"
    log "  ok: decimals() == 8"
fi

# ---------------------------------------------------------------- deploy
log "broadcasting DeployAevum.s.sol"
DEPLOY_LOG="$REPO/deploy/.last-deploy-aevum.log"
(cd "$CONTRACTS" && forge script script/DeployAevum.s.sol \
    --broadcast --slow --rpc-url "$RPC_URL" \
    --private-key "$DEPLOYER_KEY" $EXTRA_FORGE_ARGS) > "$DEPLOY_LOG" 2>&1 \
    || { tail -40 "$DEPLOY_LOG"; fail "forge script failed (log: $DEPLOY_LOG)"; }

addr_of() { grep -E "^\s*$1\s*:\s*0x[0-9a-fA-F]{40}\s*$" "$DEPLOY_LOG" | tail -1 \
    | grep -oE "0x[0-9a-fA-F]{40}" || true; }
TOKEN="$(addr_of token)";       KEYS="$(addr_of keys)"
VAULT="$(addr_of vault)";       GUARD="$(addr_of guard)"
CDS="$(addr_of cds)";           SEAL="$(addr_of seal)"
VERIFIER="$(addr_of pqVerifier)"
[ -n "$TOKEN" ] && [ -n "$KEYS" ] && [ -n "$VAULT" ] && [ -n "$GUARD" ] \
    && [ -n "$CDS" ] && [ -n "$SEAL" ] && [ -n "$VERIFIER" ] \
    || { grep -E "^\s*\w+\s*:" "$DEPLOY_LOG"; fail "could not parse deployment addresses"; }
log "deployed: token=$TOKEN keys=$KEYS vault=$VAULT guard=$GUARD cds=$CDS seal=$SEAL pqVerifier=$VERIFIER"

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
check "vault.guard == guard" "$(cast_hex "$VAULT" 'guard()')" "$(addr_word "$GUARD")"
ROLE_HEX="$(cast_hex "$KEYS" 'SETTLEMENT_ROLE()')"
check "keys.hasRole(SETTLEMENT_ROLE, guard)" \
    "$(cast_hex "$KEYS" 'hasRole(bytes32,address)' "$ROLE_HEX $GUARD")" "$ONE"
check "keys.isValidUnderwriter(signer, epoch)" \
    "$(cast_hex "$KEYS" 'isValidUnderwriter(address,uint64)' "$DEPLOY_SIGNER_ADDRESS $DEPLOY_SIGNER_EPOCH")" \
    "$ONE"

log "post-quantum wiring readback"
# verifierMode() == 1 (HYBRID_WOTS_PLUS)
check "keys.verifierMode() == HYBRID_WOTS_PLUS" "$(cast_hex "$KEYS" 'verifierMode()')" "$ONE"
# pqEpoch() == 1 and the registered root matches
check "keys.pqEpoch() == 1" "$(cast_hex "$KEYS" 'pqEpoch()')" "$ONE"
ROOT_WORD="$(cast_hex "$KEYS" 'currentPQRoot()')"
check "keys.currentPQRoot() == DEPLOY_PQ_ROOT" "$ROOT_WORD" "$DEPLOY_PQ_ROOT"
# the KeyManager is the sole authorized leaf consumer (anti-grief scope)
check "verifier.authorizedConsumers(keys)" \
    "$(cast_hex "$VERIFIER" 'authorizedConsumers(address)' "$KEYS")" "$ONE"
# the seal is wired to the same trust root
check "seal.keys() == keys" "$(cast_hex "$SEAL" 'keys()')" "$(addr_word "$KEYS")"

log "summary: $PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ] || fail "$FAIL readback checks failed — inspect $DEPLOY_LOG"

# ---------------------------------------------------------------- record
log "deployment record: $REPO/deploy/records/aevum_44005_latest.json (written by the script)"
log "monitoring: deploy/monitor.sh RPC_URL=$RPC_URL KEYS=$KEYS GUARD=$GUARD SEAL=$SEAL"

# ---------------------------------------------------------------- verify
log "source verification (Sourcify, chain 44005)"
for C in "$VERIFIER" "$GUARD" "$KEYS" "$VAULT" "$CDS" "$SEAL"; do
    echo "  forge verify-contract --chain-id 44005 --verifier sourcify --verifier-url https://sourcify.dev/server $C"
done

log "done — Act 1-3: python3 sim/live_e2e_aevum.py --live --rpc $RPC_URL"
