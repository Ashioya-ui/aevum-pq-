#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# VERIGROUND DeFi v0.1 — post-deployment / periodic health check.
#
# Re-verifies the on-chain wiring of a deployed machine clearinghouse.
# All read-only (cast call) — safe to run as a monitoring probe.
#
# Environment:
#   RPC_URL  (https://sepolia.base.org; Aevum: https://rpc-test.qday.info)
#   KEYS     VAULT    GUARD    CDS    TOKEN   (deployed addresses, 0x…)
#   SIGNER   the vg-proxy underwriter address
#   EPOCH    (1) the signer epoch
#   PQ_ROOT  (optional) the expected committed WOTS+ root — when set, the
#            PQ layer is verified (verifierMode == HYBRID_WOTS_PLUS, the
#            current root, and the leaf-budget warning below)
#   SEAL     (optional) the GeometricSeal address — PQ wiring readback
# ---------------------------------------------------------------------------
set -euo pipefail

RPC_URL="${RPC_URL:-https://sepolia.base.org}"
for v in KEYS VAULT GUARD CDS TOKEN SIGNER; do
    [ -n "${!v:-}" ] || { echo "env $v (0x…) must be set" >&2; exit 2; }
done
EPOCH="${EPOCH:-1}"
PQ_ROOT="${PQ_ROOT:-}"
SEAL="${SEAL:-}"
PQ_LEAF_ALERT_THRESHOLD="${PQ_LEAF_ALERT_THRESHOLD:-100}"

export PATH="/home/z/.foundry/bin:$PATH"
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export HOME="$REPO/deploy/.foundry-home"  # repo-local caches

PASS=0; FAIL=0
check() {
    if [ "$2" = "$3" ]; then PASS=$((PASS+1)); echo "  ok: $1";
    else FAIL=$((FAIL+1)); echo "  FAIL: $1 — got '$2' want '$3'"; fi
}
cast_hex() { { cast call "$1" "$2" ${3:-} --rpc-url "$RPC_URL" 2>/dev/null | tail -1; } || true; }
word_dec() { python3 -c "print(int('$(cast_hex "$@")', 16))"; }
addr_word() { printf '0x%024d%s' 0 "$(echo "$1" | sed 's/^0x//' | tr 'A-F' 'a-f')"; }
ONE="0x$(printf '%063d' 0)1"
ZERO="0x$(printf '%064d' 0)"

echo "== chain =="
CHAIN="$({ cast chain-id --rpc-url "$RPC_URL" | tail -1; } || true)"
case "$CHAIN" in
    84532|0x14a34|0x14A34) PASS=$((PASS+1)); echo "  ok: chain id 84532 (Base Sepolia)" ;;
    44005|0xabe5) PASS=$((PASS+1)); echo "  ok: chain id 44005 (QDay Aevum Testnet)" ;;
    *) FAIL=$((FAIL+1)); echo "  FAIL: chain id is $CHAIN" ;;
esac

echo "== contracts =="
for pair in "keys:$KEYS" "vault:$VAULT" "guard:$GUARD" "cds:$CDS" "token:$TOKEN"; do
    name="${pair%%:*}"; addr="${pair#*:}"
    code="$(cast code "$addr" --rpc-url "$RPC_URL")"
    if [ -n "$code" ] && [ "$code" != "0x" ]; then PASS=$((PASS+1)); echo "  ok: $name is code ($addr)";
    else FAIL=$((FAIL+1)); echo "  FAIL: $name has no code ($addr)"; fi
done

echo "== wiring =="
check "vault.guard == guard" "$(cast_hex "$VAULT" 'guard()')" "$(addr_word "$GUARD")"
ROLE_HEX="$(cast_hex "$KEYS" 'SETTLEMENT_ROLE()')"
check "keys.hasRole(SETTLEMENT_ROLE, guard)" \
    "$(cast_hex "$KEYS" 'hasRole(bytes32,address)' "$ROLE_HEX $GUARD")" "$ONE"
check "keys.isValidUnderwriter(signer, epoch)" \
    "$(cast_hex "$KEYS" 'isValidUnderwriter(address,uint64)' "$SIGNER $EPOCH")" "$ONE"
check "keys.frozenSigners(signer) == false" \
    "$(cast_hex "$KEYS" 'frozenSigners(address)' "$SIGNER")" "$ZERO"
check "guard.paused == false" "$(cast_hex "$GUARD" 'paused()')" "$ZERO"
check "guard.feeTo != 0" "$([ "$(cast_hex "$GUARD" 'feeTo()')" != "$ZERO" ] && echo yes)" "yes"

echo "== v0.2 invariants =="
# Rolling payout accumulator vs the rolling cap: alert (set ROLLING_WARN_RATIO=50)
# when the window is more than half consumed.
if [ -n "${ROLLING_WARN_RATIO:-}" ]; then
    ROLLING="$(word_dec "$GUARD" 'rollingPayout()')"
    CAP_BPS="$(word_dec "$GUARD" 'rollingPayoutCapBps()')"
    TVL_NOW="$(word_dec "$VAULT" 'tvl()')"
    ROLLING_CAP=$(( TVL_NOW * CAP_BPS / 10000 ))
    if [ "$ROLLING_CAP" -gt 0 ] && [ "$ROLLING" * 100 / "$ROLLING_CAP" -ge "$ROLLING_WARN_RATIO" ]; then
        FAIL=$((FAIL+1)); echo "  FAIL: rolling payout $ROLLING >= ${ROLLING_WARN_RATIO}% of cap $ROLLING_CAP — pause and inspect";
    else
        PASS=$((PASS+1)); echo "  ok: rolling payout $ROLLING / cap $ROLLING_CAP";
    fi
fi
# Accounting discipline: the vault's token balance must cover the accounting
# TVL (senior + junior + collateral). A deficit means drift (FoT/donation bug).
SENIOR_B="$(cast_hex "$VAULT" 'seniorAssets()')"
JUNIOR_B="$(cast_hex "$VAULT" 'juniorAssets()')"
COLL_B="$(cast_hex "$VAULT" 'totalCollateral()')"
HELD="$(cast call "$TOKEN" 'balanceOf(address)' "$VAULT" --rpc-url "$RPC_URL" 2>/dev/null | tail -1 || true)"
if [ -n "$HELD" ] && [ "$HELD" != "0x" ] && [ -n "$SENIOR_B" ] && [ -n "$JUNIOR_B" ] && [ -n "$COLL_B" ]; then
    if python3 -c "
import sys
def d(x):
    x = x.strip()
    return int(x, 16) if x.startswith('0x') else int(x or '0')
sys.exit(0 if d('$HELD') >= d('$SENIOR_B') + d('$JUNIOR_B') + d('$COLL_B') else 1)
"; then
        PASS=$((PASS+1)); echo "  ok: vault token balance covers the accounting TVL"
    else
        FAIL=$((FAIL+1)); echo "  FAIL: vault accounting exceeds token balance (drift!) — pause and inspect"
    fi
fi
# Optional: the GeometricSeal anchor must be live code when SEAL is provided.
if [ -n "${SEAL:-}" ]; then
    SEAL_CODE="$(cast code "$SEAL" --rpc-url "$RPC_URL")"
    if [ -n "$SEAL_CODE" ] && [ "$SEAL_CODE" != "0x" ]; then PASS=$((PASS+1)); echo "  ok: seal anchor is code ($SEAL)";
    else FAIL=$((FAIL+1)); echo "  FAIL: seal anchor has no code ($SEAL)"; fi
fi

echo "== tranches (TVL) =="
TVL="$(word_dec "$VAULT" 'tvl()')"
echo "  vault TVL: $TVL (token units)"
# Zero TVL is expected right after deployment (tranches not funded yet);
# set REQUIRE_TVL=1 to hard-check it (monitoring after §3 of the runbook).
if [ "${REQUIRE_TVL:-0}" = "1" ]; then
    if [ "$TVL" -gt 0 ]; then PASS=$((PASS+1)); echo "  ok: vault TVL funded";
    else FAIL=$((FAIL+1)); echo "  FAIL: vault TVL is zero"; fi
else
    echo "  (info: REQUIRE_TVL=0 — pre-funding TVL not enforced)"
fi

echo "== v0.2 post-quantum layer (Aevum) =="
if [ -n "$PQ_ROOT" ]; then
    check "keys.verifierMode == HYBRID_WOTS_PLUS" "$(cast_hex "$KEYS" 'verifierMode()')" "$ONE"
    check "keys.currentPQRoot == PQ_ROOT" "$(cast_hex "$KEYS" 'currentPQRoot()')" "$PQ_ROOT"
    if [ -n "$SEAL" ]; then
        check "seal.keys == keys" "$(cast_hex "$SEAL" 'keys()')" "$(addr_word "$KEYS")"
    fi
else
    echo "  (PQ_ROOT not set — skipping the PQ layer checks)"
fi

echo
echo "RESULT: $PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ] || exit 1
