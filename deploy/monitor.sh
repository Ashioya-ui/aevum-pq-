#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# VERIGROUND DeFi — live monitor (read-only, zero-cost).
#
# Wraps deploy/post_deploy_check.sh on a schedule and appends a one-line
# status per probe to deploy/monitor.log. Non-zero exit = wiring drift —
# wire this to your alerting (free options: a GitHub Actions cron, a
# Render cron job on the free tier, or any uptime pinger that can run a
# script). Pause FIRST (docs/DEPLOYMENT.md §6) if any check fails twice.
#
# Usage:  bash deploy/monitor.sh <interval-seconds>   (default: 300)
#
# v0.2 Aevum: also probes the WOTS+ one-time leaf budget when
# VG_PQ_STATE_FILE (the vg-proxy state snapshot) is set — alerts when
# pq_leaves_remaining < 100 (rotate the PQ epoch before it runs out).
# ---------------------------------------------------------------------------
set -uo pipefail

INTERVAL="${1:-300}"
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RPC_URL="${RPC_URL:-https://sepolia.base.org}"
LOG="$REPO/deploy/monitor.log"
VG_PQ_STATE_FILE="${VG_PQ_STATE_FILE:-}"
PQ_LEAF_ALERT_THRESHOLD="${PQ_LEAF_ALERT_THRESHOLD:-100}"

export PATH="/home/z/.foundry/bin:/home/z/.cargo/bin:$PATH"

log() { printf '%s [%s] %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "monitor" "$*" | tee -a "$LOG"; }

# WOTS+ leaf budget from the vg-proxy state snapshot (crash-safe cursor).
pq_leaves_remaining() {
    [ -n "$VG_PQ_STATE_FILE" ] && [ -f "$VG_PQ_STATE_FILE" ] || return 1
    python3 - "$VG_PQ_STATE_FILE" <<'PYEOF2'
import json, sys
try:
    snap = json.load(open(sys.argv[1]))
    pq = snap.get("pq") or {}
    leaf = int(pq.get("leafIndex", "0"))
    print(max(0, 1024 - leaf))
except Exception:
    sys.exit(1)
PYEOF2
}

log "starting (interval ${INTERVAL}s, rpc $RPC_URL, pq-state ${VG_PQ_STATE_FILE:-none})"
failures=0
while true; do
    if (cd "$REPO" && RPC_URL="$RPC_URL" bash deploy/post_deploy_check.sh >/dev/null 2>&1); then
        failures=0
        log "ok — wiring green"
    else
        failures=$((failures + 1))
        log "FAIL($failures) — post_deploy_check failed; inspect manually: RPC_URL=$RPC_URL bash deploy/post_deploy_check.sh"
        [ "$failures" -ge 2 ] && log "ALERT — two consecutive failures: consider guard.setPaused(true) (see docs/DEPLOYMENT.md §6)"
    fi
    # WOTS+ epoch rotation warning: fewer than 100 one-time leaves left.
    if REM="$(pq_leaves_remaining 2>/dev/null)"; then
        [ -n "$REM" ] || REM=1024
        if [ "$REM" -lt "$PQ_LEAF_ALERT_THRESHOLD" ]; then
            log "ALERT — pq_leaves_remaining=$REM < $PQ_LEAF_ALERT_THRESHOLD: rotate the PQ epoch (vg-proxy rotatePQRoot + keys.rotatePQRoot) BEFORE the budget runs out"
        else
            log "pq ok — leaves remaining: $REM/1024"
        fi
    fi
    sleep "$INTERVAL"
done
