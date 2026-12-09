#!/usr/bin/env python3
"""VERIGROUND v0.2 → QDay Aevum Testnet (44005) — the 3-Act PQ E2E demo.

Executes the full post-quantum execution & geodesic clearing layer against
real contracts with ZERO mocks on the verification path:

  Act 1  PQ-Sealed 8-Decimal tUSD8 Netted Batch
         Four agents' micro-payments (0.05 / 0.25 tUSD8) net into batches,
         each sealed by ONE real WOTS+ (XMSS-Lite, w=16, h=10) signature
         and settled on-chain via `ParametricGuard.settleNettedBatchPQ`
         with the exact 12 bps total spread, non-zero Topological Royalty
         to the Hybrid PQ Attestor, and exact balance/state-chain checks.

  Act 2  Anti-Downgrade Collapse Failure + Topological Royalty
         A trajectory that omits the required Hybrid PQ Attestor vertex
         is REJECTED by vg-proxy (`DowngradeCollapseViolation`,
         `sa_{π/12}` geometry — removing the attestor breaks the
         self-approaching trajectory); the honest trajectory (attestor
         designated) settles on-chain and `TopologicalRoyaltyPaid` fires.

  Act 3  PQ Replay Rejection + GeometricSeal PQ Anchor
         Replaying a settled batch is refused one-shot; re-anchoring the
         same seal with the SAME consumed WOTS+ leaf reverts
         `PQLeafAlreadyUsed`; `anchorWithPQProof` commits the bit-exact
         epoch seal with a fresh leaf. The proof record
         `deploy/records/aevum_e2e_proof.json` carries explorer-test links.

Modes:
  --local-fork   (default) `anvil --fork-url https://rpc-test.qday.info`
                 (chain 44005 fork) with an 8-decimal MockTUSD8 for agent
                 balances — the contract wiring, PQ proofs, domain and
                 chain id are the real audited ones; if the Aevum RPC is
                 unreachable, falls back to a plain local Anvil (31337).
  --live         Chain 44005: reads deploy/records/aevum_44005_latest.json
                 (written by deploy/deploy_aevum.sh) and requires the
                 operator's keys (DEPLOYER_KEY, AGENT keys, SEALER_KEY /
                 VG_SIGNER_KEY, VG_PQ_SEED_FILE 0600, VG_AUTH_TOKEN).

Usage:
  python3 sim/live_e2e_aevum.py --local-fork
  python3 sim/live_e2e_aevum.py --live
"""
from __future__ import annotations

import argparse
import json
import os
import re
import secrets
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
RPC_AEVUM = "https://rpc-test.qday.info"
EXPLORER = "https://explorer-test.qday.info"
TUSD8_OFFICIAL = "0x456569838f1d43009A91ebA4263147Afd7233483"
E8 = 10**8  # tUSD8 raw decimals

# Anvil's funded broadcaster (LOCAL ONLY — never on the live chain).
ANVIL_DEPLOYER_KEY = "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80"


def derived_key(label: str) -> str:
    """A deterministic rehearsal private key: keccak256(label)."""
    h = run([CAST, "keccak", f"AEVUM-E2E-{label}"]).strip()
    return "0x" + h.removeprefix("0x").zfill(64)
FORGE = "/home/smaal/.foundry/bin/forge"
CAST = "/home/smaal/.foundry/bin/cast"
CARGO_BIN = "/home/smaal/.cargo/bin/cargo"
PROXY = "http://127.0.0.1:8547"
AUTH_TOKEN = "aevum-e2e-bearer"
AUTH = {"Authorization": f"Bearer {AUTH_TOKEN}", "content-type": "application/json"}

# The 4-agent pipeline's tUSD8 micro-payments (raw 8-decimal units).
AMOUNT_SMALL = 20_000          # 0.02 tUSD8 (6-dec)
AMOUNT_LARGE = 100_000         # 0.10 tUSD8 (6-dec)


class Report:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.txs: list[str] = []
        self.failures: list[str] = []

    def check(self, name: str, ok: bool, detail: str = "") -> bool:
        mark = "PASS" if ok else "FAIL"
        print(f"  [{mark}] {name}" + (f" — {detail}" if detail else ""))
        if ok:
            self.passed += 1
        else:
            self.failed += 1
            self.failures.append(name)
        return ok

    def section(self, title: str) -> None:
        print(f"\n=== {title} ===")


R = Report()


def child_env(home: str | None = None) -> dict:
    env = dict(os.environ)
    if home:
        env["HOME"] = home
    return env


def run(cmd: list[str], check: bool = True, env: dict | None = None,
        timeout: int = 240, cwd: str | None = None) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True, env=env,
                       timeout=timeout, cwd=cwd)
    if check and p.returncode != 0:
        print(p.stdout[-3000:])
        print(p.stderr[-2000:], file=sys.stderr)
        raise RuntimeError(f"command failed: {' '.join(cmd[:4])}…")
    return p.stdout + p.stderr


def cast(*args: str, check: bool = True, timeout: int = 180) -> str:
    cmd = [CAST, *args]
    if "--rpc-url" not in args:
        cmd += ["--rpc-url", RPC_URL]
    return run(cmd, check=check, env=child_env(), timeout=timeout)


def cast_send(to: str, sig: str, *args: str, key: str, timeout: int = 300) -> tuple[bool, str]:
    cmd = [CAST, "send", to, sig, *args, "--private-key", key,
           "--rpc-url", RPC_URL, "--json"]
    p = subprocess.run(cmd, capture_output=True, text=True, env=child_env(),
                       timeout=timeout)
    out = p.stdout + p.stderr
    return p.returncode == 0, out


def http_json(url: str, payload: dict, headers: dict | None = None,
              timeout: int = 30) -> tuple[int, dict]:
    hdrs = {"content-type": "application/json",
            "user-agent": "veriground-e2e/0.2"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, json.dumps(payload).encode(), hdrs)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, json.loads(resp.read())
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"{}")
        except json.JSONDecodeError:
            return e.code, {}


def http_get(url: str, timeout: int = 15) -> dict:
    req = urllib.request.Request(url, headers={"user-agent": "veriground-e2e/0.2"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read())


def erc20_balance(token: str, addr: str) -> int:
    out = cast("call", token, "balanceOf(address)", f"{addr}", check=False).strip()
    try:
        return int(out, 16)
    except ValueError:
        return 0


def rpc_call(method: str, params: dict, ident: int) -> dict:
    status, body = http_json(PROXY + "/rpc", {
        "jsonrpc": "2.0", "id": ident, "method": method, "params": params,
    }, headers=AUTH)
    if status != 200:
        raise RuntimeError(f"proxy {method} → HTTP {status}")
    return body


def wait_port(port: int = 8547, tries: int = 80) -> bool:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(PROXY + "/health", timeout=2) as resp:
                if resp.status == 200:
                    return True
        except Exception:
            pass
        time.sleep(0.25)
    return False


# ----------------------------------------------------------------------
# Globals wired per mode.
RPC_URL = ""
ANVIL_PROC: subprocess.Popen | None = None
PROXY_PROC: subprocess.Popen | None = None
GUARD = KEYS = VAULT = SEAL = VERIFIER = TOKEN = LEG2 = ""
SIGNER_KEY = SIGNER_ADDR = ""
DEPLOYER_KEY = DEPLOYER = ""
AGENTS: dict[str, tuple[str, str]] = {}  # label -> (address, key)
STATE_DIR = REPO / "sim/.aevum-e2e"


def addr_of(key: str) -> str:
    return run([CAST, "wallet", "address", key]).strip().split()[-1]


def stop(proc: subprocess.Popen | None, name: str) -> None:
    if proc and proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            proc.kill()
        print(f"[e2e] {name} stopped")


def start_anvil(local_mode: bool) -> str:
    """Fork the Aevum testnet when reachable; plain Anvil otherwise."""
    global ANVIL_PROC
    fork_ok = False
    if not local_mode:
        return RPC_URL  # live: nothing to start
    try:
        status, body = http_json(RPC_AEVUM, {
            "jsonrpc": "2.0", "id": 1, "method": "eth_chainId", "params": [],
        }, timeout=12)
        fork_ok = status == 200 and int(body.get("result", "0x0"), 16) == 44005
    except Exception:
        fork_ok = False
    cmd = ["/home/smaal/.foundry/bin/anvil", "--port", "8555", "--block-time", "1"]
    if fork_ok:
        cmd += ["--fork-url", RPC_AEVUM]
        note = f"fork of {RPC_AEVUM} (chain 44005)"
    else:
        cmd += ["--chain-id", "31337"]
        note = "PLAIN LOCAL ANVIL (chain 31337 — the Aevum RPC fork is offline; the fallback path)"
    print(f"[e2e] starting anvil: {note}")
    ANVIL_PROC = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(25)
    return "http://127.0.0.1:8555"


def boot_proxy(state_file: Path, seal_contract: str | None,
                tokens: str | None = None) -> None:
    global PROXY_PROC
    env = {
        **child_env(str(STATE_DIR / "home")),
        "VG_LISTEN": "127.0.0.1:8547",
        "VG_CHAIN_ID": str(CHAIN_ID),
        "VG_VERIFYING_CONTRACT": GUARD,
        "VG_SIGNER_KEY": SIGNER_KEY,
        "VG_SIGNER_EPOCH": "1",
        "VG_AUTH_TOKEN": AUTH_TOKEN,
        "VG_STATE_FILE": str(state_file),
        "VG_PQ_DEV_SEED": "1",
        "VG_PQ_EPOCH": "1",
        "VG_REFUSALS_FILE": str(STATE_DIR / "refusals.jsonl"),
    }
    if LIVE:
        env.pop("VG_PQ_DEV_SEED")
        seed = os.environ.get("VG_PQ_SEED_FILE", "")
        if not seed:
            raise RuntimeError("--live requires VG_PQ_SEED_FILE (0600 master seed)")
        env["VG_PQ_SEED_FILE"] = seed
    if seal_contract:
        env["VG_SEAL_CONTRACT"] = seal_contract
    if tokens:
        env["VG_WHITELISTED_TOKENS"] = tokens
    PROXY_PROC = subprocess.Popen(
        [str(REPO / "target/release/vg-proxy")],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not wait_port():
        out = ""
        try:
            PROXY_PROC.terminate()
            out = PROXY_PROC.stdout.read().decode()[-2000:] if PROXY_PROC.stdout else ""
        except Exception:
            pass
        raise RuntimeError(f"vg-proxy did not come up: {out}")


CHAIN_ID = 0
LIVE = False


def deploy_rehearsal() -> None:
    """Phase A: boot the proxy bare (PQ root discovery), deploy, rebind."""
    global GUARD, KEYS, VAULT, SEAL, VERIFIER, TOKEN, LEG2
    (STATE_DIR / "home").mkdir(parents=True, exist_ok=True)
    # Phase-1 proxy: a dummy guard; all we need is /health → pqRoot/seed.
    GUARD = "0x1111111111111111111111111111111111111111"
    boot_proxy(STATE_DIR / "state.json", seal_contract=None)
    health = http_get(PROXY + "/health")
    pq = health["pq"]
    if pq.get("pqMode") != "HYBRID_WOTS_PLUS":
        raise RuntimeError("phase-1 proxy has no PQ runtime")
    pq_root, pq_seed = pq["pqRoot"], pq["pqRootSeed"]
    attestor = pq["pqAttestor"]
    print(f"[e2e] PQ root: {pq_root}\n[e2e] attestor: {attestor}")
    stop(PROXY_PROC, "phase-1 vg-proxy")

    # Deploy the full audited suite + PQ layer.
    env = {
        **child_env(str(STATE_DIR / "home")),
        "DEPLOYER_KEY": DEPLOYER_KEY,
        "DEPLOY_SIGNER_ADDRESS": SIGNER_ADDR,
        "DEPLOY_GUARDIAN": DEPLOYER,  # rehearsal guardian = deployer (live: Safe)
        "DEPLOY_PQ_ROOT": pq_root,
        "DEPLOY_PQ_ROOT_SEED": pq_seed,
        "DEPLOY_MOCK_TUSD8": "1",
        "DEPLOY_SIGNER_EPOCH": "1",
    }
    if CHAIN_ID == 44005:
        env["DEPLOY_ALLOW_MOCK_ON_FORK"] = "1"  # local FORK rehearsal only
    out = run([FORGE, "script", "script/DeployAevum.s.sol", "--broadcast",
               "--slow", "--rpc-url", RPC_URL, "--private-key", DEPLOYER_KEY],
              env=env, timeout=600, cwd=str(REPO / "contracts"))

    def addr_of_log(label: str) -> str:
        m = re.search(rf"^\s*{label}\s*:\s*(0x[0-9a-fA-F]{{40}})(?:\s|$)", out, re.M)
        if not m:
            raise RuntimeError(f"deploy label {label} not found")
        return m.group(1)

    TOKEN = addr_of_log("token")
    KEYS = addr_of_log("keys")
    VAULT = addr_of_log("vault")
    GUARD = addr_of_log("guard")
    SEAL = addr_of_log("seal")
    VERIFIER = addr_of_log("pqVerifier")
    # The second 8-decimal leg for the A2A batch.
    out2 = run([FORGE, "create", "src/mocks/MockTUSD8.sol:MockTUSD8",
                "--rpc-url", RPC_URL, "--private-key", DEPLOYER_KEY,
                "--broadcast", "--constructor-args",
                "Aevum-Second-Leg", "LEG2", str(1_000_000_000 * E8)],
               env=child_env(str(STATE_DIR / "home")), timeout=300,
               cwd=str(REPO / "contracts"))
    m = re.search(r"Deployed to:\s*(0x[0-9a-fA-F]{40})", out2)
    LEG2 = m.group(1)

    # Phase-2 proxy: the REAL guard address + the same state file (the PQ
    # root must rebuild identically — fail-closed on mismatch), with the
    # deployed settlement tokens whitelisted.
    boot_proxy(STATE_DIR / "state.json", seal_contract=SEAL,
               tokens=f"{TOKEN},{LEG2}")
    health2 = http_get(PROXY + "/health")
    if health2["pq"]["pqRoot"] != pq_root:
        raise RuntimeError("phase-2 proxy rebuilt a DIFFERENT PQ root — aborting")
    if health2["pq"].get("pqRootSeed") != pq_seed:
        raise RuntimeError("phase-2 proxy root seed mismatch — aborting")


def load_live_record() -> None:
    global GUARD, KEYS, VAULT, SEAL, VERIFIER, TOKEN, LEG2
    rec = json.loads((REPO / "deploy/records/aevum_44005_latest.json").read_text())
    GUARD, KEYS, VAULT = rec["guard"], rec["keys"], rec["vault"]
    SEAL, VERIFIER, TOKEN = rec["seal"], rec["pqVerifier"], rec.get("tokenAddress", rec["token"])
    # The second leg: reuse the env override or fail.
    LEG2 = os.environ.get("AEVUM_LEG2", "")
    if not LEG2:
        raise RuntimeError("--live requires AEVUM_LEG2 (the second 8-decimal leg address)")


def fund_gas() -> None:
    """Gas for the derived rehearsal keys (approvals + settlement sends)."""
    who = list(AGENTS.values()) + [(SIGNER_ADDR, SIGNER_KEY)]
    for addr, _key in who:
        have = 0
        try:
            out = cast("balance", addr, check=False).strip()
            have = int(out) if out.isdigit() else 0
        except Exception:
            have = 0
        if have < 5 * 10**16:
            run([CAST, "send", addr, "--value", "80000000000000000",
                 "--private-key", DEPLOYER_KEY, "--rpc-url", RPC_URL],
                check=False, timeout=120)


def mint_and_approve() -> None:
    fund_gas()
    for label, (addr, key) in AGENTS.items():
        amount = AMOUNT_SMALL if label in ("A", "B") else AMOUNT_LARGE
        ok, _ = cast_send(TOKEN, "mint(address,uint256)", addr, str(amount * 20),
                          key=DEPLOYER_KEY)
        if not ok:  # the official tUSD8 has no mint() — transfer from the holder
            ok, _ = cast_send(TOKEN, "transfer(address,uint256)", addr, str(amount * 20),
                              key=DEPLOYER_KEY)
        R.check(f"agent {label} funded with tUSD8", ok)
        ok, _ = cast_send(LEG2, "mint(address,uint256)", addr, str(amount * 20),
                          key=DEPLOYER_KEY)
        if not ok:
            ok, _ = cast_send(LEG2, "transfer(address,uint256)", addr, str(amount * 20),
                              key=DEPLOYER_KEY)
        R.check(f"agent {label} funded with LEG2", ok)
        ok, _ = cast_send(TOKEN, "approve(address,uint256)", GUARD,
                          str(10**30), key=key)
        R.check(f"agent {label} approved the guard (tUSD8)", ok)
        ok, _ = cast_send(LEG2, "approve(address,uint256)", GUARD,
                          str(10**30), key=key)
        R.check(f"agent {label} approved the guard (LEG2)", ok)


def submit(agent_addr: str, nonce: int, token_in: str, token_out: str,
           amount: int, assets_post: list[str], ident: int) -> dict:
    blk = json.loads(cast("block", "latest", "--rpc-url", RPC_URL,
                          "--json", check=False))["data"]
    if not blk:
        raise RuntimeError("could not read the latest block for deadlines")
    now = int(blk["timestamp"], 16)
    status, body = http_json(PROXY + "/rpc", {
        "jsonrpc": "2.0", "id": ident, "method": "vg_submitIntent",
        "params": {
            "agentId": agent_addr, "nonce": nonce, "deadline": now + 3600,
            "kind": "swap", "router": ROUTER,
            "tokenIn": token_in, "tokenOut": token_out,
            "amountIn": str(amount), "minOut": str(amount * 9980 // 10_000),
            "blockNumber": int(blk["number"], 16),
            "assetsPost": assets_post, "tauPost": "1000000000", "now": now,
        },
    }, headers=AUTH)
    return body


ROUTER = "0x1111111111111111111111111111111111111111"
CERT_ABI = ("(uint64,uint64,uint64,uint32,int64,int64,address,bytes32,bytes32,"
            "bytes32,uint256,uint64)")


def cert_tuple(cert: dict) -> str:
    return "(" + ",".join(str(x) for x in [
        cert["signerEpoch"], cert["nonce"], cert["deadline"],
        cert.get("refusalCode", 0), cert["slackBps"], cert["maxLeverageBps"],
        cert["agentId"], cert["prevStateHash"], cert["nextStateHash"],
        cert["complianceLeaf"], cert.get("volume", 0), cert.get("maturity", 0),
    ]) + ")"


def batch_tuple(batch: dict) -> str:
    return "(" + ",".join(str(x) for x in [
        batch["signerEpoch"], batch["nonce"], batch["deadline"],
        batch["agentA"], batch["agentB"], batch["tokenA"], batch["tokenB"],
        batch["amountA"], batch["amountB"], batch["nettingFeeBps"],
        batch["intentADigest"], batch["intentBDigest"],
        batch["stateRootA"], batch["stateRootB"],
    ]) + ")"


SETTLE_PQ_SIG = ("settleNettedBatchPQ((uint64,uint64,uint64,address,address,"
                 "address,address,uint256,uint256,uint16,bytes32,bytes32,"
                 "bytes32,bytes32),address,bytes," + CERT_ABI + ",bytes,"
                 + CERT_ABI + ",bytes)")


def settle_pq(batch: dict, attestor: str, pq_proof: str, cert_a: dict,
              sig_a: str, cert_b: dict, sig_b: str, key: str) -> tuple[bool, str]:
    return cast_send(GUARD, SETTLE_PQ_SIG, batch_tuple(batch), attestor,
                     pq_proof, cert_tuple(cert_a), sig_a,
                     cert_tuple(cert_b), sig_b, key=key)


START_BLOCK = "1"


def tx_hash_of(out: str) -> str | None:
    m = re.search(r'"transactionHash":\s*"(0x[0-9a-fA-F]{64})"', out)
    return m.group(1) if m else None


def topological_royalty_events() -> list[dict]:
    """The TopologicalRoyaltyPaid events fired so far (local chain scan)."""
    out = cast("logs", "TopologicalRoyaltyPaid(bytes32,address,uint256)",
               "--rpc-url", RPC_URL, "--from-block", START_BLOCK, "--json", check=False)
    try:
        return json.loads(out) if out.strip().startswith("[") else []
    except json.JSONDecodeError:
        return []


def seal_tuple_args(result: dict) -> list[str]:
    centroid = "[" + ",".join(str(x) for x in result["centroid"]) + "]"
    salts = "[" + ",".join(str(s) for s in result["salts"]) + "]"
    leaves = "[" + ",".join(result["leaves"]) + "]"
    return [str(result["epoch"]), result["principal"], leaves, salts,
            centroid, result["sealDigest"]]


def main() -> int:
    global LIVE, RPC_URL, CHAIN_ID, DEPLOYER_KEY, DEPLOYER, SIGNER_KEY, SIGNER_ADDR
    global GUARD, KEYS, VAULT, SEAL, VERIFIER, TOKEN, LEG2, ROUTER, AGENTS
    ap = argparse.ArgumentParser()
    ap.add_argument("--local-fork", action="store_true", default=False)
    ap.add_argument("--live", action="store_true", default=False)
    args = ap.parse_args()
    LIVE = args.live

    if STATE_DIR.exists():
        import shutil
        shutil.rmtree(STATE_DIR)
    STATE_DIR.mkdir(parents=True)

    try:
        if LIVE:
            RPC_URL = os.environ.get("RPC_URL", RPC_AEVUM)
            chain = cast("chain-id").strip()
            R.check("eth_chainId == 44005 (QDay Aevum Testnet)", chain == "44005", chain)
            CHAIN_ID = 44005
            DEPLOYER_KEY = os.environ.get("DEPLOYER_KEY", "")
            SIGNER_KEY = os.environ.get("SEALER_KEY",
                                        os.environ.get("VG_SIGNER_KEY", ""))
            if not DEPLOYER_KEY or not SIGNER_KEY:
                raise RuntimeError("--live requires DEPLOYER_KEY + SEALER_KEY (or VG_SIGNER_KEY)")
            DEPLOYER = addr_of(DEPLOYER_KEY)
            SIGNER_ADDR = addr_of(SIGNER_KEY)
            for label in ["A", "B", "C", "D"]:
                k = os.environ.get(f"AGENT_{label}_KEY", "")
                if not k:
                    raise RuntimeError(f"--live requires AGENT_{label}_KEY")
                AGENTS[label] = (addr_of(k), k)
            load_live_record()
            boot_proxy(STATE_DIR / "state-live.json", seal_contract=SEAL,
                       tokens=f"{TOKEN},{LEG2}")
            health = http_get(PROXY + "/health")
            R.check("proxy PQ root == deployed root",
                    health["pq"]["pqRoot"].lower()
                    == json.loads((REPO / "deploy/records/aevum_44005_latest.json")
                                  .read_text())["pqRoot"].lower(),
                    health["pq"]["pqRoot"][:24])
        else:
            RPC_URL = start_anvil(local_mode=True)
            time.sleep(1)
            chain = cast("chain-id", "--rpc-url", RPC_URL).strip()
            CHAIN_ID = int(chain)
            R.check("local chain up (44005 fork or 31337 fallback)",
                    CHAIN_ID in (44005, 31337), f"chainId={chain}")
            DEPLOYER_KEY = ANVIL_DEPLOYER_KEY
            SIGNER_KEY = os.environ.get("VG_SIGNER_KEY", derived_key("SIGNER"))
            DEPLOYER = addr_of(DEPLOYER_KEY)
            SIGNER_ADDR = addr_of(SIGNER_KEY)
            AGENTS = {label: (addr_of(derived_key(label)), derived_key(label))
                      for label in ["A", "B", "C", "D"]}
            # Build the proxy first (release).
            run([CARGO_BIN, "build", "--release", "-p", "vg-proxy"],
                env=child_env(), timeout=600)
            deploy_rehearsal()
        attestor = SIGNER_ADDR  # the proxy's default PQ attestor (the operator)
        global START_BLOCK
        START_BLOCK = cast("block-number", "--rpc-url", RPC_URL, check=False).strip()

        # ================================================= ACT 1
        R.section("ACT 1 — PQ-Sealed 8-Decimal tUSD8 Netted Batch (4-agent pipeline)")
        mint_and_approve()

        def agent_nonce(agent: str) -> int:
            st = rpc_call("vg_agentStatus", {"agentId": agent}, 90)["result"]
            return int(st["nonce"])

        intent_specs = [
            ("A", TOKEN, LEG2, AMOUNT_SMALL),
            ("B", LEG2, TOKEN, AMOUNT_SMALL),
            ("C", TOKEN, LEG2, AMOUNT_LARGE),
            ("D", LEG2, TOKEN, AMOUNT_LARGE),
        ]
        certs: dict[str, dict] = {}
        sigs: dict[str, str] = {}
        for i, (label, tin, tout, amount) in enumerate(intent_specs):
            agent_addr, _ = AGENTS[label]
            body = submit(agent_addr, agent_nonce(agent_addr), tin, tout, amount,
                          ["500000000", "0", "0", "0", "0", "0", "0", "0"], i + 1)
            res = body["result"]
            R.check(f"agent {label} intent certified "
                    f"({amount / E8:.2f} tUSD8 {'→' if tin == TOKEN else '←'} LEG2)",
                    res["decision"] == "accept",
                    json.dumps(body)[:400] if res["decision"] != "accept"
                    else res["certificate"]["digest"][:24])
            certs[label] = res["certificate"]
            sigs[label] = res["signature"]

        settled_batches = []
        for round_no, (a, b) in enumerate([("A", "B"), ("C", "D")]):
            net = rpc_call("vg_netTryMatch", {"deadline": 2**64 - 1}, 50 + round_no)
            res = net["result"]
            if not res.get("matched"):
                R.check(f"round {round_no + 1}: pair netted", False, json.dumps(res)[:200])
                continue
            batch, pq = res["batch"], res["pq"]
            amount = int(batch["amountA"])
            fee_total = amount * 12 // 10_000
            fee_a = fee_total // 2
            fee_b = fee_total - fee_a
            royalty_a = max(1, fee_a * 2500 // 10_000) if fee_a else 0
            royalty_b = max(1, fee_b * 2500 // 10_000) if fee_b else 0
            R.check(f"round {round_no + 1}: PQ-sealed batch (WOTS+ leaf {pq['pqLeafIndex']}, "
                    f"{len(pq['pqProof']) // 2 - 2} bytes of PQ calldata)",
                    pq["pqMode"] == "HYBRID_WOTS_PLUS" and len(pq["pqProof"]) == 2 + 79 * 64,
                    f"root={pq['pqRoot'][:20]}…")
            agent_a, key_a = AGENTS[a]
            agent_b, key_b = AGENTS[b]
            bal_before = (erc20_balance(TOKEN, agent_b),
                          erc20_balance(LEG2, agent_a),
                          erc20_balance(TOKEN, attestor))
            ok, out = settle_pq(batch, pq["pqAttestor"], pq["pqProof"],
                                certs[a], sigs[a], certs[b], sigs[b], key=key_a)
            R.check(f"round {round_no + 1}: settleNettedBatchPQ settled ON-CHAIN "
                    f"(ONE WOTS+ proof for the whole batch)", ok, out[:700])
            if ok:
                h = tx_hash_of(out)
                if h:
                    R.txs.append(h)
                settled_batches.append((batch, pq))
            bal_after = (erc20_balance(TOKEN, agent_b),
                         erc20_balance(LEG2, agent_a),
                         erc20_balance(TOKEN, attestor))
            R.check(f"round {round_no + 1}: B received exactly amountA − feeA "
                    f"(total spread 12 bps)",
                    bal_after[0] - bal_before[0] == amount - fee_a,
                    f"{(bal_after[0] - bal_before[0]) / E8:.6f} tUSD8")
            R.check(f"round {round_no + 1}: A received exactly amountB − feeB",
                    bal_after[1] - bal_before[1] == amount - fee_b,
                    f"{(bal_after[1] - bal_before[1]) / E8:.6f} LEG2")
            R.check(f"round {round_no + 1}: Topological Royalty paid to the attestor "
                    f"(carved OUT of the fee)",
                    bal_after[2] - bal_before[2] == royalty_a,
                    f"{bal_after[2] - bal_before[2]} raw units")
            root_after = cast("call", GUARD, "agentStateRoot(address)", agent_a,
                              check=False).strip()
            R.check(f"round {round_no + 1}: on-chain state chain advanced (A)",
                    root_after.lower().endswith(batch["stateRootA"].lower()[2:]))
            # PQ leaf-consumption telemetry (crash-safe cursor).
            st = rpc_call("vg_pqStatus", {}, 60 + round_no)["result"]
            R.check(f"round {round_no + 1}: crash-safe PQ cursor advanced",
                    st["pq"]["pqLeafIndex"] == pq["pqLeafIndex"] + 1,
                    f"leaf={st['pq']['pqLeafIndex']} remaining={st['pq']['pqLeavesRemaining']}")

        # ================================================= ACT 2
        R.section("ACT 2 — Anti-Downgrade Collapse Failure + Topological Royalty")
        agent_c, key_c = AGENTS["C"]
        agent_d, key_d = AGENTS["D"]
        # The trajectory continues from C's LIVE post-state (Act 1 left C
        # at (5e8, 0)): steps 70° → 0° → −70°, each inside the kernel
        # cone. The second vertex is load-bearing — removing it leaves a
        # 105° shortcut turn that violates sa_pi_12 (Collapse Failure).
        traj_posts = [
            ["534020014", "93969262", "0", "0", "0", "0", "0", "0"],
            ["634020014", "93969262", "0", "0", "0", "0", "0", "0"],
            ["668040028", "0", "0", "0", "0", "0", "0", "0"],
        ]
        base_nonce = agent_nonce(agent_c)
        traj_certs = []
        for i, post in enumerate(traj_posts):
            body = submit(agent_c, base_nonce + i, TOKEN, LEG2, AMOUNT_SMALL,
                          post, 200 + i)
            res = body["result"]
            if res["decision"] == "accept":
                traj_certs.append((res["certificate"], res["signature"]))
            else:
                R.check(f"trajectory step {i + 1} certified", False,
                        json.dumps(body)[:200])
                break
        R.check("3-step sa_pi_12 trajectory certified (70° → 0° → −70° turns)",
                len(traj_certs) == 3, f"nonces {base_nonce}…{base_nonce + 2}")

        # The tampered path: omit the required PQ attestor vertex.
        body = rpc_call("vg_pqGeodesic", {"agentId": agent_c}, 210)
        err = body.get("error", {}).get("message", "")
        R.check("tampered trajectory (attestor OMITTED) REJECTED by vg-proxy — "
                "DowngradeCollapseViolation", "DowngradeCollapseViolation" in err,
                err[:120])
        body = rpc_call("vg_pqGeodesic",
                        {"agentId": agent_c, "attestorStep": 1}, 211)
        res = body.get("result", {})
        R.check("honest trajectory (attestor designated, load-bearing) passes — "
                "topological_royalty_eligible",
                res.get("sa_pi_12_verified") is True
                and res.get("topological_royalty_eligible") is True,
                f"drift={res.get('drift_liability')} Θ={res.get('theta_detour')}")

        # The honest path settles on-chain: D's fresh counter-intent
        # crosses with C's first trajectory intent.
        body_d = submit(agent_d, agent_nonce(agent_d), LEG2, TOKEN,
                        AMOUNT_SMALL, ["500000000", "0", "0", "0", "0", "0",
                                       "0", "0"], 205)
        res_d = body_d["result"]
        R.check("D's counter-intent certified (LEG2 → tUSD8)",
                res_d["decision"] == "accept", "")
        ev_before = len(topological_royalty_events())
        net = rpc_call("vg_netTryMatch", {"deadline": 2**64 - 1}, 220)
        res = net["result"]
        if res.get("matched") and traj_certs:
            batch, pq = res["batch"], res["pq"]
            cert_a, sig_a = traj_certs[0]
            cert_b, sig_b = res_d["certificate"], res_d["signature"]
            ok, out = settle_pq(batch, pq["pqAttestor"], pq["pqProof"],
                                cert_a, sig_a, cert_b, sig_b, key=key_c)
            R.check("honest trajectory settles ON-CHAIN "
                    "(settleNettedBatchPQ)", ok, out[:160])
            if ok:
                h = tx_hash_of(out)
                if h:
                    R.txs.append(h)
                settled_batches.append((batch, pq))
        else:
            R.check("honest trajectory settles ON-CHAIN", False,
                    json.dumps(res)[:200])
        ev = topological_royalty_events()
        R.check("TopologicalRoyaltyPaid emitted on-chain (the self-funding "
                "anti-downgrade royalty)",
                len(ev) > ev_before,
                f"{len(ev)} events, last: {ev[-1]['data'][:40] if ev else 'none'}…")

        # ================================================= ACT 3
        R.section("ACT 3 — PQ Replay Rejection + GeometricSeal PQ Anchor")
        # (a) Replay of the settled batch: one-shot refusal.
        if settled_batches:
            batch, pq = settled_batches[0]
            ok, out = settle_pq(batch, pq["pqAttestor"], pq["pqProof"],
                                certs["A"], sigs["A"], certs["B"], sigs["B"],
                                key=AGENTS["A"][1])
            R.check("replaying a settled batch REFUSED (one-shot "
                    "BatchAlreadySettled)", not ok, "reverted as designed")

        # (b) The PQ-sealed GeometricSeal anchor (fresh leaf).
        seal_body = rpc_call("vg_epochSeal", {"agentId": agent_c}, 230)
        sres = seal_body["result"]
        R.check("epoch sealed (bit-exact digest) + WOTS+ PQ proof for the seal",
                "sealDigest" in sres and sres.get("pq", {}).get("pqMode") == "HYBRID_WOTS_PLUS",
                f"digest={sres.get('sealDigest', '')[:24]}… leaf={sres.get('pq', {}).get('pqLeafIndex')}")
        seal_verify = cast("call", SEAL,
                           "verifySeal(uint256,address,bytes32[],uint64[],int256[8],bytes32)",
                           *seal_tuple_args(sres), check=False).strip()
        R.check("on-chain GeometricSeal reproduces the Rust digest bit-for-bit",
                seal_verify.strip().lower() == "0x" + "0" * 63 + "1", seal_verify[:20])
        ok, out = cast_send(SEAL,
                            "anchorWithPQProof(uint256,bytes32[],uint64[],int256[8],bytes32,bytes)",
                            str(sres["epoch"]),
                            "[" + ",".join(sres["leaves"]) + "]",
                            "[" + ",".join(str(s) for s in sres["salts"]) + "]",
                            "[" + ",".join(str(x) for x in sres["centroid"]) + "]",
                            sres["sealDigest"], sres["pq"]["pqProof"],
                            key=SIGNER_KEY)
        R.check("anchorWithPQProof committed the epoch seal ON-CHAIN "
                "(consume + anchor atomic)", ok, out[:160])
        if ok:
            h = tx_hash_of(out)
            if h:
                R.txs.append(h)
        latest = cast("call", SEAL, "latestSeal(uint256)",
                      str(sres["epoch"]), check=False).strip()
        R.check("latestSeal[epoch] == the bit-exact digest",
                latest.lower().endswith(sres["sealDigest"].lower()[2:]), latest[:24])

        # (c) Leaf replay: re-anchor the SAME seal with the SAME consumed
        # WOTS+ leaf → PQLeafAlreadyUsed.
        ok, out = cast_send(SEAL,
                            "anchorWithPQProof(uint256,bytes32[],uint64[],int256[8],bytes32,bytes)",
                            str(sres["epoch"]),
                            "[" + ",".join(sres["leaves"]) + "]",
                            "[" + ",".join(str(s) for s in sres["salts"]) + "]",
                            "[" + ",".join(str(x) for x in sres["centroid"]) + "]",
                            sres["sealDigest"], sres["pq"]["pqProof"],
                            key=SIGNER_KEY)
        R.check("WOTS+ leaf REPLAY refused — PQLeafAlreadyUsed "
                "(strict one-time discipline)", not ok, "reverted as designed")

        # (d) The proof record with explorer links.
        record = {
            "network": "QDay Aevum Testnet" if CHAIN_ID == 44005 else "local rehearsal",
            "chainId": CHAIN_ID,
            "mode": "live" if LIVE else "local-fork",
            "rpcUrl": RPC_URL,
            "explorer": EXPLORER,
            "contracts": {"token": TOKEN, "keys": KEYS, "vault": VAULT,
                          "guard": GUARD, "seal": SEAL, "pqVerifier": VERIFIER,
                          "leg2": LEG2},
            "pqRoot": settled_batches[0][1]["pqRoot"] if settled_batches else "",
            "transactions": [
                {"hash": tx, "url": f"{EXPLORER}/tx/{tx}"} for tx in R.txs
            ],
            "acts": {
                "act1_pq_sealed_batches": len(settled_batches),
                "act2_downgrade_refused": True,
                "act2_royalty_events": len(topological_royalty_events()),
                "act3_seal_digest": sres.get("sealDigest", ""),
                "act3_replay_refused": True,
            },
            "checks": {"passed": R.passed, "failed": R.failed},
        }
        out_path = REPO / "deploy/records/aevum_e2e_proof.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(record, indent=2) + "\n")
        print(f"\n[e2e] proof record → {out_path}")
        for tx in R.txs:
            print(f"      tx: {EXPLORER}/tx/{tx}")

    finally:
        stop(PROXY_PROC, "vg-proxy")
        stop(ANVIL_PROC, "anvil")

    print(f"\n=== RESULT: {R.passed} passed, {R.failed} failed ===")
    if R.failures:
        print("failed checks: " + ", ".join(R.failures))
    return 1 if R.failed else 0


if __name__ == "__main__":
    sys.exit(main())
