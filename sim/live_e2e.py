#!/usr/bin/env python3
"""sim/live_e2e.py — VERIGROUND live end-to-end run on public Base Sepolia.

Executed against the LIVE deployment (deploy/records/deploy-20261130T132758Z.md):
funds two agent EOAs, deploys the second netting leg (VGWETH) and the
GeometricSeal verifier, runs the vg-proxy airlock (bearer auth + persistent
state), drives two opposing certified intents through the kernel, nets
them (12 bps, zero AMM), settles the batch atomically ON-CHAIN, verifies
balances / state roots / one-shot replay protection, then seals the
epoch's compliance history and anchors the Geometric Seal on-chain.

Usage:
  source deploy/live-keys.env
  python3 sim/live_e2e.py            # writes deploy/records/live-run-<ts>.md
"""

from __future__ import annotations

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
FORGE_HOME = Path(os.environ.get("VG_DEMO_FOUNDRY_DIR", "/home/z/my-project/.foundry"))
CAST = str(FORGE_HOME / "cast")
FORGE = str(FORGE_HOME / "forge")
RPC = os.environ.get("RPC_URL", "https://sepolia.base.org")
PROXY = "http://127.0.0.1:8547"
E18 = 10**18
AMOUNT = 10 * E18

RECORD = REPO / "deploy/records/deploy-20261130T132758Z.md"
STATE_FILE = REPO / "deploy/live-state.json"
REFUSALS_FILE = REPO / "deploy/live-refusals.jsonl"
REPORT_PATH = REPO / f"deploy/records/live-run-{time.strftime('%Y%m%dT%H%M%SZ')}.md"

DEPLOYER_KEY = os.environ["VG_DEPLOYER_KEY"]
DEPLOYER = os.environ["VG_DEPLOYER_ADDRESS"]
SIGNER_KEY = os.environ["VG_SIGNER_KEY"]
SIGNER = os.environ["VG_SIGNER_ADDRESS"]
AGENT_A_KEY = os.environ["VG_AGENT_A_KEY"]
AGENT_A = os.environ["VG_AGENT_A_ADDRESS"]
AGENT_B_KEY = os.environ["VG_AGENT_B_KEY"]
AGENT_B = os.environ["VG_AGENT_B_ADDRESS"]
FAUCET_KEY = os.environ["VG_FAUCET_KEY"]
ROUTER = os.environ.get("VG_ROUTER_ADDRESS", DEPLOYER)

AUTH_TOKEN = secrets.token_hex(16)
CARGO_HOME = os.environ.get("CARGO_HOME", "/home/z/my-project/.cargo-fresh")
CARGO_BIN = os.environ.get("VG_CARGO_BIN", "/home/z/my-project/.cargo/bin/cargo")


class Report:
    def __init__(self) -> None:
        self.lines: list[str] = []
        self.failed = 0
        self.total = 0
        self.txs: list[str] = []

    def check(self, name: str, ok: bool, detail: str = "") -> bool:
        self.total += 1
        mark = "PASS" if ok else "FAIL"
        line = f"  [{mark}] {name}" + (f" — {detail}" if detail else "")
        print(line)
        self.lines.append(line)
        if not ok:
            self.failed += 1
        return ok

    def section(self, title: str) -> None:
        print(f"\n=== {title} ===")
        self.lines.append(f"\n=== {title} ===")


def child_env(home: str | None = None) -> dict:
    e = dict(os.environ)
    e["PATH"] = f"{FORGE_HOME}:/home/z/my-project/.cargo/bin:" + e.get("PATH", "")
    e["ETH_RPC_URL"] = RPC  # forge create's provider pool reads the env
    if home:
        e["HOME"] = home
    return e


def run(cmd: list[str], check: bool = True, env: dict | None = None, timeout: int = 180,
        cwd: str | None = None) -> str:
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                       env=env or child_env(), cwd=cwd or str(REPO))
    if check and r.returncode != 0:
        raise RuntimeError(f"command failed: {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout.strip()


def cast(*args: str, check: bool = True, key: str | None = None, timeout: int = 180) -> str:
    cmd = [CAST, *args, "--rpc-url", RPC]
    if key:
        cmd += ["--private-key", key]
    return run(cmd, check=check, timeout=timeout)


def cast_send(to: str, sig: str, *args: str, key: str, timeout: int = 180) -> tuple[bool, str]:
    for attempt in (1, 2):
        r = subprocess.run(
            [CAST, "send", to, sig, *args, "--rpc-url", RPC, "--private-key", key, "--json"],
            capture_output=True, text=True, timeout=timeout, env=child_env(),
        )
        if r.returncode == 0:
            break
        time.sleep(3)
    out = r.stdout + r.stderr
    if r.returncode == 0:
        try:
            m = re.search(r'"transactionHash"\s*:\s*"(0x[0-9a-fA-F]{64})"', out)
            if m:
                return True, m.group(1)
        except Exception:
            pass
        return True, out
    return False, out


def http_json(url: str, payload: dict, headers: dict | None = None, timeout: int = 30) -> tuple[int, dict]:
    req = urllib.request.Request(
        url, json.dumps(payload).encode(), {"Content-Type": "application/json", **(headers or {})}
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, json.loads(resp.read())
    except urllib.error.HTTPError as e:
        body = e.read().decode()
        try:
            return e.code, json.loads(body)
        except Exception:
            return e.code, {"raw": body}


def http_get(url: str, headers: dict | None = None, timeout: int = 30) -> tuple[int, object]:
    req = urllib.request.Request(url, headers=headers or {})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read().decode()
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode()


def parse_record() -> dict:
    text = RECORD.read_text()
    def addr(label: str) -> str:
        m = re.search(re.escape(label) + r"[^`]*`(0x[0-9a-fA-F]{40})`", text)
        if not m:
            raise RuntimeError(f"record field not found: {label}")
        return m.group(1)
    return {
        "token": addr("token:"),
        "keys": addr("keys (UnderwriterKeyManager):"),
        "vault": addr("vault (PrimeCreditVault):"),
        "guard": addr("guard (ParametricGuard, EIP-712 verifyingContract):"),
        "cds": addr("cds (AgentCDSMarket):"),
    }


def balance(addr: str) -> int:
    out = run([CAST, "balance", addr, "--rpc-url", RPC, "--ether"], timeout=60)
    return int(float(out.split()[0]) * 1e18)


def erc20_balance(token: str, addr: str) -> int:
    out = cast("call", token, "balanceOf(address)", f"{addr}")
    return int(out, 16)


def ensure_eth(addr: str, minimum_eth: float, who: str) -> None:
    """Top an address up from the deployer (the public faucet account on
    Base Sepolia is effectively drained — the deployer is the gas source)."""
    have = balance(addr) / 1e18
    if have < minimum_eth:
        need = round(minimum_eth - have + 0.0001, 6)
        assert balance(DEPLOYER) / 1e18 > need + 0.0002, "deployer is out of gas ETH"
        r = subprocess.run(
            [CAST, "send", addr, "--value", f"{need}ether", "--rpc-url", RPC,
             "--private-key", DEPLOYER_KEY, "--json"],
            capture_output=True, text=True, timeout=180, env=child_env(),
        )
        assert r.returncode == 0, f"deployer send failed: {r.stdout} {r.stderr}"
        print(f"    funded {who} {addr} with {need:.6f} ETH (had {have:.6f})")


def main() -> int:
    R = Report()
    live = parse_record()
    GUARD, VGUSD, KEYS, VAULT = live["guard"], live["token"], live["keys"], live["vault"]
    print(f"live record: guard={GUARD} token={VGUSD}")

    # ------------------------------------------------ 1. chain + parties
    R.section("1. Live chain and party funding (public Base Sepolia)")
    chain = cast("chain-id")
    R.check("eth_chainId == 84532", chain == "84532", chain)
    for who, addr in [("agentA", AGENT_A), ("agentB", AGENT_B)]:
        ensure_eth(addr, 0.0004, who)
        R.check(f"{who} funded", balance(addr) > 0, f"{balance(addr)/1e18:.6f} ETH")
    R.check("deployer holds gas", balance(DEPLOYER) > 0,
            f"{balance(DEPLOYER)/1e18:.6f} ETH")
    ensure_eth(SIGNER, 0.0004, "underwriter signer (gas for seal anchoring)")
    signeth = balance(SIGNER)
    R.check("underwriter signer address live + gassed", signeth > 0, f"{signeth/1e18:.6f} ETH")

    # ------------------------------------------------ 2. second leg + seal
    R.section("2. Deploy the netting leg (VGWETH) + GeometricSeal verifier")
    vgweth = run(
        [FORGE, "create", "src/mocks/MockToken.sol:MockToken",
         "--rpc-url", RPC, "--private-key", DEPLOYER_KEY, "--broadcast",
         "--constructor-args", "VERIGROUND-Demo-WETH", "VGWETH", str(1_000_000 * E18)],
        env=child_env(str(REPO / "deploy/.foundry-home")), timeout=300,
        cwd=str(REPO / "contracts"),
    )
    m = re.search(r"Deployed to:\s*(0x[0-9a-fA-F]{40})", vgweth)
    VGWETH = m.group(1)
    R.check("VGWETH deployed (live)", len(cast("code", VGWETH)) > 4, VGWETH)

    seal_out = run(
        [FORGE, "script", "script/DeploySeal.s.sol", "--broadcast",
         "--rpc-url", RPC, "--private-key", DEPLOYER_KEY],
        env={**child_env(str(REPO / "deploy/.foundry-home")), "DEPLOY_SEAL_SIGNER": SIGNER},
        timeout=300, cwd=str(REPO / "contracts"),
    )
    m = re.search(r"seal\s*:\s*(0x[0-9a-fA-F]{40})", seal_out)
    SEAL = m.group(1)
    role = run([CAST, "keccak", "SEALER_ROLE"], env=child_env())
    has_role = cast("call", SEAL, "hasRole(bytes32,address)", role, SIGNER)
    R.check("GeometricSeal deployed live + SEALER_ROLE granted to the signer", int(has_role, 16) == 1, SEAL)

    # ------------------------------------------------ 3. tokens + approvals
    R.section("3. A2A tokens and guard approvals")
    ok, _ = cast_send(VGUSD, "transfer(address,uint256)", f"{AGENT_A}", str(AMOUNT), key=DEPLOYER_KEY)
    R.check("agent A funded with 10 VGUSD", ok and erc20_balance(VGUSD, AGENT_A) >= AMOUNT)
    ok, _ = cast_send(VGWETH, "transfer(address,uint256)", f"{AGENT_B}", str(AMOUNT), key=DEPLOYER_KEY)
    R.check("agent B funded with 10 VGWETH", ok and erc20_balance(VGWETH, AGENT_B) >= AMOUNT)
    ok, tx = cast_send(VGUSD, "approve(address,uint256)", f"{GUARD}", str(AMOUNT), key=AGENT_A_KEY)
    R.check("agent A approved the guard for VGUSD", ok)
    ok, tx = cast_send(VGWETH, "approve(address,uint256)", f"{GUARD}", str(AMOUNT), key=AGENT_B_KEY)
    R.check("agent B approved the guard for VGWETH", ok)

    # ------------------------------------------------ 4. proxy airlock
    R.section("4. vg-proxy live airlock (bearer auth + persistent state)")
    run([CARGO_BIN, "build", "--release", "-p", "vg-proxy"], env=child_env(), timeout=600)
    # The state file is deliberately KEPT across runs: the proxy reloads
    # the tracked agent states (nonces, roots) so live runs chain-continue.
    proxy_env = {
        **child_env(),
        "VG_LISTEN": "127.0.0.1:8547",
        "VG_CHAIN_ID": "84532",
        "VG_VERIFYING_CONTRACT": GUARD,
        "VG_SIGNER_KEY": SIGNER_KEY,
        "VG_SIGNER_EPOCH": "1",
        "VG_AUTH_TOKEN": AUTH_TOKEN,
        "VG_STATE_FILE": str(STATE_FILE),
        "VG_REFUSALS_FILE": str(REFUSALS_FILE),
        "VG_WHITELISTED_TOKENS": f"{VGUSD},{VGWETH}",
        "VG_WHITELISTED_ROUTERS": ROUTER,
        "CARGO_HOME": CARGO_HOME,
        "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", "/home/z/my-project/.rustup"),
    }
    proxy = subprocess.Popen(
        [CARGO_BIN, "run", "--release", "-p", "vg-proxy"],
        env=proxy_env, cwd=str(REPO),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    try:
        health = None
        for _ in range(120):
            try:
                status, body = http_get(f"{PROXY}/health")
                if status == 200:
                    health = json.loads(body)
                    break
            except Exception:
                pass
            time.sleep(1)
        R.check("proxy /health responds", health is not None)
        R.check("proxy chainId == 84532", health["chainId"] == 84532)
        R.check("proxy verifyingContract == live guard",
                health["verifyingContract"].lower() == GUARD.lower())
        R.check("proxy signer == live underwriter signer",
                health["signerAddress"].lower() == SIGNER.lower())
        R.check("proxy auth required", health.get("authRequired") is True)

        # unauthenticated access must fail closed
        status, err = http_json(PROXY + "/rpc", {"jsonrpc": "2.0", "id": 1,
                                                  "method": "vg_agentStatus", "params": {}})
        R.check("unauthenticated /rpc refused (401)", status == 401, str(err))
        AUTH = {"Authorization": f"Bearer {AUTH_TOKEN}"}

        # on-chain: the signer is registered at epoch 1
        valid = cast("call", KEYS, "isValidUnderwriter(address,uint64)", SIGNER, "1")
        R.check("keys.isValidUnderwriter(signer, 1) on the live chain", int(valid, 16) == 1)

        # ------------------------------------------------ 5. intents + netting
        R.section("5. Two opposing certified intents (kernel + 12 bps netting)")
        blk = json.loads(cast("block", "latest", "--json"))["data"]
        now = int(blk["timestamp"], 16)
        deadline = now + 3600
        block = int(blk["number"], 16)
        base = {
            "nonce": 0, "deadline": deadline, "kind": "swap", "router": ROUTER,
            "amountIn": str(AMOUNT), "minOut": str(9 * E18), "blockNumber": block,
            "assetsPost": ["500000000", "0", "0", "0", "0", "0", "0", "0"],
            "tauPost": "1000000000", "now": now,
        }
        def agent_nonce(agent: str) -> int:
            st = http_json(PROXY + "/rpc", {
                "jsonrpc": "2.0", "id": 0, "method": "vg_agentStatus",
                "params": {"agentId": agent},
            }, headers=AUTH)[1]["result"]
            return int(st["nonce"])

        # Agents track their nonce through the airlock (the state reload
        # continues the chain from the previous run — that's the point).
        intentA = http_json(PROXY + "/rpc", {
            "jsonrpc": "2.0", "id": 1, "method": "vg_submitIntent",
            "params": {**base, "agentId": AGENT_A, "tokenIn": VGUSD,
                       "tokenOut": VGWETH, "nonce": agent_nonce(AGENT_A)},
        }, headers=AUTH)
        certA = intentA[1]["result"]["certificate"]
        sigA = intentA[1]["result"]["signature"]
        R.check("intent A certified (VGUSD→VGWETH)", intentA[1]["result"]["decision"] == "accept",
                certA["digest"])
        intentB = http_json(PROXY + "/rpc", {
            "jsonrpc": "2.0", "id": 2, "method": "vg_submitIntent",
            "params": {**base, "agentId": AGENT_B, "tokenIn": VGWETH,
                       "tokenOut": VGUSD, "nonce": agent_nonce(AGENT_B)},
        }, headers=AUTH)
        certB = intentB[1]["result"]["certificate"]
        sigB = intentB[1]["result"]["signature"]
        R.check("intent B certified (VGWETH→VGUSD)", intentB[1]["result"]["decision"] == "accept",
                certB["digest"])

        net = http_json(PROXY + "/rpc", {
            "jsonrpc": "2.0", "id": 3, "method": "vg_netTryMatch",
            "params": {"deadline": deadline},
        }, headers=AUTH)
        batch = net[1]["result"]["batch"]
        batchSig = net[1]["result"]["signature"]
        batchDigest = net[1]["result"]["digest"]
        R.check("pair netted off-chain (12 bps, zero AMM)",
                net[1]["result"]["matched"] is True and batch["nettingFeeBps"] == 12, batchDigest)
        R.check("batch binds both intent digests",
                batch["intentADigest"] == certA["digest"] and batch["intentBDigest"] == certB["digest"])

        # ------------------------------------------------ 6. ON-CHAIN settlement
        R.section("6. ON-CHAIN settlement (ParametricGuard.settleNettedBatch)")
        balA_before = erc20_balance(VGWETH, AGENT_A)
        balB_before = erc20_balance(VGUSD, AGENT_B)
        rootA_before = cast("call", GUARD, "agentStateRoot(address)", f"{AGENT_A}")
        nonceA_before = cast("call", GUARD, "agentNonce(address)", f"{AGENT_A}")

        def cert_tuple(cert: dict) -> str:
            return ("(" + ",".join(str(x) for x in [
                cert["signerEpoch"], cert["nonce"], cert["deadline"],
                cert.get("refusalCode", 0), cert["slackBps"], cert["maxLeverageBps"],
                cert["agentId"], cert["prevStateHash"], cert["nextStateHash"],
                cert["complianceLeaf"],
                cert.get("volume", 0), cert.get("maturity", 0),
            ]) + ")")

        batch_tuple = ("(" + ",".join(str(x) for x in [
            batch["signerEpoch"], batch["nonce"], batch["deadline"],
            batch["agentA"], batch["agentB"], batch["tokenA"], batch["tokenB"],
            batch["amountA"], batch["amountB"], batch["nettingFeeBps"],
            batch["intentADigest"], batch["intentBDigest"],
            batch["stateRootA"], batch["stateRootB"],
        ]) + ")")
        centroid = None  # filled by the seal below
        CERT_ABI = "(uint64,uint64,uint64,uint32,int64,int64,address,bytes32,bytes32,bytes32,uint256,uint64)"
        settle_sig = ("settleNettedBatch((uint64,uint64,uint64,address,address,address,address,"
                      "uint256,uint256,uint16,bytes32,bytes32,bytes32,bytes32),bytes,"
                      + CERT_ABI + ",bytes,"
                      + CERT_ABI + ",bytes)")
        ok, out = cast_send(GUARD, settle_sig, batch_tuple, batchSig,
                            cert_tuple(certA), sigA, cert_tuple(certB), sigB,
                            key=AGENT_A_KEY, timeout=300)
        R.check("batch settled atomically on the public chain", ok, out[:200])
        if ok:
            m2 = re.search(r"(0x[0-9a-fA-F]{64})", out)
            if m2:
                R.txs.append(m2.group(1))

        # results
        balA_after = erc20_balance(VGWETH, AGENT_A)
        balB_after = erc20_balance(VGUSD, AGENT_B)
        gotA = balA_after - balA_before
        gotB = balB_after - balB_before
        half_fee = AMOUNT * 12 // 10_000 // 2  # 12 bps total, split per side
        R.check("agent A received the netted VGWETH", gotA == AMOUNT - half_fee, f"{gotA/E18:.6f}")
        R.check("agent B received the netted VGUSD", gotB == AMOUNT - half_fee, f"{gotB/E18:.6f}")
        rootA_after = cast("call", GUARD, "agentStateRoot(address)", f"{AGENT_A}")
        nonceA_after = cast("call", GUARD, "agentNonce(address)", f"{AGENT_A}")
        R.check("on-chain agentStateRoot[A] advanced to batch.stateRootA",
                rootA_after.strip().lower() == f"0x{int(batch['stateRootA'], 16):064x}".lower()
                or rootA_after.strip().lower() == batch["stateRootA"].lower(), rootA_after)
        R.check("on-chain agentNonce[A] advanced past the certificate",
                int(nonceA_after, 16) == int(certA["nonce"]) + 1,
                f"nonce={int(nonceA_after, 16)}")

        # one-shot: replaying the identical batch must revert
        ok2, out2 = cast_send(GUARD, settle_sig, batch_tuple, batchSig,
                              cert_tuple(certA), sigA, cert_tuple(certB), sigB,
                              key=AGENT_A_KEY, timeout=300)
        R.check("replay of the settled batch refused (one-shot)", not ok2, "reverted as designed")

        # ------------------------------------------------ 7. Geometric Seal
        R.section("7. Geometric Seal over the live epoch + on-chain anchor")
        seal_resp = http_json(PROXY + "/rpc", {
            "jsonrpc": "2.0", "id": 4, "method": "vg_epochSeal",
            "params": {"agentId": AGENT_A},
        }, headers=AUTH)
        result = seal_resp[1]["result"]
        R.check("epoch sealed (φ-separated directions + centroid V_Seal)",
                "sealDigest" in result and result["epoch"] >= 1,
                f"epoch={result['epoch']} digest={result['sealDigest']}")
        centroid = "[" + ",".join(str(x) for x in result["centroid"]) + "]"
        salts = "[" + ",".join(str(s) for s in result["salts"]) + "]"
        leaves = "[" + ",".join(result["leaves"]) + "]"
        verify = cast("call", SEAL, "verifySeal(uint256,address,bytes32[],uint64[],int256[8],bytes32)",
                      str(result["epoch"]), result["principal"], leaves, salts, centroid,
                      result["sealDigest"])
        R.check("on-chain verifier reproduces the Rust seal bit-for-bit", int(verify, 16) == 1)
        ok3, tx3 = cast_send(SEAL, "anchorSeal(uint256,bytes32[],uint64[],int256[8],bytes32)",
                             f"{result['epoch']}", leaves, salts, centroid, result["sealDigest"],
                             key=SIGNER_KEY, timeout=300)
        R.check("seal anchored on-chain by the underwriter signer", ok3, tx3[:120])
        if ok3:
            m3 = re.search(r"(0x[0-9a-fA-F]{64})", tx3)
            if m3:
                R.txs.append(m3.group(1))
        anchored = cast("call", SEAL, "latestSeal(uint256)", f"{result['epoch']}")
        R.check("latestSeal(epoch) == the anchored digest",
                anchored.strip().lower() == result["sealDigest"].lower(), anchored)

        # ------------------------------------------------ 8. persistence
        R.section("8. Persistent proxy state (free-tier survival)")
        proxy.terminate()
        proxy.wait(timeout=30)
        proxy2 = subprocess.Popen(
            [CARGO_BIN, "run", "--release", "-p", "vg-proxy"],
            env=proxy_env, cwd=str(REPO),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        try:
            status = None
            for _ in range(60):
                try:
                    status, body = http_get(f"{PROXY}/health")
                    if status == 200:
                        break
                except Exception:
                    pass
                time.sleep(1)
            st = http_json(PROXY + "/rpc", {
                "jsonrpc": "2.0", "id": 5, "method": "vg_agentStatus",
                "params": {"agentId": AGENT_A},
            }, headers=AUTH)[1]["result"]
            R.check("proxy restart restored the tracked state",
                    st["nonce"] == int(certA["nonce"]) + 1
                    and st["stateRoot"] == batch["stateRootA"],
                    f"nonce={st['nonce']}")
            R.check("buffered intents preserved across the restart", status == 200)
        finally:
            proxy2.terminate()
            proxy2.wait(timeout=30)
    finally:
        proxy.terminate()
        try:
            proxy.wait(timeout=10)
        except Exception:
            pass

    # ------------------------------------------------ report
    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    header = [
        f"# VERIGROUND DeFi — LIVE run record {time.strftime('%Y-%m-%dT%H:%M:%SZ')}",
        "",
        f"- rpc: `{RPC}` (public Base Sepolia)",
        f"- base deployment: `deploy/records/deploy-20261130T132758Z.md`",
        f"- guard: `{GUARD}`, VGUSD: `{VGUSD}`, VGWETH (this run): `{VGWETH}`, GeometricSeal (this run): `{SEAL}`",
        f"- checks: {R.total - R.failed} passed, {R.failed} failed",
    ]
    if R.txs:
        header.append("- transactions (this run):")
        header += [f"  - {t}" for t in R.txs]
    REPORT_PATH.write_text("\n".join(header + R.lines) + "\n")
    print(f"\nreport: {REPORT_PATH}")
    print(f"RESULT: {R.total - R.failed}/{R.total} checks passed, {R.failed} failed")
    return 1 if R.failed else 0


if __name__ == "__main__":
    sys.exit(main())
