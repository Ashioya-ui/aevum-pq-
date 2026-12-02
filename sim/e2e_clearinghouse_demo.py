#!/usr/bin/env python3
"""sim/e2e_clearinghouse_demo.py — VERIGROUND DeFi v0.1 end-to-end demo.

Runs the whole machine clearinghouse against a local Anvil node
(`--chain-id 84532`, the Base Sepolia id, so the EIP-712 domain of the
underwriter certificates binds identically off-chain and on-chain):

  1. Deploy the full wiring (forge script: token, keys, vault, guard, cds)
     plus a second demo token for the two-sided netting pair.
  2. Fund the parties: senior/junior tranches, agent collateral, A2A
     tokens, CDS collateral/premium — all with approvals.
  3. Start vg-proxy bound to the deployed guard (the EIP-712
     verifyingContract) and its deployed tokens.
  4. Category 2 — submit two opposing certified intents through the
     JSON-RPC airlock, net them (12 bps internal spread, zero AMM), settle
     the batch atomically on-chain, and verify balances, state roots and
     the one-shot batch digest.
  5. Category 1 — a certified prime-credit draw (bounded by the
     certificate's maxLeverageBps) plus a full fee-first repayment.
  6. Category 4 — an agent-CDS on the slack parameter: a fresh certified
     low-slack report triggers the payout from the seller's full
     collateral.
  7. Category 3 — anchor the epoch compliance Merkle root (exported by
     the proxy) and verify an inclusion proof on-chain.

Prints and saves the Clearinghouse Verification Report.

Requires (all project-local): the Foundry toolchain at
$VG_DEMO_FOUNDRY_DIR (default /home/z/my-project/.foundry) and the Rust
toolchain at $CARGO_HOME/$RUSTUP_HOME (default /home/z/my-project/.cargo,
.rustup). Everything the demo writes stays inside the repository.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

# ---------------------------------------------------------------- locations
REPO = Path(__file__).resolve().parent.parent
SIM = REPO / "sim"
CONTRACTS = REPO / "contracts"
FOUNDRY = Path(os.environ.get("VG_DEMO_FOUNDRY_DIR", "/home/z/my-project/.foundry"))
CARGO_HOME = Path(os.environ.get("CARGO_HOME", "/home/z/my-project/.cargo"))
RUSTUP_HOME = Path(os.environ.get("RUSTUP_HOME", "/home/z/my-project/.rustup"))
ANVIL_PORT = int(os.environ.get("VG_DEMO_ANVIL_PORT", "8545"))
PROXY_PORT = int(os.environ.get("VG_DEMO_PROXY_PORT", "8547"))
RPC = f"http://127.0.0.1:{ANVIL_PORT}"
PROXY = f"http://127.0.0.1:{PROXY_PORT}"
DEMO_HOME = SIM / ".demo-home"  # keeps every toolchain write inside the repo
REPORT_PATH = SIM / "Clearinghouse_Verification_Report.txt"

FORGE = str(FOUNDRY / "forge")
CAST = str(FOUNDRY / "cast")
ANVIL = str(FOUNDRY / "anvil")
MNEMONIC = "test test test test test test test test test test test junk"  # anvil default

E18 = 10**18

# The deployed parties: deterministic anvil mnemonic accounts.
ACCT = {}  # name -> (address, private key)


class Report:
    def __init__(self) -> None:
        self.lines: list[str] = []
        self.failed = 0
        self.total = 0

    def check(self, name: str, ok: bool, detail: str = "") -> bool:
        self.total += 1
        if not ok:
            self.failed += 1
        mark = "PASS" if ok else "FAIL"
        line = f"  [{mark}] {name}" + (f" — {detail}" if detail else "")
        print(line)
        self.lines.append(line)
        return ok

    def note(self, text: str) -> None:
        print(f"  {text}")
        self.lines.append(f"  {text}")

    def section(self, title: str) -> None:
        banner = f"\n=== {title} ==="
        print(banner)
        self.lines.append(banner)

    def finish(self) -> bool:
        banner = f"\n{'=' * 62}\nCLEARINGHOUSE VERIFICATION REPORT — " \
                 f"{self.total - self.failed}/{self.total} checks passed\n{'=' * 62}"
        print(banner)
        self.lines.append(banner)
        if self.failed == 0:
            tail = "ALL CHECKS PASSED — the machine clearinghouse is consistent\n" \
                   "(Lean 4 kernel bridge → Rust verify_tx → EIP-712 certificates →\n" \
                   " on-chain settlement, all four primitives)."
        else:
            tail = f"{self.failed} CHECK(S) FAILED — see the lines marked FAIL above."
        print(tail)
        self.lines.append(tail)
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text("\n".join(self.lines) + "\n")
        print(f"\nreport saved: {REPORT_PATH}")
        return self.failed == 0


REPORT = Report()


# ---------------------------------------------------------------- utilities
def run(cmd: list[str], cwd: Path | None = None, env: dict | None = None,
        timeout: int = 240) -> subprocess.CompletedProcess:
    e = dict(os.environ)
    if env:
        e.update(env)
    return subprocess.run(cmd, cwd=str(cwd) if cwd else None, env=e,
                          capture_output=True, text=True, timeout=timeout)


def child_env() -> dict:
    """Project-local environment for forge/cast/anvil children."""
    env = {
        "PATH": f"{FOUNDRY}:{CARGO_HOME}/bin:{os.environ.get('PATH', '')}",
        "HOME": str(DEMO_HOME),
        "CARGO_HOME": str(CARGO_HOME),
        "RUSTUP_HOME": str(RUSTUP_HOME),
    }
    return env


def wait_for_rpc(url: str, tries: int = 60) -> bool:
    for _ in range(tries):
        try:
            with urllib.request.urlopen(
                urllib.request.Request(
                    url,
                    data=json.dumps(
                        {"jsonrpc": "2.0", "id": 1, "method": "eth_chainId"}
                    ).encode(),
                    headers={"content-type": "application/json"},
                ),
                timeout=2,
            ) as r:
                return json.loads(r.read())["result"] == "0x14a34"  # 84532
        except Exception:
            time.sleep(0.5)
    return False


def cast_call(args: list[str]) -> str:
    r = run([CAST, "call", *args, "--rpc-url", RPC], env=child_env())
    if r.returncode != 0:
        raise RuntimeError(f"cast call failed: {r.stderr}\nargs: {args}")
    return r.stdout.strip()


def call_bool(token: str, sig: str, args: list[str]) -> bool:
    """`cast call` returns the raw ABI word: bools are `0x…01` / `0x…00`."""
    return int(cast_call([token, sig, *args]), 16) == 1


def cast_send(key: str, to: str, sig: str, args: list[str]) -> str:
    r = run([CAST, "send", str(to), sig, *args, "--rpc-url", RPC,
             "--private-key", key], env=child_env())
    if r.returncode != 0:
        raise RuntimeError(f"cast send failed: {r.stderr}\nsig: {sig}\nargs: {args}")
    m = re.search(r"transactionHash '(0x[0-9a-fA-F]{64})'", r.stdout)
    return m.group(1) if m else ""


def erc20_balance(token: str, who: str) -> int:
    out = cast_call([token, "balanceOf(address)", who])
    return int(out, 16)


# The v0.2 airlock is fail-closed: the demo proxy runs with a fixed
# demo bearer token (local-only anvil rehearsal).
DEMO_TOKEN = "e2e-demo-bearer"


def proxy_rpc(method: str, params: dict, id_: int = 1) -> dict:
    body = json.dumps({"jsonrpc": "2.0", "id": id_, "method": method,
                       "params": params}).encode()
    req = urllib.request.Request(f"{PROXY}/rpc", data=body,
                                 headers={"content-type": "application/json",
                                          "authorization": f"Bearer {DEMO_TOKEN}"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read())["result"]


def proxy_get(path: str) -> dict | str:
    req = urllib.request.Request(f"{PROXY}{path}",
                                 headers={"authorization": f"Bearer {DEMO_TOKEN}"})
    with urllib.request.urlopen(req, timeout=30) as r:
        txt = r.read().decode()
    try:
        return json.loads(txt)
    except json.JSONDecodeError:
        return txt


def derive_accounts() -> None:
    """The deterministic anvil accounts (first 10 are funded with ETH)."""
    for i in range(10):
        r = run([CAST, "wallet", "private-key", MNEMONIC, str(i)], env=child_env())
        key = r.stdout.strip()
        if not key.lower().startswith("0x") or len(key) != 66:
            raise RuntimeError(f"cast wallet private-key failed at index {i}: "
                               f"{r.stderr or r.stdout!r}")
        r2 = run([CAST, "wallet", "address", "--private-key", key], env=child_env())
        ACCT[f"a{i}"] = (r2.stdout.strip(), key)


def i2hex(x: int) -> str:
    return "0x" + format(x, "x")


CERT_T = "(uint64,uint64,uint64,uint32,int64,int64,address,bytes32,bytes32,bytes32,uint256,uint64)"
BATCH_T = ("(uint64,uint64,uint64,address,address,address,address,"
           "uint256,uint256,uint16,bytes32,bytes32,bytes32,bytes32)")
SETTLE_SIG = f"settleNettedBatch({BATCH_T},bytes,{CERT_T},bytes,{CERT_T},bytes)"
CREDIT_SIG = f"executePrimeCredit({CERT_T},bytes,uint256)"
CERTDIGEST_SIG = f"certDigest({CERT_T})"


def cert_args(cert: dict) -> str:
    """The EIP-712 ActionCertificate as one parenthesized cast tuple arg."""
    vals = [
        str(int(cert["signerEpoch"])), str(int(cert["nonce"])),
        str(int(cert["deadline"])), str(int(cert.get("refusalCode", 0))),
        str(int(cert["slackBps"])), str(int(cert["maxLeverageBps"])),
        cert["agentId"], cert["prevStateHash"], cert["nextStateHash"],
        cert["complianceLeaf"],
        str(int(cert.get("volume", 0))), str(int(cert.get("maturity", 0))),
    ]
    return "(" + ",".join(vals) + ")"


def batch_args(batch: dict) -> str:
    """The NettedBatchCertificate as one parenthesized cast tuple arg."""
    vals = [
        str(int(batch["signerEpoch"])), str(int(batch["nonce"])),
        str(int(batch["deadline"])),
        batch["agentA"], batch["agentB"], batch["tokenA"], batch["tokenB"],
        str(int(batch["amountA"])), str(int(batch["amountB"])),
        str(int(batch["nettingFeeBps"])),
        batch["intentADigest"], batch["intentBDigest"],
        batch["stateRootA"], batch["stateRootB"],
    ]
    return "(" + ",".join(vals) + ")"


# ---------------------------------------------------------------- main flow
def main() -> int:
    print("VERIGROUND DeFi v0.1 — e2e Clearinghouse Verification demo")
    print(f"repo: {REPO}")

    # ---------------- 0. preflight ----------------
    REPORT.section("0. Preflight & toolchains")
    for tool, path in [("forge", FORGE), ("cast", CAST), ("anvil", ANVIL)]:
        REPORT.check(f"{tool} available at {path}", Path(path).is_file())
    REPORT.check("cargo available", (CARGO_HOME / "bin/cargo").is_file())
    if REPORT.failed:
        return finish()

    # Project-local HOME for the Foundry children (every write stays in the
    # repo). Seed the solc compiler cache if it is not there yet.
    (DEMO_HOME / ".local/share").mkdir(parents=True, exist_ok=True)
    svm = DEMO_HOME / ".local/share/svm"
    if not svm.exists():
        src = Path.home() / ".local/share/svm"
        if src.exists():
            subprocess.run(["cp", "-r", str(src), str(svm)], check=True)
    env = child_env()

    r = run([str(CARGO_HOME / "bin/cargo"), "build", "-p", "vg-proxy"],
            cwd=REPO, env=env, timeout=600)
    REPORT.check("cargo build -p vg-proxy", r.returncode == 0, r.stderr[-400:] if r.returncode else "")
    if REPORT.failed:
        return finish()
    proxy_bin = REPO / "target/debug/vg-proxy"

    # ---------------- 1. anvil ----------------
    REPORT.section("1. Local Anvil (chainId 84532)")
    anvil = subprocess.Popen(
        [ANVIL, "--chain-id", "84532", "--port", str(ANVIL_PORT),
         "--block-time", "1", "--silent"],
        env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    try:
        ok = wait_for_rpc(RPC)
        REPORT.check("anvil up, eth_chainId == 84532 (Base Sepolia id)", ok)
        if not ok:
            return finish()

        # ---------------- 2. deploy ----------------
        REPORT.section("2. Deploy (forge script script/Deploy.s.sol)")
        r = run([FORGE, "script", "script/Deploy.s.sol", "--broadcast",
                 "--rpc-url", RPC, "--private-key",
                 "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80"],
                cwd=CONTRACTS, env=env, timeout=600)
        deployed = dict(re.findall(r"^\s*(\w[\w ]*?)\s+:\s+(0x[0-9a-fA-F]{40})\s*$",
                                   r.stdout, re.MULTILINE))
        for want in ["token", "keys", "vault", "guard", "cds", "dev signer"]:
            REPORT.check(f"deployed {want}", want in deployed and len(deployed.get(want, "")) > 0,
                         deployed.get(want, "MISSING"))
        if REPORT.failed:
            print(r.stdout[-2000:], r.stderr[-2000:])
            return finish()
        TOKEN, KEYS, VAULT, GUARD, CDS = (deployed["token"], deployed["keys"],
                                           deployed["vault"], deployed["guard"],
                                           deployed["cds"])
        DEV_SIGNER = deployed["dev signer"]
        REPORT.note(f"guard (EIP-712 verifyingContract): {GUARD}")

        # The second leg of the A2A pair: a WETH-style demo token.
        r = run([FORGE, "create", "src/mocks/MockToken.sol:MockToken",
                 "--broadcast",
                 "--rpc-url", RPC, "--private-key",
                 "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80",
                 "--constructor-args", "VERIGROUND Demo WETH", "VGWETH",
                 str(1_000_000_000 * E18)],
                cwd=CONTRACTS, env=env, timeout=600)
        m = re.search(r"Deployed to: (0x[0-9a-fA-F]{40})", r.stdout)
        WETH = m.group(1) if m else ""
        REPORT.check("deployed VGWETH (the second netting leg)", bool(WETH), WETH)
        if not WETH:
            print(r.stdout[-1500:], r.stderr[-1500:])
            return finish()

        derive_accounts()
        guardian = ACCT["a0"]
        REPORT.check("derived 10 deterministic anvil accounts", len(ACCT) == 10)

        # ---------------- 3. fund + approve ----------------
        REPORT.section("3. Tranches, collateral, approvals")

        def fund(to: str, token: str, amount: int) -> None:
            cast_send(guardian[1], token, "mint(address,uint256)", [to, str(amount)])

        def approve(who: tuple, spender: str, token: str) -> None:
            cast_send(who[1], token, "approve(address,uint256)",
                      [spender, i2hex(2**256 - 1)])

        senior, junior = ACCT["a1"], ACCT["a2"]
        cds_seller, cds_buyer = ACCT["a3"], ACCT["a7"]
        agent_a, agent_b, agent_c = ACCT["a4"], ACCT["a5"], ACCT["a6"]

        fund(senior[0], TOKEN, 1_000_000 * E18)
        fund(junior[0], TOKEN, 100_000 * E18)
        fund(agent_a[0], TOKEN, 10_000 * E18)  # collateral + repay buffer
        fund(cds_seller[0], TOKEN, 1_000 * E18)
        fund(cds_buyer[0], TOKEN, 100 * E18)
        fund(agent_a[0], WETH, 1_000 * E18)  # the A2A input token of A
        fund(agent_b[0], TOKEN, 1_000 * E18)  # the A2A input token of B

        approve(senior, VAULT, TOKEN)
        approve(junior, VAULT, TOKEN)
        approve(agent_a, VAULT, TOKEN)
        approve(agent_a, GUARD, WETH)
        approve(agent_a, GUARD, TOKEN)
        approve(agent_b, GUARD, TOKEN)
        approve(agent_b, GUARD, WETH)
        approve(cds_seller, CDS, TOKEN)
        approve(cds_buyer, CDS, TOKEN)

        cast_send(senior[1], VAULT, "depositSenior(uint256)", [str(1_000_000 * E18)])
        cast_send(junior[1], VAULT, "depositJunior(uint256)", [str(100_000 * E18)])
        cast_send(agent_a[1], VAULT, "depositCollateral(address,uint256)",
                  [agent_a[0], str(1_000 * E18)])
        tvl = int(cast_call([VAULT, "tvl()"]), 16)
        REPORT.check("vault TVL funded", tvl >= 1_101_000 * E18, f"{tvl / E18:,.0f} VGUSD")

        # ---------------- 4. proxy ----------------
        REPORT.section("4. vg-proxy bound to the deployed guard")
        proxy = subprocess.Popen(
            [str(proxy_bin)],
            cwd=REPO,
            env={**env, "VG_LISTEN": f"127.0.0.1:{PROXY_PORT}",
                 "VG_CHAIN_ID": "84532", "VG_VERIFYING_CONTRACT": GUARD,
                 "VG_SIGNER_EPOCH": "1",
                 "VG_WHITELISTED_ROUTERS": GUARD,
                 "VG_WHITELISTED_TOKENS": f"{WETH},{TOKEN}",
                 "VG_AUTH_TOKEN": DEMO_TOKEN,
                 "VG_REFUSALS_FILE": str(SIM / ".demo-refusals.jsonl")},
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        health = None
        for _ in range(60):
            try:
                health = proxy_get("/health")
                break
            except Exception:
                time.sleep(0.5)
        REPORT.check("proxy /health responds", isinstance(health, dict))
        if not isinstance(health, dict):
            return finish()
        REPORT.check("proxy chainId == 84532", health["chainId"] == 84532)
        REPORT.check("proxy verifyingContract == guard",
                     health["verifyingContract"].lower() == GUARD.lower())
        signer_addr = health["signerAddress"]
        valid = cast_call([KEYS, "isValidUnderwriter(address,uint64)",
                           signer_addr, "1"])
        REPORT.check("proxy dev signer registered on-chain at epoch 1",
                     int(valid, 16) == 1, f"signer {signer_addr}")

        # ---------------- 5. Category 2 — A2A netting ----------------
        REPORT.section("5. Category 2 — A2A dark pool netting (12 bps, zero AMM)")

        def submit(agent: tuple, nonce: int, token_in: str, token_out: str,
                   amount: int, min_out: int, kind: str = "swap",
                   assets=None, tau=None, maturity: int = 0) -> dict:
            params = {
                "agentId": agent[0], "nonce": nonce, "deadline": 2**64 - 1,
                "kind": kind, "router": GUARD, "tokenIn": token_in,
                "tokenOut": token_out, "amountIn": str(amount),
                "minOut": str(min_out), "blockNumber": 1,
                "assetsPost": assets or ["500000000", "0", "0", "0", "0", "0", "0", "0"],
                "tauPost": str(tau or 1_000_000_000),
            }
            # v0.2: credit intents must submit their signed maturity.
            if kind == "credit":
                params["maturity"] = str(maturity)
            return proxy_rpc("vg_submitIntent", params)

        amt = 10 * E18
        res_a = submit(agent_a, 0, WETH, TOKEN, amt, 9 * E18)
        REPORT.check("intent A (VGWETH→VGUSD) certified by verify_tx",
                     res_a.get("decision") == "accept")
        res_b = submit(agent_b, 0, TOKEN, WETH, amt, 9 * E18)
        REPORT.check("intent B (VGUSD→VGWETH) certified by verify_tx",
                     res_b.get("decision") == "accept")
        if res_a.get("decision") != "accept" or res_b.get("decision") != "accept":
            print(res_a, res_b)
            return finish()
        cert_a, sig_a = res_a["certificate"], res_a["signature"]
        cert_b, sig_b = res_b["certificate"], res_b["signature"]

        # The off-chain EIP-712 digest equals the on-chain one (Layer
        # cross-check: Rust signer ↔ ParametricGuard.certDigest).
        onchain_digest = cast_call([GUARD, CERTDIGEST_SIG, cert_args(cert_a)])
        onchain_hex = "0x" + format(int(onchain_digest, 16), "064x")
        REPORT.check("off-chain cert digest == on-chain certDigest",
                     onchain_hex == cert_a["digest"], cert_a["digest"])

        net = proxy_rpc("vg_netTryMatch", {"deadline": 2**64 - 1}, 2)
        REPORT.check("pair netted off-chain", net.get("matched") is True)
        if not net.get("matched"):
            print(net)
            return finish()
        batch, batch_sig = net["batch"], net["signature"]
        REPORT.check("netting spread is 12 bps", batch["nettingFeeBps"] == 12)
        REPORT.check("batch binds intent A's digest",
                     batch["intentADigest"] == cert_a["digest"])
        REPORT.check("batch binds intent B's digest",
                     batch["intentBDigest"] == cert_b["digest"])

        bal_b_before = erc20_balance(WETH, agent_b[0])
        bal_a_before = erc20_balance(TOKEN, agent_a[0])
        fee_before_w = erc20_balance(WETH, guardian[0])
        fee_before_u = erc20_balance(TOKEN, guardian[0])

        cast_send(guardian[1], GUARD, SETTLE_SIG,
                  [batch_args(batch), batch_sig, cert_args(cert_a), sig_a,
                   cert_args(cert_b), sig_b])
        # Balances: 12 bps of the 10e18 matched notional = 0.012e18, split
        # 50/50: each side delivers its amount minus 0.006e18.
        got_w = erc20_balance(WETH, agent_b[0]) - bal_b_before
        got_u = erc20_balance(TOKEN, agent_a[0]) - bal_a_before
        fee_w = erc20_balance(WETH, guardian[0]) - fee_before_w
        fee_u = erc20_balance(TOKEN, guardian[0]) - fee_before_u
        REPORT.check("agent B received the netted VGWETH (zero AMM)",
                     got_w == amt - 6 * 10**15, f"{got_w / E18:.6f}")
        REPORT.check("agent A received the netted VGUSD",
                     got_u == amt - 6 * 10**15, f"{got_u / E18:.6f}")
        REPORT.check("feeTo captured both 12 bps legs",
                     fee_w == 6 * 10**15 and fee_u == 6 * 10**15,
                     f"weth {fee_w / E18:.6f} + usd {fee_u / E18:.6f}")

        root_a = cast_call([GUARD, "agentStateRoot(address)", agent_a[0]])
        REPORT.check("on-chain agentStateRoot[A] == batch.stateRootA",
                     f"{int(root_a, 16):064x}" == batch["stateRootA"][2:])
        nonce_a = int(cast_call([GUARD, "agentNonce(address)", agent_a[0]]), 16)
        REPORT.check("on-chain agentNonce[A] advanced to 1", nonce_a == 1)
        settled = cast_call([GUARD, "settledBatch(bytes32)", net["digest"]])
        REPORT.check("batch digest is one-shot settled", int(settled, 16) == 1)

        # ---------------- 6. Category 1 — prime credit ----------------
        REPORT.section("6. Category 1 — prime credit draw + fee-first repayment")
        # The certified post-state continues A's trajectory (tau 1.0 → 1.1).
        now_ts = int(run([CAST, "block", "latest", "--rpc-url", RPC,
                          "--field", "timestamp"], env=env).stdout.strip())
        credit_maturity = now_ts + 30 * 86400
        draw = 1_000 * E18
        # v0.2: the certificate signs the draw volume — the intended
        # principal (1_000e18) must be the certified amountIn.
        res_c = submit(agent_a, 1, WETH, TOKEN, draw, 9 * 10**17, kind="credit",
                       assets=["450000000", "0", "0", "0", "0", "0", "0", "0"],
                       tau=1_100_000_000, maturity=credit_maturity)
        REPORT.check("credit intent certified", res_c.get("decision") == "accept",
                     res_c.get("reason", ""))
        if res_c.get("decision") != "accept":
            print(res_c)
            return finish()
        cert_c, sig_c = res_c["certificate"], res_c["signature"]
        slack = int(cert_c["slackBps"])
        lev = int(cert_c["maxLeverageBps"])
        REPORT.note(f"slackBps={slack} → maxLeverageBps={lev} (≤ 5.0x), "
                    f"feeBps={cert_c['feeBps']}")
        fee = draw * int(cert_c["feeBps"]) // 10_000
        bal_a_before = erc20_balance(TOKEN, agent_a[0])
        cast_send(guardian[1], GUARD, CREDIT_SIG,
                  [cert_args(cert_c), sig_c, str(draw)])
        got = erc20_balance(TOKEN, agent_a[0]) - bal_a_before
        REPORT.check("undercollateralized draw paid out (collateral 1_000, draw 1_000)",
                     got == draw, f"{got / E18:,.0f} VGUSD")
        debt = int(cast_call([VAULT, "debtOf(address)", agent_a[0]]), 16)
        REPORT.check("debt = principal + feeBps·principal", debt == draw + fee,
                     f"{debt / E18:.4f}")
        junior_before = int(cast_call([VAULT, "juniorAssets()"]), 16)
        cast_send(agent_a[1], VAULT, "repay(address,uint256)",
                  [agent_a[0], str(draw + fee)])
        debt0 = int(cast_call([VAULT, "debtOf(address)", agent_a[0]]), 16)
        junior_after = int(cast_call([VAULT, "juniorAssets()"]), 16)
        REPORT.check("repayment cleared the debt", debt0 == 0)
        REPORT.check("fee flowed to the junior (first-loss) tranche",
                     junior_after - junior_before == fee,
                     f"+{(junior_after - junior_before) / E18:.4f}")

        # ---------------- 7. Category 4 — agent CDS ----------------
        REPORT.section("7. Category 4 — agent-CDS on the slack parameter")
        notional, premium = 250 * E18, 2 * E18 + 50 * 10**16
        cast_send(cds_seller[1], CDS, "sellProtection(address,uint256,uint256,uint256,uint64)",
                  [agent_c[0], str(notional), "9900", "100", str(7 * 86400)])
        r = run([CAST, "call", CDS, "protections(uint256)", "0", "--rpc-url", RPC],
                env=env)
        # The raw struct-getter word embeds the seller address as padded
        # hex — match without the 0x prefix.
        REPORT.check("protection listed (fully collateralized)",
                     cds_seller[0].lower().removeprefix("0x") in r.stdout.lower())
        cast_send(cds_buyer[1], CDS, "buyProtection(uint256)", ["0"])
        # A fresh certified low-slack report for the protected agent.
        res_d = submit(agent_c, 0, WETH, TOKEN, E18, 9 * 10**17,
                       assets=["1900000000", "0", "0", "0", "0", "0", "0", "0"])
        REPORT.check("low-slack drift intent certified",
                     res_d.get("decision") == "accept")
        if res_d.get("decision") != "accept":
            print(res_d)
            return finish()
        cert_d, sig_d = res_d["certificate"], res_d["signature"]
        slack_d = int(cert_d["slackBps"])
        REPORT.check("certified slack 975 bps < strike 9_900 bps",
                     slack_d < 9900, f"slackBps={slack_d}")
        bal_buyer_before = erc20_balance(TOKEN, cds_buyer[0])
        bal_seller_before = erc20_balance(TOKEN, cds_seller[0])
        cds_sig = f"triggerBreach(uint256,{CERT_T},bytes)"
        cast_send(cds_buyer[1], CDS, cds_sig,
                  ["0", cert_args(cert_d), sig_d])
        # v0.2 pull-based payouts: the state machine advanced; each side
        # now claims its payout.
        cast_send(cds_buyer[1], CDS, "claimBreachPayout(uint256)", ["0"])
        cast_send(cds_seller[1], CDS, "claimSellerPayout(uint256)", ["0"])
        paid = erc20_balance(TOKEN, cds_buyer[0]) - bal_buyer_before
        kept = erc20_balance(TOKEN, cds_seller[0]) - bal_seller_before
        REPORT.check("breach paid the buyer from the seller's full collateral",
                     paid == notional, f"{paid / E18:,.0f} VGUSD")
        REPORT.check("seller kept the premium", kept == premium,
                     f"{kept / E18:.4f}")

        # ---------------- 8. Category 3 — compliance anchoring ----------------
        REPORT.section("8. Category 3 — proof-of-control Merkle anchoring")
        q = urllib.parse.quote(agent_a[0])
        proof_json = proxy_get(f"/compliance/epoch-proof?agent={q}&index=0")
        root = proof_json["root"]
        leaf = proof_json["leaf"]
        proof_list = proof_json["proof"]
        REPORT.check("epoch proof exported (root + inclusion proof)",
                     root.startswith("0x") and len(proof_list) > 0,
                     f"{proof_json.get('leaves')} leaves")
        cast_send(guardian[1], GUARD, "anchorComplianceRoot(address,bytes32)",
                  [agent_a[0], root])
        proof_arg = "[" + ",".join(proof_list) + "]"
        ok = call_bool(GUARD, "verifyComplianceLeaf(address,bytes32,uint256,bytes32[])",
                       [agent_a[0], leaf, "0", proof_arg])
        REPORT.check("compliance leaf verifies on-chain against the anchored root",
                     ok)
        wrong = call_bool(GUARD, "verifyComplianceLeaf(address,bytes32,uint256,bytes32[])",
                          [agent_a[0], leaf, "1", proof_arg])
        REPORT.check("wrong index does not verify (index-bound)", not wrong)

        refusals = proxy_get("/refusals")
        REPORT.note(f"fail-closed refusal log exported ({len(str(refusals).strip().splitlines())} lines)")

        return finish()
    finally:
        for p in ("proxy", "anvil"):
            proc = locals().get(p)
            if proc is not None:
                proc.terminate()
                try:
                    proc.wait(timeout=10)
                except Exception:
                    proc.kill()


def finish() -> int:
    return 0 if REPORT.finish() else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
    except Exception as exc:  # surface the failure, still write the report
        import traceback

        traceback.print_exc()
        REPORT.note(f"UNEXPECTED ERROR: {exc}")
        REPORT.failed += 1  # an abort IS a failed check
        sys.exit(finish())
