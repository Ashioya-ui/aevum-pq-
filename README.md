# Veriground DeFi — v0.1 (Machine Clearinghouse)

**A formally verified clearinghouse for autonomous on-chain AI agents.**
One Lean 4 → Rust mathematical engine underwrites, nets, and settles trades
between AI trading agents — and the proofs, the code, and the chain all agree.

> **Status: public testnet demo (Base Sepolia).** Contracts are deployed and
> read back on-chain, the signing proxy is live, and the full test matrix
> passes. This is **not** an audited production system — see
> [What is real today](#what-is-real-today).

## The problem

Autonomous trading agents transact at machine speed, but nothing on-chain
decides *whether an agent should still be allowed to trade* as its state
evolves. Veriground puts a mathematical underwriter in that slot: every agent
intent is checked against a Lean 4-verified trajectory condition before it is
signed, and every signed certificate is settled by a contract that re-checks
the same rules.

## What's inside

| Primitive | Contract | What it does |
| --- | --- | --- |
| Underwriter keys | `UnderwriterKeyManager` | Signer epochs, RBAC, rotation, autonomous self-freeze on default |
| Execution guard | `ParametricGuard` | EIP-712 verifier: settles agent intents and A2A netted batches, enforces payout caps |
| Prime credit | `PrimeCreditVault` | Two-tier first-loss waterfall, 5x leverage bound, 1%/5% TVL caps |
| Agent CDS | `AgentCDSMarket` | Fully collateralized protection with parametric breach triggers |

Off-chain, the `vg-proxy` JSON-RPC airlock (`/rpc`, `/refusals`,
`/compliance/epoch-proof`) signs only compliant intents and runs A2A
dark-pool netting at a 12 bps spread.

## How it works — three layers that must agree

```
Lean 4 proofs ──> Rust kernel ──> Solidity contracts ──> Base Sepolia
 (soundness)      (i128 mirror)   (EIP-712 settlement)
```

1. **Layer 1 — `lean/` (the proof).** Lean 4.36, zero Mathlib, zero `sorry`.
   The online underwriting invariant (`StepCertified` preserves `Underwritten`)
   and the tight regression budget `B₀ = ε·τ_H²` (constant 1, improving the
   general `2ετ_H²`) are fully proven. See
   [docs/lorentz_bridge_derivation.md](docs/lorentz_bridge_derivation.md).
2. **Layer 2 — `crates/` (the kernel).** `vg-core` mirrors the proof in
   checked i128 fixed point (scale 10⁹), always rounding toward refusal; the
   deep certification window is filled by a machine-found 16-state
   trajectory. `vg-proxy` is the JSON-RPC airlock above.
3. **Layer 3 — `contracts/` (the machine).** Foundry/Solidity 0.8.24.
   `ParametricGuard` recovers each EIP-712 signature with `ECDSA.recover`,
   checks signer epoch + `agentStateRoot`/nonce continuity, and enforces
   per-tx (1% TVL) and rolling (5% TVL) payout caps. The e2e demo asserts the
   off-chain digest equals the on-chain `certDigest` **byte-for-byte**.

## Repository layout

```
lean/       Layer 1 — proofs (SelfApproaching, LorentzSieve, LorentzUnderwriter)
crates/     Layer 2 — vg-core kernel (policy, lorentz, attestation, bench)
            + vg-proxy JSON-RPC airlock and A2A netting
contracts/  Layer 3 — Foundry project, 6 test suites, deploy script
deploy/     One-command deployment kit + records of past deploys
sim/        End-to-end demo + the report of the last run
docs/       DEPLOYMENT.md (runbook), lorentz_bridge_derivation.md (math)
```

## Verification status

| Layer | Command | Result |
| --- | --- | --- |
| Lean 4.36 (no Mathlib) | `lake build` | 0 errors / 0 warnings / 0 `sorry` |
| Rust kernel | `cargo test -p vg-core` | 25/25 |
| Rust proxy | `cargo test -p vg-proxy` | 4/4 |
| Kernel bench | `cargo bench -p vg-core` | accept p99 6.2–8.0 µs (target < 10 µs) |
| Contracts | `forge test -vvv` | 51/51 across 6 suites |
| E2E demo | `python sim/e2e_clearinghouse_demo.py` | 45/45 checks (report in `sim/`) |
| On-chain readback | `deploy/deploy_base_sepolia.sh` | 8/8 passed (records in `deploy/records/`) |

## Quickstart

Prerequisites: [Lean 4 via elan](https://github.com/leanprover/elan) (4.36),
Rust 1.100+, Foundry 1.10+ (forge/cast/anvil), Python 3.10+.

```bash
# 1. Layer 1 — the proofs
cd lean && lake build

# 2. Layer 2 — kernel + proxy
cd .. && cargo test --workspace && cargo bench -p vg-core

# 3. Layer 3 — the contracts
cd contracts && forge build && forge test -vvv

# 4. End-to-end demo (starts its own Anvil + proxy, deploys everything,
#    runs all four primitives, writes the verification report)
cd .. && python sim/e2e_clearinghouse_demo.py
```

## Deploy to Base Sepolia

One command: pre-flight build + tests, broadcast with `--slow`, on-chain
readback, and a deployment record written to `deploy/records/`:

```bash
DEPLOYER_KEY=0x… \
DEPLOY_SIGNER_ADDRESS=0x… \   # the vg-proxy underwriter signer (cast wallet new)
bash deploy/deploy_base_sepolia.sh
```

All parameters are env-driven with demo defaults (token, guardian, signer
epoch, caps, self-freeze threshold). Monitoring: `deploy/post_deploy_check.sh`
re-verifies the wiring read-only. Full procedure — prerequisites, key
separation, proxy env (`deploy/proxy.env.example`), smoke flow, ops runbook:
**[docs/DEPLOYMENT.md](docs/DEPLOYMENT.md)**.

The latest live record is
`deploy/records/deploy-20261130T132758Z.md` (Base Sepolia, 8/8 readback,
all transaction hashes included).

## What is real today

- ✅ Contracts deployed on Base Sepolia; on-chain readback passed (8/8).
- ✅ `vg-proxy` signs compliant intents; replays are refused and logged.
- ✅ Lean, Rust, Foundry, and e2e test matrices all green (table above).
- ⚠️ No certificate has been settled on-chain yet — signing is proven
  end-to-end, live settlement is the next milestone.
- ⚠️ VGUSD is a demo token; the router whitelist is a placeholder address.
- ❌ Not audited. Do not use with real funds.

## Documentation

- [docs/DEPLOYMENT.md](docs/DEPLOYMENT.md) — live deployment runbook and ops
- [docs/lorentz_bridge_derivation.md](docs/lorentz_bridge_derivation.md) — the math, Lean → Rust bridge
- `sim/Clearinghouse_Verification_Report.txt` — the last full e2e run
- `deploy/records/` — deployment records with tx hashes

---

## Live Deployment & End-to-End Proof — QDay Aevum Testnet (`Chain ID 44005`)

* **Network:** QDay Aevum Testnet (`Chain ID 44005`)
* **RPC URL:** `https://rpc-test.qday.info`
* **Block Explorer:** `https://explorer-test.qday.info`
* **PQ Mode:** `HYBRID_WOTS_PLUS` (XMSS-Lite WOTS+, `w=16, h=10`)
* **Committed PQ Root:** `0xcb5119735a0b7addee156deb00afc36f90b7dceebd393ed727f916e17d73146d`
* **Machine-Readable Proof Artifacts:**
  * [`deploy/records/aevum_44005_latest.json`](deploy/records/aevum_44005_latest.json)
  * [`deploy/records/aevum_e2e_proof.json`](deploy/records/aevum_e2e_proof.json)

### Deployed Contracts (`Chain ID 44005`)

| Contract | Address | Explorer |
|---|---|---|
| **UnderwriterKeyManager** | `0x4c9594224845BA068Cd23C45B880951D93b529c0` | https://explorer-test.qday.info/address/0x4c9594224845BA068Cd23C45B880951D93b529c0 |
| **PrimeCreditVault** | `0x69596519264e16AA27d388641073c6f419a72Dd7` | https://explorer-test.qday.info/address/0x69596519264e16AA27d388641073c6f419a72Dd7 |
| **ParametricGuard** | `0xA242404Cf54fEdd9D3C1E479BC4Fe9761D398D2E` | https://explorer-test.qday.info/address/0xA242404Cf54fEdd9D3C1E479BC4Fe9761D398D2E |
| **AgentCDSMarket** | `0x5EEfb2b180162AB75191dE3fAfafc6a2c8Dc0Fd6` | https://explorer-test.qday.info/address/0x5EEfb2b180162AB75191dE3fAfafc6a2c8Dc0Fd6 |
| **GeometricSeal** | `0xF355b915A90234450fb760dE48f40fea7F53Ba1a` | https://explorer-test.qday.info/address/0xF355b915A90234450fb760dE48f40fea7F53Ba1a |
| **PQHashVerifier** | `0x3931a27111a6d1955A3432bF50020EBf19119d45` | https://explorer-test.qday.info/address/0x3931a27111a6d1955A3432bF50020EBf19119d45 |
| **tUSD8 (Official)** | `0x456569838f1d43009A91ebA4263147Afd7233483` | https://explorer-test.qday.info/address/0x456569838f1d43009A91ebA4263147Afd7233483 |
| **LEG2 (Second Settlement Leg)** | `0xfdB0274C7B54D8a3FbDb683a1E5841F1cA843398` | https://explorer-test.qday.info/address/0xfdB0274C7B54D8a3FbDb683a1E5841F1cA843398 |

### Live E2E Settlement & Seal Transactions (`48/48 Checks Passed`)

| Stage | Transaction Hash | Explorer Link |
|---|---|---|
| **LEG2 Deployment** | `0x995a6173ac999da7967c54ed4befcbaaafb429f493c616a11bb82d9711095247` | https://explorer-test.qday.info/tx/0x995a6173ac999da7967c54ed4befcbaaafb429f493c616a11bb82d9711095247 |
| **Act 1 — Round 1 Netted Batch (`WOTS+ Leaf 0`)** | `0x622dd9a40cb22deadcf792d41dac8b5efa5b5986b3b1aaf5c4bd05814970a176` | https://explorer-test.qday.info/tx/0x622dd9a40cb22deadcf792d41dac8b5efa5b5986b3b1aaf5c4bd05814970a176 |
| **Act 1 — Round 2 Netted Batch (`WOTS+ Leaf 1`)** | `0xfb60e0a9d6d992a53e2a5726a245ae20bc0a19fc6da923cc425d4a24ef03edfc` | https://explorer-test.qday.info/tx/0xfb60e0a9d6d992a53e2a5726a245ae20bc0a19fc6da923cc425d4a24ef03edfc |
| **Act 2 — Anti-Downgrade Trajectory + Topological Royalty (`WOTS+ Leaf 2`)** | `0x47dfbfe8731fdd53816c4bfbf7f0c764a5306472996d890beb2c9a7c87e97c7f` | https://explorer-test.qday.info/tx/0x47dfbfe8731fdd53816c4bfbf7f0c764a5306472996d890beb2c9a7c87e97c7f |
| **Act 3 — Atomic Epoch Seal (`anchorWithPQProof`, `WOTS+ Leaf 3`)** | `0x34d647fa6909b52faec5f7fb2103e8d33731c28f6828286d34f9c965e30eff3d` | https://explorer-test.qday.info/tx/0x34d647fa6909b52faec5f7fb2103e8d33731c28f6828286d34f9c965e30eff3d |
