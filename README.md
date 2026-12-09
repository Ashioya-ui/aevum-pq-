# VERIGROUND v0.2 — Post-Quantum Clearinghouse for On-Chain Agents

A clearinghouse for autonomous on-chain agents, live on **QDay Aevum Testnet (`Chain ID 44005`)**.

One pipeline — **Lean 4 proofs → checked `i128` Rust proxy (`vg-proxy`) → pure-Keccak WOTS+ Solidity contracts** — checks agent trade trajectories, nets bilateral `tUSD8` flows, and settles batches on-chain under post-quantum signatures (`HYBRID_WOTS_PLUS`).

> **Status: Live on QDay Aevum Testnet (`Chain ID 44005`).** All 6 contracts are deployed, `HYBRID_WOTS_PLUS` is active on-chain, and the 3-act end-to-end suite passes **48/48 checks** with live explorer transactions below. *(Unaudited testnet release — do not use with real funds.)*

---

## Live Deployment & Proof — QDay Aevum Testnet (`Chain ID 44005`)

* **Network:** QDay Aevum Testnet (`Chain ID 44005`)
* **RPC URL:** `https://rpc-test.qday.info`
* **Block Explorer:** `https://explorer-test.qday.info`
* **Signature Scheme:** `HYBRID_WOTS_PLUS` (XMSS-Lite WOTS+, `w=16, h=10`, 1,024 one-time leaves)
* **Committed PQ Merkle Root:** `0xcb5119735a0b7addee156deb00afc36f90b7dceebd393ed727f916e17d73146d`
* **Proof Artifacts:**
  * [`deploy/records/aevum_44005_latest.json`](deploy/records/aevum_44005_latest.json) — deployed contract addresses and wiring
  * [`deploy/records/aevum_e2e_proof.json`](deploy/records/aevum_e2e_proof.json) — 48/48 E2E proof output and transaction hashes

### Deployed Contracts (`Chain ID 44005`)

| Contract | Role | Address | Block Explorer |
| --- | --- | --- | --- |
| **`PQHashVerifier`** | Pure-Keccak256 XMSS-Lite WOTS+ (`w=16, h=10`) leaf & Merkle proof verifier | `0x3931a27111a6d1955A3432bF50020EBf19119d45` | [View Contract](https://explorer-test.qday.info/address/0x3931a27111a6d1955A3432bF50020EBf19119d45) |
| **`UnderwriterKeyManager`** | Signer epochs, PQ root rotation, single-consumer leaf lock, self-freeze | `0x4c9594224845BA068Cd23C45B880951D93b529c0` | [View Contract](https://explorer-test.qday.info/address/0x4c9594224845BA068Cd23C45B880951D93b529c0) |
| **`ParametricGuard`** | Atomic netted-batch settlement (`settleNettedBatchPQ`), 12 bps fee & attestor royalty split | `0xA242404Cf54fEdd9D3C1E479BC4Fe9761D398D2E` | [View Contract](https://explorer-test.qday.info/address/0xA242404Cf54fEdd9D3C1E479BC4Fe9761D398D2E) |
| **`GeometricSeal`** | Atomic post-quantum epoch digest anchoring (`anchorWithPQProof`) | `0xF355b915A90234450fb760dE48f40fea7F53Ba1a` | [View Contract](https://explorer-test.qday.info/address/0xF355b915A90234450fb760dE48f40fea7F53Ba1a) |
| **`PrimeCreditVault`** | Two-tier first-loss credit waterfall, 5x leverage bound, 1%/5% TVL caps | `0x69596519264e16AA27d388641073c6f419a72Dd7` | [View Contract](https://explorer-test.qday.info/address/0x69596519264e16AA27d388641073c6f419a72Dd7) |
| **`AgentCDSMarket`** | Fully collateralized protection with parametric breach triggers | `0x5EEfb2b180162AB75191dE3fAfafc6a2c8Dc0Fd6` | [View Contract](https://explorer-test.qday.info/address/0x5EEfb2b180162AB75191dE3fAfafc6a2c8Dc0Fd6) |
| **`tUSD8` (Official)** | Primary Aevum stablecoin settlement token | `0x456569838f1d43009A91ebA4263147Afd7233483` | [View Token](https://explorer-test.qday.info/address/0x456569838f1d43009A91ebA4263147Afd7233483) |
| **`LEG2`** | Counter-asset settlement token for bilateral netting | `0xfdB0274C7B54D8a3FbDb683a1E5841F1cA843398` | [View Token](https://explorer-test.qday.info/address/0xfdB0274C7B54D8a3FbDb683a1E5841F1cA843398) |

### Verified Live Transactions (`48/48 Checks Passed`)

| Stage | What Happened On-Chain | Transaction Hash |
| --- | --- | --- |
| **Act 1 — Round 1 Batch (`WOTS+ Leaf 0`)** | 4-agent `tUSD8 ↔ LEG2` netted batch settled via `settleNettedBatchPQ` (2,527 bytes PQ calldata, 12 bps spread + attestor royalty) | [`0x622dd9a4...a176`](https://explorer-test.qday.info/tx/0x622dd9a40cb22deadcf792d41dac8b5efa5b5986b3b1aaf5c4bd05814970a176) |
| **Act 1 — Round 2 Batch (`WOTS+ Leaf 1`)** | Second netted batch settled with strictly monotone crash-safe PQ leaf cursor (`leaf=1 → 2`) | [`0xfb60e0a9...edfc`](https://explorer-test.qday.info/tx/0xfb60e0a9d6d992a53e2a5726a245ae20bc0a19fc6da923cc425d4a24ef03edfc) |
| **Act 2 — Trajectory Check (`WOTS+ Leaf 2`)** | Omitted attestor rejected (`DowngradeCollapseViolation`); compliant `sa_pi_12` trajectory settled & emitted `TopologicalRoyaltyPaid` | [`0x47dfbfe8...c7f`](https://explorer-test.qday.info/tx/0x47dfbfe8731fdd53816c4bfbf7f0c764a5306472996d890beb2c9a7c87e97c7f) |
| **Act 3 — Epoch Seal (`WOTS+ Leaf 3`)** | Bit-exact Rust/Solidity epoch digest committed via `anchorWithPQProof`; replay reverted with `BatchAlreadySettled` & `PQLeafAlreadyUsed` | [`0x34d647fa...ff3d`](https://explorer-test.qday.info/tx/0x34d647fa6909b52faec5f7fb2103e8d33731c28f6828286d34f9c965e30eff3d) |

---

## Problem & How It Works

On-chain trading agents execute at machine speed, but standard contracts only check token balances and ECDSA signatures:
1. **No trajectory risk check:** Nothing on-chain stops an agent whose multi-step trading trajectory violates drift bounds.
2. **ECDSA quantum risk:** Relying solely on ECDSA leaves settlement keys vulnerable to quantum key recovery.
3. **Attestor stripping / leaf griefing:** Without strict coupling, a batcher could drop the PQ attestor or burn one-time hash leaves externally.

### Three-Layer System

```
Lean 4 Proofs ──> Checked i128 Rust Proxy (vg-proxy) ──> Pure-Keccak WOTS+ & Guard (Chain 44005)
 (soundness)       (trajectory filter + netting)          (HYBRID_WOTS_PLUS + GeometricSeal)
```

1. **Layer 1 — `lean/` (Proofs):** Lean 4.36 (zero Mathlib, zero `sorry`). Proves that `StepCertified` preserves `Underwritten` and establishes the regression bound $B_0 = \varepsilon \cdot \tau_H^2$. See [docs/lorentz_bridge_derivation.md](docs/lorentz_bridge_derivation.md).
2. **Layer 2 — `crates/` (`vg-core` + `vg-proxy`):** Checked `i128` fixed-point kernel (scale $10^9$, rounding toward refusal) behind a JSON-RPC server (`/rpc`, `/refusals`, `/compliance/epoch-proof`). Rejects trajectories that omit the attestor (`DowngradeCollapseViolation`), nets offsetting agent orders at a 12 bps spread, and signs batches using a crash-safe XMSS-Lite WOTS+ tree.
3. **Layer 3 — `contracts/` (Solidity 0.8.24 on QDay Aevum):**
   * `PQHashVerifier` checks 2,527-byte WOTS+ signatures (`w=16, h=10`) in pure Keccak256 with no precompiles required.
   * `UnderwriterKeyManager` restricts WOTS+ leaf consumption exclusively to authorized internal settlement and seal calls so external callers cannot burn leaves.
   * `ParametricGuard` settles netted batches atomically, enforces `agentStateRoot` continuity and 1%/5% TVL payout caps, and pays `TopologicalRoyaltyPaid` out of the 12 bps fee.
   * `GeometricSeal` anchors epoch digests on-chain via `anchorWithPQProof`.

---

## Three-Act End-to-End Run (`sim/live_e2e_aevum.py`)

* **Act 1 — PQ-Sealed Netted Batching:** Four agents (`A`, `B`, `C`, `D`) submit bilateral `tUSD8 ↔ LEG2` intents. `vg-proxy` nets offsetting volume and settles each batch on-chain with **one** WOTS+ proof (`Leaf 0` and `Leaf 1`), advancing the crash-safe leaf cursor.
* **Act 2 — Anti-Downgrade & Royalty Split:** A tampered 3-step `sa_pi_12` trajectory missing the PQ attestor is refused (`DowngradeCollapseViolation`). The valid trajectory settles on-chain (`Leaf 2`) and pays the attestor royalty out of the spread.
* **Act 3 — Replay Rejection & Epoch Seal:** Re-submitting a settled batch reverts (`BatchAlreadySettled`). `vg-proxy` computes the epoch digest (`0xfed3a5d0...077e`), `GeometricSeal` commits it atomically (`Leaf 3`), and attempting to reuse `Leaf 3` reverts with `PQLeafAlreadyUsed`.

---

## Verification Matrix

| Layer | Command | Result |
| --- | --- | --- |
| **Lean 4.36 Proofs** | `cd lean && lake build` | 0 errors / 0 warnings / 0 `sorry` |
| **Rust Kernel & Proxy** | `cargo test --workspace` | 29/29 passed (`vg-core` 25/25, `vg-proxy` 4/4) |
| **Kernel Latency Bench** | `cargo bench -p vg-core` | Accept p99 6.2–8.0 µs (target < 10 µs) |
| **Foundry Contracts** | `cd contracts && forge test` | 92/92 passed across 11 suites |
| **Local Fork Rehearsal** | `python3 sim/live_e2e_aevum.py --local-fork` | 47/47 passed |
| **QDay Aevum Live (`44005`)** | `python3 sim/live_e2e_aevum.py --live` | **48/48 passed** ([`aevum_e2e_proof.json`](deploy/records/aevum_e2e_proof.json)) |

---

## Quickstart & Reproducibility

### Prerequisites
* [Lean 4 via elan](https://github.com/leanprover/elan) (`4.36`), Rust (`1.100+`), Foundry (`1.10+`), Python (`3.10+`).

### 1. Build & Run Local Suites
```bash
# Layer 1 — Lean 4 proofs
cd lean && lake build && cd ..

# Layer 2 — Rust kernel & proxy
cargo test --workspace && cargo build --release -p vg-proxy

# Layer 3 — Foundry contracts (92 tests)
cd contracts && forge build && forge test && cd ..

# Full 3-Act local fork rehearsal (no testnet tokens required)
python3 sim/live_e2e_aevum.py --local-fork
```

### 2. Deploy & Run Live on QDay Aevum Testnet (`Chain ID 44005`)
```bash
# Deploy contracts + activate HYBRID_WOTS_PLUS
DEPLOYER_KEY=0x... \
DEPLOY_SIGNER_ADDRESS=0x... \
DEPLOY_GUARDIAN=0x... \
DEPLOY_PQ_ROOT=0x... \
DEPLOY_PQ_ROOT_SEED=0x... \
bash deploy/deploy_aevum.sh

# Run live 3-act E2E settlement & epoch sealing
VG_PQ_SEED_FILE=~/pq.seed \
AEVUM_LEG2=0xfdB0274C7B54D8a3FbDb683a1E5841F1cA843398 \
python3 sim/live_e2e_aevum.py --live
```

---

## Repository Layout

```text
lean/       Layer 1 — Lean 4 proofs (SelfApproaching, LorentzSieve, LorentzUnderwriter)
crates/     Layer 2 — vg-core checked i128 kernel + vg-proxy JSON-RPC server & WOTS+ signer
contracts/  Layer 3 — Foundry/Solidity 0.8.24 contracts (PQHashVerifier, ParametricGuard, GeometricSeal, Vault, CDS)
deploy/     Deployment scripts, readback checks, and live records (deploy/records/)
sim/        3-act E2E runner (sim/live_e2e_aevum.py) and verification reports
docs/       Deployment runbook (DEPLOYMENT.md) and math derivation (lorentz_bridge_derivation.md)
```

## Live deployment note (Aevum 44005)

The official tUSD8 on Aevum (`0x456569838f1d43009A91ebA4263147Afd7233483`) reports `decimals() == 6`. The local test suite runs against an 8-decimal mock; the live run on 44005 uses the official 6-decimal token, and the deploy-time check accepts 6 or 8. The contracts do not hardcode decimals. Amounts in `deploy/records/aevum_e2e_proof.json` are raw token units.
