# VERIGROUND DeFi v0.2 — Audited Base + the Aevum Post-Quantum Execution & Geodesic Clearing Layer

Formally grounded, self-serve **Automated Mathematical Underwriter, Prime
Broker, A2A Netting Engine, and Risk Clearinghouse** for autonomous on-chain
AI trading agents. One Lean 4 → Rust mathematical engine (`LorentzSieve` +
`slackBps` + `agentStateRoot`) powering four institutional DeFi primitives.

**v0.2 on QDay Aevum Testnet (chain 44005): the post-quantum execution &
economics layer for agentic `tUSD8` payments** — a pure-keccak256
**XMSS-Lite (WOTS+, w=16, h=10) verifier** (`PQHashVerifier.sol`, zero
precompiles) behind a pluggable `IPQVerifier` interface, so AI-agent
`tUSD8` batches settle and `GeometricSeal` epochs anchor with genuine
hash-based PQ proofs **today**, ready to swap to QDay's native ML-DSA-65
precompile later via the 2-day governance timelock. Stratified
verification (S1 batch sealing / S2 spot audits), the exact-integer
`sa_{π/12}` trajectory geometry with **Collapse Failure anti-downgrade
lock** (stripping the Hybrid PQ Attestor breaks the settlement geometry),
a self-funding **Topological Royalty** carved from the existing 12 bps
netting spread, the cocircular committee bound, and Workspace-Diameter
Θ(φ) detour telemetry.

**Security baseline (zero regressions):** the audited v0.2/v0.3-audited
repository — 79/79 Foundry (57 originals + 13 PoC regressions AUD-01..13
+ 9 cross-layer locks), 44/44 Cargo, 45/45 E2E — every audit remediation
intact (EIP-712 v0.2 certificates, ReentrancyGuard, accounting TVL,
pull-based CDS, 2-step guardian transfer, monotone epochs, 2-day
governance timelock, O(n) `GeometricSeal._sealDigest`, fee-inclusive
crossing, 0600 key custody, fail-closed persistence). The Aevum layer
adds **13 more Foundry tests + 18 more Cargo tests + the 47-check
`live_e2e_aevum.py` 3-act demo** — all green.

## Repository

```
lean/            Layer 1 — pure OrdField algebra (zero Mathlib, zero sorry)
  SelfApproaching.lean      provided base file (unchanged, checksummed)
  LorentzSieve.lean         provided base file (unchanged, checksummed)
  LorentzUnderwriter.lean   NEW: online underwriting trajectory soundness
  lakefile.lean, lean-toolchain (v4.36.0)
docs/
  lorentz_bridge_derivation.md   QL_Qsl → multi-step cone → i128 → curves
Cargo.toml        Rust workspace (edition 2021, resolver 2)
crates/vg-core/   the kernel: policy, lorentz (i128), attestation, kernel,
                  signer, seal (the Geometric Seal primitive)
                  + Criterion bench (verify_tx p99 < 10 µs target)
crates/vg-proxy/  JSON-RPC airlock (/rpc, /refusals, /compliance/epoch-proof,
                  vg_epochSeal) + A2A dark-pool netting (netting.rs, 12 bps
                  spread); bearer-auth fail-closed + persistent state
                  (VG_AUTH_TOKEN / VG_STATE_FILE)
contracts/        Foundry: UnderwriterKeyManager, ParametricGuard,
                  PrimeCreditVault, AgentCDSMarket, GeometricSeal (the
                  on-chain seal verifier), shared EIP-712 types, deploy
                  scripts (Deploy + DeploySeal), 8 test suites
deploy/           live-deployment kit: deploy_base_sepolia.sh (one-command
                  deploy + on-chain readback + record), post_deploy_check.sh
                  (read-only monitoring probe), proxy.env.example, records/
sim/              e2e demo against local Anvil → Clearinghouse
                  Verification Report (+ the saved report of the last run);
                  live_e2e.py — the same flow on public Base Sepolia
                  (settlement + one-shot replay + live Geometric Seal
                  anchor + persistence check), writes deploy/records/
docs/             lorentz_bridge_derivation.md, DEPLOYMENT.md (live runbook),
                  landing/index.html (zero-cost static landing page)
scripts (repo-external: /home/z/my-project/scripts/veriground/)
                  trajectory search tools + the EIP-712 cross-layer probe
```

## The Aevum 44005 post-quantum layer (v0.2)

### Architecture

```
AI agents ──tUSD8 micro-intents──▶ vg-proxy (Rust airlock)
                                    │  kernel certification (ECDSA, EIP-712 v0.2)
                                    │  geodesic engine: sa_{π/12} verify, Collapse
                                    │  Failure (anti-downgrade), Drift Liability,
                                    │  Θ/Ψ detour telemetry — exact integers only
                                    ▼
                              A2A netting (12 bps, fee-inclusive crossing)
                                    │  ONE WOTS+ (XMSS-Lite) signature per batch
                                    │  crash-safe one-time leaf cursor
                                    ▼
             ParametricGuard.settleNettedBatchPQ ──▶ PQHashVerifier (pure keccak256)
                    │  fee split: Treasury/LP + Topological Royalty (carved OUT
                    │  of the 12 bps, never on top → user spread unchanged)
                    └─▶ GeometricSeal.anchorWithPQProof (bit-exact digest + PQ seal)
```

Roadmap: `ECDSA_ONLY` (default, the audited behavior) → `HYBRID_WOTS_PLUS`
(Aevum today) → `NATIVE_ML_DSA_65` (QDay precompile, swapped through the
2-day governance timelock — the Collapse-Failure economics make the PQ
attestor non-bypassable, so the upgrade is forced, not optional).

### Verified QDay Aevum Testnet parameters

| Item | Value |
| --- | --- |
| Network / chain id | QDay Aevum Testnet / **44005** |
| RPC | `https://rpc-test.qday.info` |
| Explorer | `https://explorer-test.qday.info` |
| Settlement token | official `tUSD8` `0x456569838f1d43009A91ebA4263147Afd7233483` (8 decimals; the deploy asserts `decimals() == 8`) |
| AA bundler (ref) | `https://bundler.qday.info` (EntryPoint v0.7) |

### PQ benchmarks (measured, Anvil)

| Operation | Gas |
| --- | --- |
| `PQHashVerifier.verifyAndConsume` (via `keys.verifyPQAndConsume`, real Rust fixture) | **348,484** — constant (the WOTS+ checksum pins the chain-step count at 45 per message) |
| `settleNettedBatchPQ` full settlement (0.05 tUSD8 batch incl. transfers + events) | ~622,535 |
| `GeometricSeal.anchorWithPQProof` (6-leaf epoch, PQ consume + anchor) | ~566,338 |
| `GeometricSeal` 64-direction anchoring | unchanged ≤ 17.62M (O(n) `_sealDigest` preserved, AUD-23) |

### One command — deploy + run Act 1–3 live (Aevum 44005)

```bash
# 0) boot the vg-proxy with a 0600 PQ master seed (see deploy/proxy.env.example)
#    GET /health → pqRoot + pqRootSeed (the deployment registration inputs)
# 1) deploy the full audited suite + PQ layer:
DEPLOYER_KEY=0x… DEPLOY_SIGNER_ADDRESS=0x… DEPLOY_GUARDIAN=0x… DEPLOY_PQ_ROOT=0x… DEPLOY_PQ_ROOT_SEED=0x… bash deploy/deploy_aevum.sh          # chain 44005, tUSD8, fail-closed guards
# 2) the 3-act PQ demo (Act 1 netted PQ batches · Act 2 anti-downgrade +
#    Topological Royalty · Act 3 replay rejection + PQ seal anchor):
python3 sim/live_e2e_aevum.py --live
```

Local rehearsal with zero Aevum wallet (forks the real 44005 chain):
`python3 sim/live_e2e_aevum.py --local-fork` — 47/47 checks (fork of
`rpc-test.qday.info`; plain-Anvil fallback if the RPC is offline).

## Status (exact — all gates pass)

| Item | Status |
| --- | --- |
| `lake build` (0 errors / 0 warnings / 0 sorries) | ✅ re-verified from a fresh elan + Lean 4.36.0 install — `lorentz_underwriter_invariant` (operational), `…_invariant_strong`, `lorentz_underwriter_run`, ε-bridge `QL_Qsl_sq`, telescoping budget `bridgeDrift_telescope/budget`, tight constant `B₀ = ε·τ_H²`, risk bound `underwriter_risk_bound`; axioms: propext/Quot.sound/Classical.choice only |
| `docs/lorentz_bridge_derivation.md` | ✅ complete (P1–P4 → multi-step cone with δ_k → i128 scale S=10^9, overflow table, rounding-toward-refusal, `rust_accept ⇒ lean invariant` → fee/leverage curves) |
| `cargo test --workspace` | ✅ 62/62 (vg-core 45: the 32 audited + **pq_wots 8 (roundtrip, tamper, replay-cross, checksum, canonical messages, ABI, fixture) + geodesic 6 (sa_pi_12 cone, U256 exactness, attestor necessity/collapse, drift, committee bound, detours)**; vg-proxy 17: the 12 audited + **PQ batch proof + crash-safe cursor, 0600 seed custody, DowngradeCollapseViolation RPC, 8-decimal tUSD8 fee-inclusive crossing ×(0.05–1.00), royalty carve-out exactness**) (vg-core 32: EIP-712 sign/recover, cone/refusal paths, certified 16-state deep window, curves, Merkle, domain-vs-reference, **Geometric Seal (7: determinism, separation, tamper detection, centroid binding, cap bound, fixture freeze, n=32/64 greedy sealing)**; vg-proxy 7: netting spread, non-crossing isolation, fail-closed buffer, RPC router, **bearer auth fail-closed, epoch seal cross-verification, state persistence round-trip**) |
| `cargo bench -p vg-core` | ✅ assertion passes — deep-window accept p99 = 6.2–8.0 µs across runs (< 10 µs; latest re-run p99 = 7.97 µs, p50 = 4.16 µs; Criterion mean 4.2 µs accept / 1.5 µs refuse) |
| Foundry `forge test -vvv` | ✅ 11 suites, 92/92 (the 79 audited: 57 originals + 13 PoC regressions AUD-01..13 + 9 cross-layer locks; **+ 13 `AevumPQTUSD8`: Rust fixture parity byte-for-byte, replay/grief/bit-flip negatives, `PQProofRequired` anti-downgrade gate, PQ-root rotation kills old roots (AUD-08 parity), 0.05/0.10/0.25 tUSD8 PQ settlements with exact 12 bps + non-zero royalty, ≥1-raw-unit rounding guard, timelocked+ capped royalty share, PQ seal anchor + replay, gas bound)** — UnderwriterKeyManager (RBAC, rotation, SETTLEMENT_ROLE self-freeze), ParametricGuard (EIP-712 oracle, chain continuity, fee curve, caps, pause), NettingBatch (atomic settlement, 12 bps, tamper paths, replay), PrimeCreditVault (tranches, 5x bound, 1%/5% TVL caps, fee-first repayment, first-loss waterfall + self-freeze), AgentCDSMarket (full collateral, slack strikes, monotone breach feeds, expiry), Clearinghouse (cross-primitive integration), **GeometricSeal (5: separation, rigidity/tamper, cap bound, determinism, role-gated anchoring) + the Rust-fixture cross-layer lock (bit-exact on-chain recomputation)** |
| `sim/e2e_clearinghouse_demo.py` | ✅ clean run — **45/45 checks** (the original baseline, untouched and still green) | 
| `sim/live_e2e_aevum.py --local-fork` | ✅ **47/47 checks** — fork of the real Aevum 44005 chain: Act 1 PQ-sealed tUSD8 netted batches (real WOTS+ proofs, exact 12 bps, non-zero Topological Royalty), Act 2 `DowngradeCollapseViolation` + honest settlement + `TopologicalRoyaltyPaid`, Act 3 one-shot replay + `PQLeafAlreadyUsed` + `anchorWithPQProof` + the proof record at `deploy/records/aevum_e2e_proof.json` |, report at `sim/Clearinghouse_Verification_Report.txt` |
| **Live deployment** | ✅ **LIVE on public Base Sepolia** — `deploy/records/deploy-20261130T132758Z.md` (rpc `https://sepolia.base.org`, 8/8 on-chain readback, all tx hashes); the GeometricSeal verifier + second netting leg are deployed by `sim/live_e2e.py`, which also settles a netted batch on-chain, refuses the replay, anchors a live epoch seal and proves proxy-state persistence; full runbook: `docs/DEPLOYMENT.md` |

## Key results

- **Layer 1** (`lean/`): the online append certification `StepCertified`
  (τ-window, τ-monotone domination, the Lorentz halfspace append condition
  from `lorentz_append_rule`, genesis cone entry) preserves `Underwritten`;
  the strong variant adds the strict per-step `ReducesL` chain. The ε-bridge
  `QL_Qsl_sq` rewrites the `QL_Qsl` correction as a telescoping square
  difference; summed over the trajectory it telescopes exactly to
  `ε·((τ_x−τ_0)² − (τ_x−τ_N)²) ≤ ε·τ_H²` — the **tight** regression budget
  (constant 1, attained by `bridgeDrift_tight`), improving the general
  `2ετ_H²` of `lorentz_soundness`.
- **Layer 2** (`crates/`): the kernel implements checks (C1)–(C3), (C5)
  — the operational Layer-1 `StepCertified`; the strong per-epoch C4 is
  proven in Lean but deliberately not in the operational hot path (the
  machine search found 3+-state strong-reduction trajectories borderline
  infeasible) — plus policy gates in checked i128 fixed point (scale
  10^9), conservative rounding toward refusal; the deep window is filled
  by a *machine-found certified 16-state trajectory* (beam search over
  the exact fixed-point semantics — `scripts/veriground/trajectory_beam2.py`).
- **EIP-712 cross-layer consistency (hardened this iteration)**: the e2e
  demo asserts the off-chain digest equals the on-chain
  `ParametricGuard.certDigest` byte-for-byte. That check caught a real
  bug — the Rust `domain_separator` hashed a 288-byte buffer (160 bytes
  of domain + 128 trailing zero bytes) — fixed to the exact 160-byte
  preimage; the hot path now also uses `Policy`-cached domain/type hashes
  (identical digests, ~40% faster `verify_tx`: p50 6.9 → 4.2 µs).
- **The on-chain machine**: `ParametricGuard` (the EIP-712
  `verifyingContract`) settles `ActionCertificate`s and A2A
  `NettedBatchCertificate`s with full `ECDSA.recover` + signer-epoch +
  `agentStateRoot`/nonce chain checks, one-shot batch digests, the 12 bps
  netting spread, per-tx (1% TVL) and rolling (5% TVL) payout caps;
  `PrimeCreditVault` runs the two-tier first-loss waterfall (junior
  absorbs first, underwriting fees accrue to juniors, defaults attributed
  to the drawing signer for the KeyManager's autonomous self-freeze);
  `AgentCDSMarket` holds fully collateralized protection with parametric
  `slackBps < strikeBps` breach triggers and monotone breach feeds; the
  Category 3 compliance Merkle roots anchor on-chain and verify with the
  exact `MerkleProof` walk of the off-chain ledger.

## Live deployment (Base Sepolia)

One command (the script applies the toolchain env prefixes itself, runs
the pre-flight build+tests, broadcasts with `--slow`, verifies the wiring
on-chain, and writes a deployment record):

```bash
DEPLOYER_KEY=0x… \
DEPLOY_SIGNER_ADDRESS=0x… \        # vg-proxy underwriter signer (cast wallet new)
bash deploy/deploy_base_sepolia.sh   # RPC_URL defaults to https://sepolia.base.org
```

All parameters are env-driven with demo defaults (token address, guardian,
signer epoch, caps, self-freeze threshold — see the runbook). Monitoring:
`deploy/post_deploy_check.sh` re-verifies the wiring read-only. Full
procedure — prerequisites, key separation, tranche funding, production
proxy env, live smoke flow, governance/ops (pause, caps, rotation,
self-freeze), and incident notes: **[docs/DEPLOYMENT.md](docs/DEPLOYMENT.md)**.

## Run

```bash
# Toolchain env prefixes (all project-local, no system installs):
#   Lean 4.36.0 (elan):   ELAN_HOME=/home/z/my-project/.elan PATH=/home/z/my-project/.elan/bin:$PATH
#   Rust 1.100.1:         RUSTUP_HOME=/home/z/my-project/.rustup CARGO_HOME=/home/z/my-project/.cargo
#                         PATH=/home/z/my-project/.cargo/bin:$PATH
#   Foundry 1.10.1:       PATH=/home/z/my-project/.foundry:$PATH
#                          (HOME=…/sim/.demo-home keeps forge/cast caches in-repo)

# Layer 1 (zero-Mathlib Lean 4.36)
cd lean && lake build
# Layer 2 (Rust)
cargo test -p vg-core && cargo bench -p vg-core
# Proxy (JSON-RPC airlock + A2A netting)
cargo run -p vg-proxy
# Contracts (Foundry; solc 0.8.24, via_ir for the 14-field batch struct)
cd contracts && forge build && forge test -vvv
# E2E demo (starts its own Anvil on :8545 and the proxy on :8547, deploys
# everything, runs all four primitives, writes the verification report)
python sim/e2e_clearinghouse_demo.py
```
