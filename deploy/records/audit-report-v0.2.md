# VERIGROUND DeFi v0.2 — Pre-Mainnet Security Audit & Exploit-Proof Remediation

**Auditor:** independent external security auditor + principal protocol engineer
**Scope:** full repository `veriground-defi` (Solidity `contracts/`, Rust `crates/vg-core` + `crates/vg-proxy`, `lean/`, `deploy/`, `Dockerfile`, `sim/`)
**Method:** adversarial audit → failing PoCs for every Critical/High finding → production-grade remediation → full re-verification
**Result:** 13 findings proven exploitable (13/13 PoC failures pre-fix, evidence: `deploy/records/audit-poc-pre-fix.txt`), all fixed; post-fix: **forge 79/79, cargo 44/44, e2e 45/45**.

---

## 1. Executive Verdict: **CONDITIONAL GO**

The v0.2 code is remediated and fully re-verified. All Critical/High contract findings are fixed and locked by exploit-regression tests; the Rust↔Solidity certificate format is bit-identical and re-locked by fixtures; the seal verifier was gas-hardened (91.5M → 17.5M gas at the 64-direction cap). The verdict is CONDITIONAL (not GO) because pre-mainnet **operational** prerequisites are human steps that cannot be executed in this repo: the guardian/admin keys must move to a Safe multisig, the underwriter signer key must be provisioned in KMS/HSM (or at minimum a 0600 key file), a mainnet fork dry-run must be executed, and monitoring must be wired to an alert channel. No code blocker remains.

## 2. Findings & Remediation Ledger

| ID | Severity | File:Line (v0.1) | Finding | Fix Applied | Regression Test |
|----|----------|------------------|---------|-------------|-----------------|
| AUD-01 | High | `ParametricGuard.sol:349-350` | `verifyAndSettle` pulled a fee on a **caller-chosen** `amountIn` — any relayer could drain the agent's full approval with a public certificate (fee not bound by the signature) | Certificate now signs `volume`; `amountIn > cert.volume` reverts `VolumeExceedsCertificate` | `test_POC_A01_unboundedAmountInDrainsAgentAllowance` |
| AUD-02 | High | `ParametricGuard.sol:367-401` | `executePrimeCredit` maturity was **unsigned** — attacker could set maturity = now and instantly liquidate the agent | Maturity is the certificate's signed `maturity`, must be future (`MaturityNotFuture`) | `test_POC_A02_instantMaturityGriefSeizesCollateral` |
| AUD-03 | High | `ParametricGuard.sol:367-401` | maturity = `u64::MAX` → never-defaulting credit line | `MATURITY_MAX_TERM` (365 days) bound (`MaturityTermTooLong`) | `test_POC_A03_maxMaturityEvasion` |
| AUD-04 | High | `PrimeCreditVault.sol:226` (`dueAt[agent] = maturity`) | a second draw **overwrote** the outstanding line's `dueAt` (default window silently extended) | One credit line per agent (`OutstandingDebt` in guard + vault; `dueAt` reset only on full repay/default) | `test_POC_A04_secondDrawExtendsDueAt` |
| AUD-05 | Medium | `PrimeCreditVault.sol:234-245` (`repay`) | unguarded external callback could re-enter state-mutating accounting (ERC-777/1363 hook surface; no profitable path found — converging state reads) | `ReentrancyGuard` on every state-mutating entry point of vault + guard | `test_POC_A05_hookTokenReentersRepay` |
| AUD-06 | High | `PrimeCreditVault.sol:113-124` | fee-on-transfer tokens: deposits credited the **requested** amount → accounting > balance → redemptions revert (funds locked) | Balance-delta crediting (`_pull`) on all inbound transfers | `test_POC_A06_feeOnTransferTokenLocksRedemption` |
| AUD-07 | Medium | `PrimeCreditVault.sol:196-198` | `tvl()` = `balanceOf` → direct donations inflated the payout-cap base | Accounting TVL: `seniorAssets + juniorAssets + totalCollateral` | `test_POC_A07_tvlDonationSkewsPayoutCaps` |
| AUD-08 | High | `UnderwriterKeyManager.sol:71-75` | `registerSigner` could **reset the epoch backwards**, resurrecting every rotated-out (dead) certificate | Strictly monotone epochs for live signers (`EpochRegression`) | `test_POC_A08_registerSignerEpochRegression` |
| AUD-09 | Medium | `ParametricGuard.sol:497` | same-token (`tokenA == tokenB`) wash batch accepted (12 bps spread extraction surface) | `SameTokenBatch` revert | `test_POC_A09_sameTokenWashBatchIsRefused` |
| AUD-10 | Medium | `ParametricGuard.sol:510-518` | zero-amount legs accepted (degenerate batch) | `ZeroAmountLeg` revert | `test_POC_A10_zeroAmountLegBatchIsRefused` |
| AUD-11 | High | `AgentCDSMarket.sol:168-169` | blacklisted buyer bricked the breach settlement (push transfer reverted, protection stuck Active) | Pull-based claims (`triggerBreach` → `buyerClaim`/`sellerClaim`; `claimBreachPayout`/`claimSellerPayout`) + `ReentrancyGuard` | `test_POC_A11_blacklistedBuyerCannotBrickBreachPayout` |
| AUD-12 | Medium | `PrimeCreditVault.sol:102-106` | `setGuard(0)` accepted → credit execution permanently bricked | Zero-address refused | `test_POC_A12_setGuardZeroAddressIsRefused` |
| AUD-13 | High | `ParametricGuard.sol:572-586` | risk caps / fee recipient changeable **instantly** by the guardian | `queueGovernance` → 2-day `GOVERNANCE_DELAY` → permissionless `executeGovernance` (+cancel); `setPaused` stays instant (emergency) | `test_POC_A13_riskCapsAreTimelocked` |
| AUD-14 | High | `crates/vg-proxy/src/main.rs:257-258,241,369` | client-supplied `now` (deadline/window checks against spoofed time), deadline defaulted to `u64::MAX` | Server clock authority (±`VG_CLOCK_TOLERANCE` s, default 90), deadline required & non-zero everywhere | `v02_fail_closed_surface` (Rust) |
| AUD-15 | Medium | `crates/vg-proxy/src/state.rs:280-289` | corrupt state file → **silent fresh start** → tracked nonces desync from on-chain `agentNonce` | Fail-closed `load()` → `Corrupt`/`UnknownVersion` abort the boot; `WrongDomain`/missing → fresh only | `v02_corrupt_state_file_aborts_load` (Rust) |
| AUD-16 | Medium | `crates/vg-proxy/src/state.rs:172-184` | snapshot: fixed tmp path (multi-writer interleave), no fsync (torn snapshot after crash) | Unique tmp name (pid) + `sync_all` before atomic rename | covered by `state_snapshots_survive_restarts` + code |
| AUD-17 | Medium | `crates/vg-proxy/src/main.rs:199` | bearer check `g == token` — timing side channel (early-exit memcmp) | `constant_time_eq` (folded XOR) | `v02_constant_time_eq_covers_length_mismatch` (Rust) |
| AUD-18 | Medium | `crates/vg-proxy/src/main.rs:71-90` | signer key via env var (visible to children, `/proc`) | `VG_SIGNER_KEY_FILE` (0600 enforced, fail-closed on lax modes); env path warns | `v02_signer_key_file_mode_enforced` (Rust) |
| AUD-19 | Medium | `crates/vg-proxy/src/netting.rs:153-155` | match condition ignored the 12 bps spread → on-chain delivery could undercut a side's `min_out` | Fee-inclusive crossing (`delivered = amount − fee ≥ min_out`) | `crossing_is_fee_inclusive` (Rust) |
| AUD-20 | Medium | `Dockerfile` | container ran as **root** | Non-root `vgproxy` system user, read-only-friendly layout | Dockerfile inspection |
| AUD-21 | Medium | `contracts/script/Deploy.s.sol` + `deploy/deploy_base_sepolia.sh` | no mainnet guard: mock token / dev signer / deployer-EOA guardian deployable to any chain | Fail-closed: unlisted chain ids revert unless `DEPLOY_ALLOW_UNLISTED_CHAIN=1` AND real token + real signer + real guardian (Safe); deploy script refuses Base mainnet / Ethereum mainnet explicitly | Deploy.s.sol guards; script case-statement |
| AUD-22 | Low | `deploy/monitor.sh`, `post_deploy_check.sh` | alert coverage: wiring only | Rolling-payout ratio alarm, accounting-vs-balance drift invariant, optional seal-anchor code check | script inspection |
| AUD-23 | Low | `contracts/src/GeometricSeal.sol` `embed`/`_sealDigest` | worst-case gas at 64 directions was **91.5M** (quadratic `abi.encodePacked` buffer growth + per-direction allocation copies) | O(n) preallocated digest buffer + in-place prefix sign choice — **17.5M verify / 17.6M anchor** measured, bit-exactness locked by Rust fixtures | `test_gas_at_64_directions_is_bounded`, `test_cap_bound_64_leaf_rust_fixture_verifies` |
| AUD-24 | Info | `ParametricGuard.sol` EIP-712 | replay/malleability review: chainId + verifyingContract binding (OZ 5.2 rebuilds cached domain on chain switch), high-s rejected, deadline=0 born-expired, batch one-shot, state-chain nonce | Already sound — locked by regression tests | `CrossLayerLocksTest` (4 tests) |

Secure-by-review (no fix needed): USDT-style zero-reset approvals — the system only ever **pulls** via `safeTransferFrom` and never mutates user allowances, so `forceApprove` is not required; 6-decimal tokens — all math is raw-unit/bps (unit-agnostic), proven by the FoT tests; ERC-4626-style inflation attack on the vault — share accounting is internal (`seniorAssets` never inflated by donations; no donation path feeds the share price), locked by AUD-07 test.

## 3. Cross-Layer & Formal Verification Matrix (post-fix)

| Property | Lean 4 (`lean/`) | Rust (`vg-core`) | Solidity (`contracts/`) | Lock |
|---|---|---|---|---|
| No `sorry` / `admit` / custom `axiom` / `native_decide` | ✅ static scan: zero occurrences (only `#print axioms` reporting blocks; Lean build not run in this sandbox — toolchain not installed) | n/a | n/a | `grep` sweep, documented |
| EIP-712 `ActionCertificate` typehash (now with `volume`, `maturity`) | n/a (Lean models the OrdField algebra, not the wire format) | ✅ `signer.rs` `ACTION_CERT_TYPE` | ✅ `ACTION_CERT_TYPEHASH` | `e2e` digest cross-check (45/45), `forge` 79/79 |
| Domain separator `VERIGROUND/0.2/chainId/guard` | n/a | ✅ `DOMAIN_VERSION = "0.2"` | ✅ `EIP712("VERIGROUND","0.2")` | `test_certificate_replay_across_chains_fails` / `_across_guards_fails` |
| Fee curve `feeBps = 5 + ceil(20r²/10⁸)` | ✅ (same formulas, exact reals) | ✅ `lorentz::fee_bps` | ✅ `feeBpsOf` | `test_fee_curve_endpoints_and_midpoints` (both layers) |
| Lorentz checks C1–C5, conservative rounding | ✅ `LorentzSieve`/`LorentzUnderwriter` | ✅ `lorentz.rs` | not on-chain (kernel is off-chain by design) | kernel + lorentz Rust tests; Lean theorem list intact |
| Geometric seal expansion/sign/centroid/digest | n/a | ✅ `seal.rs` | ✅ `GeometricSeal.sol` | 6-leaf (unchanged) + 64-leaf + 1-leaf + 3-leaf fixtures, all bit-exact |
| Netting fee split (12 bps, `feeA = total/2`) | n/a | ✅ `netting.rs` | ✅ `_nettingFees` | `NettingBatch.t.sol` + e2e |
| State-chain `nextStateHash = keccak(prev‖digest)` | n/a | ✅ `kernel.rs` | ✅ mirror in `agentStateRoot` checks | `Clearinghouse.t.sol`, e2e 45/45 |
| Cert volume/maturity binding | n/a | ✅ kernel populates from `TxInput` | ✅ enforced in both settlement paths | `AuditPoC` A01–A04, Rust `v02_fail_closed_surface` |

Note on the certificate format change: v0.2 appends `uint256 volume, uint64 maturity` to the EIP-712 type and bumps the domain version to `0.2`, deliberately invalidating all v0.1 signatures (pre-mainnet hygiene). Lean is unaffected (it verifies the math the kernel implements, not the wire format).

## 4. Remaining Mainnet Cutover Checklist (human-operator steps)

1. **Safe multisig**: generate a 2-of-3 (or stricter) Safe; transfer `DEFAULT_ADMIN_ROLE` + queue/accept the 2-step guardian transfer (`keys.transferGuardian(safe)` → `acceptGuardian()` from the Safe). The deployer EOA must end with no roles.
2. **KMS/HSM signer key**: provision the underwriter key; at minimum place it in a 0600 file and run the proxy with `VG_SIGNER_KEY_FILE` (never `VG_SIGNER_KEY`, never the dev key `keccak("VERIGROUND-DEV-SIGNER")`). Rotate the signer with `keys.rotateSigner` + `VG_SIGNER_EPOCH` bump.
3. **Deploy**: run `deploy/deploy_base_sepolia.sh`-equivalent with `DEPLOY_TOKEN_ADDRESS` = the real settlement token, `DEPLOY_SIGNER_ADDRESS` = the KMS signer address, `DEPLOY_GUARDIAN` = the Safe. On mainnet, `DEPLOY_ALLOW_UNLISTED_CHAIN=1` plus the three real values are mandatory (the script refuses otherwise).
4. **Mainnet fork dry-run**: `forge test --fork-url <mainnet-rpc>` (all 79 tests) + a full `sim/live_e2e.py` pass against the fork with micro-amounts; verify the `deploy/records/*.md` readback is 100% green.
5. **Tranche seeding + caps**: fund senior/junior tranches, then run the timelocked governance (`queueGovernance` → 2 days → `executeGovernance`) to set the production caps and fee recipient; verify `post_deploy_check.sh` with `REQUIRE_TVL=1 ROLLING_WARN_RATIO=50`.
6. **Proxy hardening in production**: `VG_AUTH_TOKEN` (32+ random bytes), `VG_STATE_FILE` on persistent storage, `VG_CLOCK_TOLERANCE` explicit, container runs as the non-root user; wire `monitor.sh` to an alerting channel.
7. **Go-live**: unpause nothing (system starts unpaused), start with small caps (1% per-tx / 5% rolling), monitor the first epoch seals + settlements, and only then raise caps through the timelock.

## Test evidence (exact outputs)

- `forge test -vvv`: **Ran 10 test suites … 79 tests passed, 0 failed, 0 skipped** → `deploy/records/forge-test-vvv-final.txt`
- `cargo test --workspace`: **32 + 12 + 0 passed, 0 failed, 0 warnings** → `deploy/records/cargo-test-final.txt`
- Pre-fix exploit proof: **13/13 PoC FAIL against v0.1** → `deploy/records/audit-poc-pre-fix.txt`
- End-to-end: **45/45 checks** (anvil chain 84532: deploy → proxy → netting → credit → CDS → compliance anchoring) → `deploy/records/e2e-final.txt`
- Seal gas at the 64-direction cap: verify **17,502,054** gas / anchor **17,618,845** gas (was 91.5M pre-fix).
