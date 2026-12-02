# VERIGROUND DeFi v0.1 — Live Deployment Runbook (Base Sepolia)

This runbook takes the repository from a clean checkout to a live,
verified machine clearinghouse on **Base Sepolia** (chain id 84532), and
keeps it running: funding the tranches, running the vg-proxy airlock with
a production signer, smoke-testing the live flow, and operating the
governance surface (caps, pause, key rotation, self-freeze).

Everything below was **rehearsed end-to-end** on a local
`anvil --chain-id 84532` with the exact same scripts
(`deploy/records/deploy-20261130T063743Z.md` is the rehearsal record);
the only difference for live is the RPC and a funded key.

---

## 1. Prerequisites

### 1.1 Toolchains (project-local; no system installs)

| Tool | Location | env prefix |
| --- | --- | --- |
| Lean 4.36.0 (elan) | `/home/z/my-project/.elan` | `ELAN_HOME=/home/z/my-project/.elan` and `PATH=/home/z/my-project/.elan/bin:$PATH` |
| Rust 1.100.1 | `/home/z/my-project/.cargo`, `.rustup` | `RUSTUP_HOME=/home/z/my-project/.rustup CARGO_HOME=/home/z/my-project/.cargo` and `PATH=/home/z/my-project/.cargo/bin:$PATH` |
| Foundry 1.10.1 | `/home/z/my-project/.foundry` | `PATH=/home/z/my-project/.foundry:$PATH` |

The deploy scripts apply these prefixes themselves. All toolchain cache
writes are kept inside the repository (repo-local `HOME`
`deploy/.foundry-home`, seeded with the pinned solc 0.8.24 from
`sim/.demo-home`).

### 1.2 Acceptance gate (must be green before deploying)

```bash
cd lean && lake build                 # 0 errors / 0 warnings / 0 sorries
cd .. && cargo test --workspace       # 29/29
cargo bench -p vg-core                # verify_tx p99 < 10 µs (asserts itself)
cd contracts && forge test -vvv       # 6 suites, 51/51
```

The `deploy_base_sepolia.sh` pre-flight re-runs the contract build+tests
automatically.

### 1.3 Keys

- **Deployer key** — a funded Base Sepolia account (faucet ETH is enough;
  the deployment costs ≈ 0.02 testnet ETH at default gas). The deployer is
  the initial `GUARDIAN` unless `DEPLOY_GUARDIAN` is set.
- **Underwriter signer key** — the vg-proxy EIP-712 key. Generate one:
  `cast wallet new` (never reuse the deterministic local-dev key
  `keccak("VERIGROUND-DEV-SIGNER")`; the deploy script registers whatever
  address you give it, and warns loudly if none was provided).
- **Separation of powers**: hold the guardian key and the signer key in
  different environments (guardian = cold, signer = the proxy host).

---

## 2. Deploy

```bash
cd /home/z/my-project/download/veriground-defi

DEPLOYER_KEY=0x… \
DEPLOY_SIGNER_ADDRESS=0x… \      # from `cast wallet new` (its address)
RPC_URL=https://sepolia.base.org \
bash deploy/deploy_base_sepolia.sh
```

Optional overrides (defaults in parentheses):

```bash
DEPLOY_TOKEN_ADDRESS=0x…         # live settlement token; 0x0 deploys VGUSD demo token
DEPLOY_GUARDIAN=0x…              # RBAC trust root (default: deployer)
DEPLOY_SIGNER_EPOCH=1            # epoch the proxy signs under
DEPLOY_PAYOUT_PER_TX_BPS=100     # per-tx payout cap, bps of vault TVL (1%)
DEPLOY_ROLLING_PAYOUT_BPS=500    # rolling payout cap, bps of TVL (5%)
DEPLOY_PAYOUT_WINDOW=86400       # rolling window, seconds
DEPLOY_SELF_FREEZE_THRESHOLD=500000000000000000000000  # autonomous freeze threshold
EXTRA_FORGE_ARGS="--verify …"    # optional explorer verification flags
```

What the script does (fail-closed at every step):

1. **Pre-flight** — toolchain check, `eth_chainId` must be `84532`,
   `forge build` + the full 51-test suite locally.
2. **Broadcast** — `forge script script/Deploy.s.sol --broadcast --slow`
   (one tx at a time, waits for each receipt) with your env configuration.
   Deployment order: token → `UnderwriterKeyManager` → `PrimeCreditVault`
   → `ParametricGuard` → `vault.setGuard` → `AgentCDSMarket` →
   `registerSigner` + `SETTLEMENT_ROLE` grant.
3. **On-chain readback** — verifies `vault.guard == guard`, the guard's
   `SETTLEMENT_ROLE`, `isValidUnderwriter(signer, epoch)`, the configured
   caps, `paused == false`, and that the token is live code.
4. **Record** — writes `deploy/records/deploy-<UTC>.md` with all
   addresses, configuration, transaction hashes and a ready-to-source
   vg-proxy environment block. Any failed readback aborts with a nonzero
   exit and the record is kept for forensics.

Smoke-test the readback any time (read-only, monitoring-safe):

```bash
RPC_URL=https://sepolia.base.org \
KEYS=0x… VAULT=0x… GUARD=0x… CDS=0x… TOKEN=0x… SIGNER=0x… EPOCH=1 \
bash deploy/post_deploy_check.sh            # add REQUIRE_TVL=1 after funding
```

---

## 3. Fund the tranches and wire allowances

The vault is a two-tier (senior first / junior first-loss) structure. From
the record's addresses (`cast send` with each LP's key):

```bash
# Whitelist-typical amounts; the demo values are 1M / 100k tokens.
cast send $TOKEN "mint(address,uint256)" $LP_SENIOR 1000000000000000000000000 --rpc-url … --private-key $TOKEN_OWNER   # only for the VGUSD demo token
cast send $TOKEN "approve(address,uint256)" $VAULT 0x…max --rpc-url … --private-key $LP_SENIOR_KEY
cast send $VAULT "depositSenior(uint256)" 1000000000000000000000000 --rpc-url … --private-key $LP_SENIOR_KEY
# same for the junior LP: approve + depositJunior
# agent collateral (underwrites the ≤ 5x credit lines):
cast send $VAULT "depositCollateral(address,uint256)" $AGENT 1000000000000000000000 --rpc-url … --private-key $SPONSOR_KEY
```

Agents that will settle through the guard must approve it for the tokens
they deliver (A2A netting pulls `amountIn` per leg):

```bash
cast send $TOKEN "approve(address,uint256)" $GUARD 0x…max --rpc-url … --private-key $AGENT_KEY
```

---

## 4. Run the vg-proxy airlock (production signer)

```bash
cp deploy/proxy.env.example deploy/proxy.env   # fill in; never commit it
source deploy/proxy.env
cargo run --release -p vg-proxy
```

The environment template carries the EIP-712 domain
(`VG_CHAIN_ID=84532`, `VG_VERIFYING_CONTRACT=$GUARD`), the signer key +
epoch, and the kernel whitelists (`VG_WHITELISTED_TOKENS`,
`VG_WHITELISTED_ROUTERS`) — the domain **must** match the deployed guard
exactly or every certificate is refused (fail-closed).

Production posture (both fail-closed):

- **`VG_AUTH_TOKEN`** — a bearer token gating `/rpc`, `/refusals` and
  `/compliance/epoch-proof`. Unset means those routes refuse *every*
  request (401); `/health` stays open for liveness probes. Generate one:
  `openssl rand -hex 16`.
- **`VG_STATE_FILE`** — a JSON snapshot of the tracked agent states,
  compliance ledgers, buffered intents and refusals, rewritten atomically
  after every mutation and reloaded at boot. This is what makes the proxy
  survive free-tier redeploys/sleeps (pair it with a persistent disk; on
  Render free, a reclone loses the disk, so re-seed from
  `deploy/live-state.json` in the repo or upgrade to a paid disk).

`vg_epochSeal` (JSON-RPC) seals an agent's compliance epoch into the
Geometric Seal primitive: the epoch's leaves embed as φ-separated
directions on `S^7`, the centroid `V_Seal` commits to them, and the
returned `(leaves, salts, centroid, digest)` anchors on-chain via
`GeometricSeal.anchorSeal` — the on-chain verifier recomputes the
identical embedding bit-for-bit from the raw leaves.

Verify the airlock:

```bash
curl -s localhost:8547/health        # chainId 84532, verifyingContract == guard, signerAddress
# on-chain cross-check:
cast call $KEYS "isValidUnderwriter(address,uint64)" <signerAddress> $EPOCH --rpc-url …
```

The whole flow — funding, the second netting leg, the GeometricSeal
deployment, both intents, the on-chain settlement, the one-shot replay
refusal, the epoch seal and its on-chain anchor, and a
proxy-restart persistence check — is automated against the public chain:

```bash
source deploy/live-keys.env && python3 sim/live_e2e.py
```

Manual smoke flow (the same steps): submit two opposing
intents via `POST /rpc {"method":"vg_submitIntent",…}`, net them
(`vg_netTryMatch`), then settle the batch on-chain:

```bash
cast send $GUARD "settleNettedBatch((uint64,uint64,uint64,address,address,address,address,uint256,uint256,uint16,bytes32,bytes32,bytes32,bytes32),bytes,(uint64,uint64,uint64,uint32,int64,int64,address,bytes32,bytes32,bytes32),bytes,(uint64,uint64,uint64,uint32,int64,int64,address,bytes32,bytes32,bytes32),bytes)" \
  <batch tuple> <batchSig> <certA tuple> <sigA> <certB tuple> <sigB> \
  --rpc-url … --private-key $ANY_KEY
```

(the full argument assembly is done by `sim/e2e_clearinghouse_demo.py`
against anvil; the tuples come verbatim from the RPC responses).

---

## 5. Operations

All governance lives behind `GUARDIAN_ROLE` on the `UnderwriterKeyManager`
(the deployer by default; transfer it to a cold multisig before real
volume: `keys.grantRole(keys.GUARDIAN_ROLE(), multisig)` then revoke the
deployer).

| Operation | Call |
| --- | --- |
| Tighten caps (timelocked) | `guard.queueGovernance(perTxBps, rollingBps, windowSeconds, 0)` → wait `GOVERNANCE_DELAY` (2 days) → `guard.executeGovernance()` (anyone) |
| Fee recipient (timelocked) | `guard.queueGovernance(perTxBps, rollingBps, windowSeconds, 0xNewFeeTo)` → 2-day delay → `executeGovernance()` |
| Circuit breaker | `guard.setPaused(true)` — blocks every settlement path |
| Rotate the proxy signer | `keys.rotateSigner(oldSigner, newSigner)` (epoch bumps; old certificates die) then update `VG_SIGNER_EPOCH` on the proxy |
| Unfreeze a signer | `keys.unfreezeSigner(0x…)` — only after forensics |
| Anchor compliance roots | `guard.anchorComplianceRoot(agent, root)` — the epoch Merkle export (`GET /compliance/epoch-proof`) |
| Anchor a Geometric Seal | `vg_epochSeal` → `seal.anchorSeal(epoch, leaves, salts, centroid, digest)` from the signer key (`SEALER_ROLE`) |

Autonomous protections (no operator needed):

- **Self-freeze** — when a signer's rolling shortfall payouts
  (`guard.liquidateCredit` → `keys.recordPayout`) exceed
  `selfFreezeThreshold` inside `payoutWindowLength`, the signer freezes
  and every later certificate of that signer is refused chain-wide.
- **Risk caps** — prime-credit draws are bounded per tx (1% of TVL) and
  per rolling window (5% of TVL) at the guard, in addition to the
  certificate's own `maxLeverageBps` (≤ 5.0x) and the vault's hard 5x
  ceiling.
- **Monitoring** — `bash deploy/monitor.sh 300` runs
  `post_deploy_check.sh` on a schedule and logs one line per probe to
  `deploy/monitor.log` (zero-cost scheduling: a GitHub Actions cron or a
  free-tier cron job); two consecutive failures page you.

- **One-shot settlement** — every netted batch settles exactly once
  (`settledBatch[digest]`); state chains (`agentStateRoot` + nonce) make
  certificate replay impossible.

---

## 6. Rollback / incident notes

- The system is **fail-closed**: pause (`guard.setPaused(true)`) stops
  all settlements; the vault's outstanding debts remain collectible via
  `repay`/`liquidateCredit` (also pausable — pause first, then unwind).
- A bad signer: `keys.rotateSigner` or let the self-freeze handle it;
  frozen signers cannot be re-registered without
  `unfreezeSigner` (guardian).
- There is no upgrade path in v0.1 (immutable contracts); incidents are
  handled by pause + drain (`redeemSenior`/`redeemJunior` pro-rata) +
  redeploy. This is a testnet-grade v0.1 — do not put mainnet funds in it.
