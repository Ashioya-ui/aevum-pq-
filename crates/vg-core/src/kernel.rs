//! # Kernel — the deterministic underwriting verifier (< 10 µs)
//!
//! `verify_tx` evaluates one agent action against the immutable [`Policy`],
//! the agent's tracked [`AgentState`] (the certified trajectory window and
//! the `agentStateRoot` hash chain), and the current time. It returns
//! [`Decision::Accept`] with a fully populated [`ActionCertificate`], or
//! [`Decision::Refuse`] with a structured [`ProofCarryingRefusal`] —
//! **fail-closed on anything malformed, unknown, overflowing, or Lorentz-
//! violating; it never panics.**
//!
//! Hot-path discipline (verified by `cargo bench`):
//! * **zero heap allocation** — all data is fixed-size arrays and by-value
//!   return; even the keccak digests run over stack buffers;
//! * **zero floats** — checked `i128` fixed point only
//!   (`docs/lorentz_bridge_derivation.md`, §3);
//! * the check set is exactly the operational Layer-1 `StepCertified`
//!   — (C1)–(C3) plus (C5) — plus the policy gates, so `rust_accept(tx)
//!   ⇒ lean_ordfield_invariant(tx)` (§3.4 of the derivation). The strong
//!   per-step reduction (C4, Layer-1 `StepCertifiedStrong`) is available
//!   per epoch but is not part of the operational hot path.
//!
//! The caller (vg-proxy) applies an accepted certificate to the agent state
//! with [`apply_accept`] and appends the compliance leaf to the audit
//! ledger — both outside the hot path.

use crate::attestation::{compliance_leaf, DecisionKind};
use crate::lorentz::{
    check_cone, check_halfspace, fee_bps, max_leverage_bps, slack_bps, state_hash, LState,
    MAX_ACTIONS,
};
use crate::policy::Policy;
use crate::signer;

/// Structured refusal codes (fail-closed, machine-readable).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum RefusalCode {
    /// Malformed calldata / fields.
    MalformedData = 1,
    /// Router not whitelisted.
    UnknownRouter = 2,
    /// Token not whitelisted.
    UnknownToken = 3,
    /// Nonce does not extend the agent's chain.
    NonceMismatch = 4,
    /// Deadline expired.
    DeadlineExpired = 5,
    /// Exposure τ outside the window `[0, τ_H]` (check C1).
    TauWindow = 6,
    /// Exposure τ not monotone (check C2).
    TauNotMonotone = 7,
    /// Fixed-point range guard violation or arithmetic overflow.
    ArithmeticGuard = 8,
    /// Lorentz solvency cone violation (check C3).
    ConeViolation = 9,
    /// Strict Lorentz reduction violation (C4) — emitted only by the
    /// strong per-epoch mode; the operational `verify_tx` matches the
    /// Layer-1 `StepCertified` (C1–C3 + C5).
    ReductionViolation = 10,
    /// Lorentz halfspace append condition violation (check C5).
    HalfspaceViolation = 11,
    /// Per-epoch action cap exhausted — settle the epoch first.
    WindowFull = 12,
    /// Per-tx insured volume above `maxInsuredVolumePerBlock`.
    VolumeCap = 13,
}

impl RefusalCode {
    /// The wire code.
    pub fn code(self) -> u32 {
        self as u32
    }
}

/// The kind of agent action underwritten.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum TxKind {
    /// A whitelisted swap through a whitelisted router.
    Swap = 1,
    /// An undercollateralized prime-credit execution.
    PrimeCredit = 2,
}

/// The agent's intent plus the simulated post-state (the state diff the
/// kernel evaluates). Fixed-size, allocation-free.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TxInput {
    /// Agent identity (`agentId`).
    pub agent_id: [u8; 20],
    /// Replay-protecting nonce (must equal the agent state's nonce).
    pub nonce: u64,
    /// Absolute deadline (block timestamp).
    pub deadline: u64,
    /// Action kind.
    pub kind: TxKind,
    /// Target router (whitelisted).
    pub router: [u8; 20],
    /// Input token (whitelisted).
    pub token_in: [u8; 20],
    /// Output token (whitelisted).
    pub token_out: [u8; 20],
    /// Input amount (raw token units).
    pub amount_in_raw: u128,
    /// Minimum accepted output (raw token units) — execution-shortfall
    /// parameter for the on-chain waterfall.
    pub min_out_raw: u128,
    /// Simulated post-state portfolio exposures (fixed-point raw, scale
    /// `S = 10^9`), indexed by the policy's asset order.
    pub assets_post: [i128; 8],
    /// Simulated post-state cumulative exposure τ (fixed-point raw).
    pub tau_post: i128,
    /// v0.2: the signed maturity of a prime-credit draw (unix seconds;
    /// zero for plain swaps — the certificate carries it, so the
    /// settlement layer can bind the executed maturity to it).
    pub maturity: u64,
}

/// The per-agent tracked state: the certified trajectory window and the
/// `agentStateRoot` hash chain. All fixed-size.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AgentState {
    /// Agent identity.
    pub agent_id: [u8; 20],
    /// Next expected nonce.
    pub nonce: u64,
    /// Current `agentStateRoot` (the on-chain-anchored hash chain head).
    pub state_root: [u8; 32],
    /// Certified trajectory window (append order, oldest first).
    pub window: [LState; MAX_ACTIONS],
    /// Live window length.
    pub window_len: usize,
}

impl AgentState {
    /// A fresh genesis agent state: empty window, zero chain head.
    pub fn genesis(agent_id: [u8; 20]) -> Self {
        AgentState {
            agent_id,
            nonce: 0,
            state_root: [0u8; 32],
            window: [LState::genesis(); MAX_ACTIONS],
            window_len: 0,
        }
    }
}

/// The EIP-712 signed certificate emitted on acceptance. Fixed-size, zero
/// allocation; `chainId` / `verifyingContract` live in the EIP-712 domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ActionCertificate {
    /// Per-signer epoch (revocation counter from `UnderwriterKeyManager`).
    pub signer_epoch: u32,
    /// Agent nonce (replay protection).
    pub nonce: u64,
    /// Absolute deadline.
    pub deadline: u64,
    /// Refusal code (0 for accepted certificates).
    pub refusal_code: u32,
    /// Normalized remaining slack in bps `[0, 10_000]`.
    pub slack_bps: i64,
    /// Dynamic prime leverage cap in bps `[10_000, 50_000]`.
    pub max_leverage_bps: i64,
    /// Dynamic underwriting fee in bps `[5, 25]`.
    pub fee_bps: i64,
    /// Agent identity.
    pub agent_id: [u8; 20],
    /// Hash-chain continuity: `keccak256(prevStateHash ‖ certDigest)`.
    pub prev_state_hash: [u8; 32],
    /// `nextStateHash` — becomes the agent's new `agentStateRoot`.
    pub next_state_hash: [u8; 32],
    /// Merkle audit leaf (Category 3 proof-of-control).
    pub compliance_leaf: [u8; 32],
    /// v0.2: the certified action volume (raw units of the action's input
    /// token) — the on-chain settlement paths bound `amountIn` / draw
    /// principals by it.
    pub volume: u128,
    /// v0.2: the certified prime-credit maturity (unix seconds; 0 for
    /// plain swap intents).
    pub maturity: u64,
}

impl ActionCertificate {
    /// The EIP-712 digest of this certificate
    /// (`keccak256(0x1901 ‖ domainSeparator ‖ structHash)`).
    pub fn digest(&self, chain_id: u64, verifying_contract: &[u8; 20]) -> [u8; 32] {
        signer::cert_digest(
            chain_id,
            verifying_contract,
            self.signer_epoch,
            self.nonce,
            self.deadline,
            self.refusal_code,
            self.slack_bps,
            self.max_leverage_bps,
            &self.agent_id,
            &self.prev_state_hash,
            &self.next_state_hash,
            &self.compliance_leaf,
            self.volume,
            self.maturity,
        )
    }

    /// Digest over the `Policy`-cached domain separator and type hash —
    /// byte-identical to [`Self::digest`] over the same chain id and
    /// verifying contract, without re-hashing the constant domain / type
    /// pieces. This is the hot-path entry used by `verify_tx`.
    pub fn digest_with_domain(
        &self,
        domain: &[u8; 32],
        type_hash: &[u8; 32],
    ) -> [u8; 32] {
        signer::cert_digest_with_domain(
            domain,
            type_hash,
            self.signer_epoch,
            self.nonce,
            self.deadline,
            self.refusal_code,
            self.slack_bps,
            self.max_leverage_bps,
            &self.agent_id,
            &self.prev_state_hash,
            &self.next_state_hash,
            &self.compliance_leaf,
            self.volume,
            self.maturity,
        )
    }
}

/// A structured, proof-carrying refusal: the reason code plus the auditable
/// evidence hash (keccak of the offending inputs), never a panic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProofCarryingRefusal {
    /// Machine-readable refusal code.
    pub code: u32,
    /// The agent the refusal applies to.
    pub agent_id: [u8; 20],
    /// The nonce of the refused action.
    pub nonce: u64,
    /// The state-root chain head at refusal time.
    pub prev_state_hash: [u8; 32],
    /// Keccak-256 over the offending transaction fields — the
    /// proof-of-refusal evidence (Category 3 audits refusals too).
    pub evidence: [u8; 32],
}

/// The kernel decision — fixed-size payloads, by value, zero allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    /// Underwritten — emits the certificate for on-chain settlement.
    Accept(ActionCertificate),
    /// Fail-closed — emits the proof-carrying refusal.
    Refuse(ProofCarryingRefusal),
}

/// A certified 16-state trajectory (fixed-point raw, scale `S = 10^9`),
/// found with `scripts/veriground/trajectory_beam2.py` against the exact
/// kernel check set (C1–C5 with `ε = 4`, `τ_H = 5`): every append below
/// passes `verify_tx`, filling the whole per-epoch window. Used by the
/// unit tests and the Criterion deep-window benchmark.
pub const CERT_TRAJECTORY: [[i128; 8]; 16] = [
    [-588251595, 530908291, 530453531, -296673323, 0, 0, 0, 0],
    [-512421699, 423543000, 421452140, -239277629, 0, 0, 0, 0],
    [-389101194, 338136292, 343010275, -192422047, 0, 0, 0, 0],
    [-398089382, 350721802, 313043171, -179378246, 0, 0, 0, 0],
    [-274320115, 274669493, 220145568, -129641836, 0, 0, 0, 0],
    [-206728652, 202282298, 178478397, -107967100, 0, 0, 0, 0],
    [-168129045, 161505787, 147047502, -83029880, 0, 0, 0, 0],
    [-145857085, 155324663, 143299878, -84366430, 0, 0, 0, 0],
    [-119042989, 132189881, 124917602, -79541585, 0, 0, 0, 0],
    [-102731342, 103871497, 99774777, -65687873, 0, 0, 0, 0],
    [-78328901, 91061951, 73885671, -56512548, 0, 0, 0, 0],
    [-58508381, 66227391, 51176030, -40573928, 0, 0, 0, 0],
    [-45532024, 44015588, 40025613, -31096293, 0, 0, 0, 0],
    [-31294915, 35426710, 29489593, -24430343, 0, 0, 0, 0],
    [-24716516, 27060881, 23056381, -16218333, 0, 0, 0, 0],
    [-20151772, 20163847, 17641960, -13423503, 0, 0, 0, 0],
];

/// The exposure coordinates (`τ`, fixed-point raw) of [`CERT_TRAJECTORY`].
pub const CERT_TAUS: [i128; 16] = [
    511515951, 520337386, 526680080, 532726319, 539039964, 545973299,
    551481933, 557930246, 563935335, 569647251, 575863870, 581914774,
    588081100, 594541540, 600536004, 606739002,
];

/// Refusal evidence hash: keccak over the fixed-size encoding of the
/// offending inputs.
fn refusal_evidence(tx: &TxInput) -> [u8; 32] {    use tiny_keccak::{Hasher, Keccak};
    let mut k = Keccak::v256();
    let mut out = [0u8; 32];
    k.update(&tx.agent_id);
    k.update(&tx.nonce.to_be_bytes());
    k.update(&tx.deadline.to_be_bytes());
    k.update(&[tx.kind as u8]);
    k.update(&tx.router);
    k.update(&tx.token_in);
    k.update(&tx.token_out);
    k.update(&tx.amount_in_raw.to_be_bytes());
    k.update(&tx.min_out_raw.to_be_bytes());
    for a in tx.assets_post.iter() {
        k.update(&a.to_be_bytes());
    }
    k.update(&tx.tau_post.to_be_bytes());
    k.finalize(&mut out);
    out
}

fn refuse(tx: &TxInput, state: &AgentState, code: RefusalCode) -> Decision {
    Decision::Refuse(ProofCarryingRefusal {
        code: code.code(),
        agent_id: tx.agent_id,
        nonce: tx.nonce,
        prev_state_hash: state.state_root,
        evidence: refusal_evidence(tx),
    })
}

/// **The deterministic verifier.** Evaluates the simulated state diff of
/// one agent action and returns `Accept` / `Refuse` — fail-closed, zero
/// allocation, zero floats, < 10 µs.
///
/// Check order (each failure short-circuits with its refusal code):
/// deadline → nonce → whitelists → volume cap → window capacity →
/// range guards → (C1) τ-window → (C2) τ-monotone → (C3) cone →
/// (C5) halfspaces → certificate assembly. The operational mode matches
/// the Layer-1 `StepCertified` (C1–C3 + C5); the strong per-epoch mode
/// would additionally enforce (C4) strict reduction.
pub fn verify_tx(
    policy: &Policy,
    state: &AgentState,
    tx: &TxInput,
    now: u64,
    signer_epoch: u32,
) -> Decision {
    // Malformed: empty tokens or zero amounts are never underwritten.
    if tx.token_in == [0u8; 20]
        || tx.token_out == [0u8; 20]
        || tx.router == [0u8; 20]
        || tx.amount_in_raw == 0
    {
        return refuse(tx, state, RefusalCode::MalformedData);
    }
    if now > tx.deadline {
        return refuse(tx, state, RefusalCode::DeadlineExpired);
    }
    if tx.nonce != state.nonce {
        return refuse(tx, state, RefusalCode::NonceMismatch);
    }
    if !policy.router_allowed(&tx.router) {
        return refuse(tx, state, RefusalCode::UnknownRouter);
    }
    if !policy.token_allowed(&tx.token_in) || !policy.token_allowed(&tx.token_out) {
        return refuse(tx, state, RefusalCode::UnknownToken);
    }
    if tx.amount_in_raw > policy.max_insured_volume_per_block {
        return refuse(tx, state, RefusalCode::VolumeCap);
    }
    if state.window_len >= policy.max_actions_per_epoch as usize {
        return refuse(tx, state, RefusalCode::WindowFull);
    }
    // Range guards (§3.1 of the derivation) — re-asserted on every input.
    const RAW_COORD_MAX: i128 = 1 << 60;
    for &a in tx.assets_post.iter() {
        if a > RAW_COORD_MAX || a < -RAW_COORD_MAX {
            return refuse(tx, state, RefusalCode::ArithmeticGuard);
        }
    }
    if tx.tau_post < 0 || tx.tau_post > RAW_COORD_MAX {
        return refuse(tx, state, RefusalCode::ArithmeticGuard);
    }
    // (C1) exposure window.
    if tx.tau_post > policy.tau_h_raw {
        return refuse(tx, state, RefusalCode::TauWindow);
    }
    // (C2) exposure monotone through the append.
    let new_state = LState { assets: tx.assets_post, tau: tx.tau_post };
    if state.window_len > 0 {
        let last = &state.window[state.window_len - 1];
        if last.tau > tx.tau_post {
            return refuse(tx, state, RefusalCode::TauNotMonotone);
        }
        // (C5) Lorentz halfspace append condition over the adjacent pairs
        // of the certified prefix, tested at the new action.
        for i in 0..state.window_len.saturating_sub(1) {
            let (a, b) = (&state.window[i], &state.window[i + 1]);
            if check_halfspace(policy.eps_raw, a, b, &new_state).is_none() {
                return refuse(tx, state, RefusalCode::HalfspaceViolation);
            }
        }
    }
    // (C3) Lorentz solvency cone with the guard margin (for window_len == 0
    // this is the genesis InConeL condition).
    if check_cone(policy.eps_raw, &new_state).is_none() {
        return refuse(tx, state, RefusalCode::ConeViolation);
    }
    // Certified: compute the reported risk numbers.
    let Some(slack) = slack_bps(policy.eps_raw, &new_state) else {
        return refuse(tx, state, RefusalCode::ArithmeticGuard);
    };
    let lev = max_leverage_bps(slack);
    let fee = fee_bps(slack);
    let leaf = compliance_leaf(
        DecisionKind::Accepted,
        0,
        &tx.agent_id,
        tx.nonce,
        slack,
        lev,
        &state.state_root,
        &state.state_root,
    );
    // Deterministic state-root step: next = keccak(prev ‖ certDigest), a
    // single pass over the final certificate fields (the digest binds the
    // certificate exactly as signed and verified on-chain). The digest
    // uses the policy-cached domain separator and type hash (pure
    // functions of the policy — the same values the recomputing path
    // would derive, verified by the policy tests).
    let mut cert = ActionCertificate {
        signer_epoch,
        nonce: tx.nonce,
        deadline: tx.deadline,
        refusal_code: 0,
        slack_bps: slack,
        max_leverage_bps: lev,
        fee_bps: fee,
        agent_id: tx.agent_id,
        prev_state_hash: state.state_root,
        next_state_hash: state.state_root,
        compliance_leaf: leaf,
        volume: tx.amount_in_raw,
        maturity: tx.maturity,
    };
    let digest =
        cert.digest_with_domain(&policy.domain_separator, &policy.action_cert_type_hash);
    let next_root = state_hash(&state.state_root, &digest);
    cert.next_state_hash = next_root;
    Decision::Accept(cert)
}

/// Apply an accepted certificate to the agent state (proxy-side): append
/// the certified state to the trajectory window, advance the nonce and
/// the `agentStateRoot` chain. Errors if the certificate does not extend
/// the given state (defensive; the proxy holds the lock).
pub fn apply_accept(
    state: &mut AgentState,
    tx: &TxInput,
    cert: &ActionCertificate,
) -> Result<(), &'static str> {
    if cert.nonce != state.nonce || state.window_len >= MAX_ACTIONS {
        return Err("certificate does not extend the agent state");
    }
    state.window[state.window_len] = LState { assets: tx.assets_post, tau: tx.tau_post };
    state.window_len += 1;
    state.nonce += 1;
    state.state_root = cert.next_state_hash;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lorentz::SCALE;

    fn demo_policy() -> Policy {
        Policy::compile(
            84532,
            [0x42; 20],
            4 * SCALE,  // ε = 4  → cone ‖x‖² < 4τ²
            5 * SCALE,  // τ_H = 5
            &[[0x11; 20]],
            &[[0xa0; 20], [0xb0; 20]],
            16,
            1_000_000 * 10u128.pow(18),
            10_000 * 10u128.pow(18),
            50_000 * 10u128.pow(18),
        )
        .unwrap()
    }

    fn good_tx(agent: [u8; 20], nonce: u64) -> TxInput {
        // Genesis action: x = (0.5, 0, …), τ = 1 → ‖x‖² = 0.25 < 4·1 ✓ in cone.
        TxInput {
            agent_id: agent,
            nonce,
            deadline: 10_000_000,
            kind: TxKind::Swap,
            router: [0x11; 20],
            token_in: [0xa0; 20],
            token_out: [0xb0; 20],
            amount_in_raw: 10u128.pow(18),
            min_out_raw: 9 * 10u128.pow(17),
            assets_post: [SCALE / 2, 0, 0, 0, 0, 0, 0, 0],
            tau_post: SCALE,
            maturity: 0,
        }
    }

    const AGENT: [u8; 20] = [0x42; 20];

    #[test]
    fn accepts_genesis_and_chains_state_root() {
        let policy = demo_policy();
        let state = AgentState::genesis(AGENT);
        match verify_tx(&policy, &state, &good_tx(AGENT, 0), 0, 7) {
            Decision::Accept(cert) => {
                assert_eq!(cert.nonce, 0);
                assert_eq!(cert.signer_epoch, 7);
                // Zero-portfolio-distance genesis: x = (0.5, 0, …), τ = 1 →
                // slack = ετ² − ‖x‖² = 4 − 0.25 = 3.75 → ~9375 bps of 10^4
                // (fixed-point conservative rounding puts it in 9300..9400).
                assert!(
                    (9300..=9400).contains(&cert.slack_bps),
                    "slackBps = {}",
                    cert.slack_bps
                );
                assert_eq!(cert.prev_state_hash, [0u8; 32]);
                assert_ne!(cert.next_state_hash, [0u8; 32]);
                assert_ne!(cert.compliance_leaf, [0u8; 32]);
                // Chain semantics: the EIP-712 digest binds the pre-chain
                // certificate (nextStateHash = the continuity pre-image =
                // prevStateHash); the chain step derives the next
                // agentStateRoot as keccak(prev ‖ digest).
                let mut prechain = cert;
                prechain.next_state_hash = cert.prev_state_hash;
                let d = prechain.digest(policy.chain_id, &policy.verifying_contract);
                assert_eq!(
                    cert.next_state_hash,
                    state_hash(&[0u8; 32], &d),
                    "nextStateHash must be keccak(prev ‖ digest)"
                );
            }
            Decision::Refuse(r) => panic!("expected accept, got {r:?}"),
        }
    }

    #[test]
    fn refuses_each_documented_reason() {
        let policy = demo_policy();
        let state = AgentState::genesis(AGENT);
        let mut tx = good_tx(AGENT, 0);
        // Deadline.
        assert_eq!(verify_tx(&policy, &state, &tx, 10_000_001, 7).refusal_code(), Some(5));
        // Nonce mismatch.
        tx.nonce = 1;
        assert_eq!(verify_tx(&policy, &state, &tx, 0, 7).refusal_code(), Some(4));
        tx.nonce = 0;
        // Unknown router / token.
        tx.router = [0x99; 20];
        assert_eq!(verify_tx(&policy, &state, &tx, 0, 7).refusal_code(), Some(2));
        tx.router = [0x11; 20];
        tx.token_in = [0x99; 20];
        assert_eq!(verify_tx(&policy, &state, &tx, 0, 7).refusal_code(), Some(3));
        tx.token_in = [0xa0; 20];
        // Malformed: zero amount.
        let mut m = tx.clone();
        m.amount_in_raw = 0;
        assert_eq!(verify_tx(&policy, &state, &m, 0, 7).refusal_code(), Some(1));
        // Volume cap.
        tx.amount_in_raw = policy.max_insured_volume_per_block + 1;
        assert_eq!(verify_tx(&policy, &state, &tx, 0, 7).refusal_code(), Some(13));
        tx.amount_in_raw = 10u128.pow(18);
        // (C1) τ window: τ > τ_H.
        let mut w = tx.clone();
        w.tau_post = policy.tau_h_raw + 1;
        assert_eq!(verify_tx(&policy, &state, &w, 0, 7).refusal_code(), Some(6));
        // Range guard.
        let mut g = tx.clone();
        g.tau_post = -1;
        assert_eq!(verify_tx(&policy, &state, &g, 0, 7).refusal_code(), Some(8));
        // (C3) cone violation: ‖x‖² ≥ ε·τ² — x = (2.5, …), τ = 1: 6.25 > 4.
        let mut c = tx.clone();
        c.assets_post = [5 * SCALE / 2, 0, 0, 0, 0, 0, 0, 0];
        assert_eq!(verify_tx(&policy, &state, &c, 0, 7).refusal_code(), Some(9));
    }

    #[test]
    fn certified_trajectory_fills_window_then_refuses() {
        // The certified 16-state trajectory: every append passes the full
        // kernel check set (C1–C5), filling the whole per-epoch window.
        let policy = demo_policy();
        let mut state = AgentState::genesis(AGENT);
        for k in 0..CERT_TRAJECTORY.len() {
            let mut tx = good_tx(AGENT, k as u64);
            tx.assets_post = CERT_TRAJECTORY[k];
            tx.tau_post = CERT_TAUS[k];
            match verify_tx(&policy, &state, &tx, 0, 7) {
                Decision::Accept(cert) => {
                    apply_accept(&mut state, &tx, &cert).unwrap();
                }
                Decision::Refuse(r) => {
                    panic!("certified trajectory refused at step {k}: {r:?}")
                }
            }
        }
        // Window full: the next action is refused until the epoch settles.
        let mut tx = good_tx(AGENT, 16);
        tx.assets_post = CERT_TRAJECTORY[0];
        tx.tau_post = CERT_TAUS[15] + SCALE / 10;
        assert_eq!(verify_tx(&policy, &state, &tx, 0, 7).refusal_code(), Some(12));
    }

    #[test]
    fn slow_bleed_drift_out_of_the_cone_is_refused() {
        // The same window, but the candidate portfolio drifts far outside
        // the solvency cone: refused fail-closed (C3), never accepted.
        let policy = demo_policy();
        let mut state = AgentState::genesis(AGENT);
        for k in 0..(CERT_TRAJECTORY.len() - 1) {
            let mut tx = good_tx(AGENT, k as u64);
            tx.assets_post = CERT_TRAJECTORY[k];
            tx.tau_post = CERT_TAUS[k];
            match verify_tx(&policy, &state, &tx, 0, 7) {
                Decision::Accept(cert) => {
                    apply_accept(&mut state, &tx, &cert).unwrap();
                }
                Decision::Refuse(r) => panic!("setup refused at {k}: {r:?}"),
            }
        }
        // Slow bleed: each portfolio coordinate doubled — outside the cone.
        let mut tx = good_tx(AGENT, 15);
        tx.assets_post = CERT_TRAJECTORY[15].map(|x| x * 2);
        tx.tau_post = CERT_TAUS[15] + SCALE / 10;
        match verify_tx(&policy, &state, &tx, 0, 7) {
            Decision::Accept(_) => panic!("drift outside the cone must be refused"),
            Decision::Refuse(r) => assert!(
                r.code == 9 || r.code == 10 || r.code == 11,
                "unexpected refusal {r:?}"
            ),
        }
    }

    #[test]
    fn monotone_tau_required() {
        let policy = demo_policy();
        let mut state = AgentState::genesis(AGENT);
        let mut tx0 = good_tx(AGENT, 0);
        tx0.assets_post = CERT_TRAJECTORY[0];
        tx0.tau_post = CERT_TAUS[0];
        match verify_tx(&policy, &state, &tx0, 0, 7) {
            Decision::Accept(cert) => apply_accept(&mut state, &tx0, &cert).unwrap(),
            Decision::Refuse(r) => panic!("{r:?}"),
        }
        // Non-monotone exposure: τ goes backwards.
        let mut back = good_tx(AGENT, 1);
        back.assets_post = CERT_TRAJECTORY[1];
        back.tau_post = 0;
        assert_eq!(verify_tx(&policy, &state, &back, 0, 7).refusal_code(), Some(7));
    }

    #[test]
    fn verify_tx_never_panics_on_hostile_inputs() {
        let policy = demo_policy();
        let state = AgentState::genesis(AGENT);
        let hostile = [
            [i128::MAX, i128::MIN, 0, 0, 0, 0, 0, 0],
            [i128::MAX; 8],
            [0; 8],
        ];
        for assets in hostile {
            let tx = TxInput {
                agent_id: AGENT,
                nonce: 0,
                deadline: u64::MAX,
                kind: TxKind::Swap,
                router: [0x11; 20],
                token_in: [0xa0; 20],
                token_out: [0xb0; 20],
                amount_in_raw: u128::MAX,
                min_out_raw: 1,
                assets_post: assets,
                tau_post: i128::MAX,
                maturity: 0,
            };
            // Any outcome is fine as long as it is a structured decision.
            let _ = verify_tx(&policy, &state, &tx, 0, 7);
        }
    }

    /// Test helper: the refusal code of a decision, if any.
    trait RefusalCodeOf {
        fn refusal_code(&self) -> Option<u32>;
    }
    impl RefusalCodeOf for Decision {
        fn refusal_code(&self) -> Option<u32> {
            match self {
                Decision::Accept(_) => None,
                Decision::Refuse(r) => Some(r.code),
            }
        }
    }
}
