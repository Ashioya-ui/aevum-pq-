//! # Category 2 — A2A dark pool & sub-block intent netting
//!
//! Off-chain matching of opposing verified agent swap intents, settled
//! atomically on-chain via `ParametricGuard.settleNettedBatch` with zero AMM
//! MEV. The buffer only ever holds **kernel-certified** intents (each passed
//! `verify_tx` with the full Lorentz check set, so every buffered intent was
//! inside the solvency cone at certification time); matching is a pure
//! function over the buffer, and a matched pair is emitted as a single
//! signed `NettedBatchCertificate` capturing the 12 bps internal netting
//! spread.
//!
//! This is proxy-side code: allocation is allowed here (the < 10 µs
//! `verify_tx` hot path lives in `vg-core`).

use std::collections::HashMap;
use vg_core::kernel::{verify_tx, ActionCertificate, AgentState, Decision, TxInput, TxKind};
use vg_core::policy::Policy;
use vg_core::signer::{batch_digest_with_domain, cert_digest_with_domain, sign, NettedIntent};

/// The internal netting spread captured by the protocol, in bps.
pub const NETTING_FEE_BPS: u16 = 12;

/// A kernel-certified swap intent buffered for netting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferedIntent {
    /// The agent's intent as submitted.
    pub tx: TxInput,
    /// The kernel acceptance certificate.
    pub cert: ActionCertificate,
}

/// The EIP-712 digest of an intent's certificate (bound to the same domain
/// as the batch, so `intentADigest` / `intentBDigest` in the batch refer to
/// the exact certified actions being netted).
pub fn intent_digest(policy: &Policy, cert: &ActionCertificate) -> [u8; 32] {
    cert_digest_with_domain(
        &policy.domain_separator,
        &policy.action_cert_type_hash,
        cert.signer_epoch,
        cert.nonce,
        cert.deadline,
        cert.refusal_code,
        cert.slack_bps,
        cert.max_leverage_bps,
        &cert.agent_id,
        &cert.prev_state_hash,
        &cert.next_state_hash,
        &cert.compliance_leaf,
        cert.volume,
        cert.maturity,
    )
}

/// The fee (raw token units) captured on a netted notional.
pub fn netting_fee(notional_raw: u128) -> u128 {
    notional_raw * NETTING_FEE_BPS as u128 / 10_000
}

/// A matched opposing pair, ready for batch settlement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchedPair {
    /// Side A (sells `token_in` of A, receives `token_in` of B).
    pub side_a: BufferedIntent,
    /// Side B (sells `token_in` of B, receives `token_in` of A).
    pub side_b: BufferedIntent,
    /// The netted batch intent fields (also the EIP-712 payload).
    pub batch: NettedIntent,
    /// The fee captured by the protocol (raw units, 12 bps of the matched
    /// notional).
    pub fee_raw: u128,
}

/// Outcome of an intent submission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubmitOutcome {
    /// Intent certified and buffered for netting.
    Certified(BufferedIntent),
    /// Fail-closed refusal (structured, machine-readable code).
    Refused(u32),
}

/// The sub-block intent buffer + matching engine.
pub struct NettingEngine {
    policy: Policy,
    buffer: Vec<BufferedIntent>,
    batch_nonce: u64,
}

impl NettingEngine {
    /// New engine over a compiled policy.
    pub fn new(policy: Policy) -> Self {
        NettingEngine { policy, buffer: Vec::new(), batch_nonce: 0 }
    }

    /// Restore an engine from a persisted snapshot (buffer + batch nonce).
    /// The buffer holds kernel-certified intents only; restoring them does
    /// NOT re-run `verify_tx` (they were certified when accepted) but keeps
    /// them matchable across process restarts.
    pub fn restore(policy: Policy, buffer: Vec<BufferedIntent>, batch_nonce: u64) -> Self {
        NettingEngine { policy, buffer, batch_nonce }
    }

    /// The buffered certified intents (snapshot for persistence).
    pub fn buffer_snapshot(&self) -> &[BufferedIntent] {
        &self.buffer
    }

    /// The compiled policy (shared with the RPC layer).
    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    /// Submit an intent: runs the full kernel verification (Lorentz cone,
    /// halfspaces, reduction, whitelists — fail-closed), and on acceptance
    /// buffers it for matching. The caller supplies the agent's tracked
    /// state; on certification the caller is expected to `apply_accept`.
    pub fn submit(
        &mut self,
        agent_state: &AgentState,
        tx: TxInput,
        now: u64,
        signer_epoch: u32,
    ) -> SubmitOutcome {
        match verify_tx(&self.policy, agent_state, &tx, now, signer_epoch) {
            Decision::Accept(cert) => {
                let buffered = BufferedIntent { tx: tx.clone(), cert };
                self.buffer.push(buffered.clone());
                SubmitOutcome::Certified(buffered)
            }
            Decision::Refuse(r) => SubmitOutcome::Refused(r.code),
        }
    }

    /// Try to match one opposing pair out of the buffer (first-match,
    /// deterministic order). Two intents oppose when each one's input token
    /// is the other's output token, and each side's input amount covers the
    /// other side's minimum output — the "prices cross" condition — so both
    /// `min_out` guarantees are satisfied by the internal cross. Returns
    /// `None` when no pair crosses.
    pub fn try_match(&mut self) -> Option<MatchedPair> {
        for i in 0..self.buffer.len() {
            for j in 0..self.buffer.len() {
                if i == j {
                    continue;
                }
                let a = &self.buffer[i];
                let b = &self.buffer[j];
                if a.tx.agent_id == b.tx.agent_id {
                    continue; // self-netting is meaningless
                }
                if a.tx.token_in != b.tx.token_out || a.tx.token_out != b.tx.token_in {
                    continue;
                }
                // Prices cross, FEE-INCLUSIVE (v0.2): each side's input
                // must cover the other side's minimum output even after
                // the 12 bps netting spread is deducted from the delivered
                // leg (B receives amountA - feeA, A receives amountB -
                // feeB on-chain — the off-chain match must guarantee both
                // `min_out`s under exactly that rounding).
                let notional = a.tx.amount_in_raw.min(b.tx.amount_in_raw);
                let fee = netting_fee(notional);
                // Solidity splits the total fee as (fee/2, total - fee/2).
                let fee_a = fee / 2;
                let fee_b = fee - fee_a;
                let delivered_a = a.tx.amount_in_raw.saturating_sub(fee_a);
                let delivered_b = b.tx.amount_in_raw.saturating_sub(fee_b);
                if delivered_a >= b.tx.min_out_raw && delivered_b >= a.tx.min_out_raw {
                    let batch = NettedIntent {
                        agent_a: a.tx.agent_id,
                        agent_b: b.tx.agent_id,
                        token_a: a.tx.token_in,
                        token_b: b.tx.token_in,
                        amount_a: a.tx.amount_in_raw,
                        amount_b: b.tx.amount_in_raw,
                        netting_fee_bps: NETTING_FEE_BPS,
                        intent_a_digest: intent_digest(&self.policy, &a.cert),
                        intent_b_digest: intent_digest(&self.policy, &b.cert),
                        state_root_a: a.cert.next_state_hash,
                        state_root_b: b.cert.next_state_hash,
                    };
                    // Remove both sides from the buffer (larger index first).
                    let hi = i.max(j);
                    let lo = i.min(j);
                    let side_b = self.buffer.remove(hi);
                    let side_a = self.buffer.remove(lo);
                    self.batch_nonce += 1;
                    return Some(MatchedPair { side_a, side_b, batch, fee_raw: fee });
                }
            }
        }
        None
    }

    /// The next batch nonce (for deterministic EIP-712 digests).
    pub fn next_batch_nonce(&self) -> u64 {
        self.batch_nonce
    }

    /// Buffered intent count (observability).
    pub fn buffered(&self) -> usize {
        self.buffer.len()
    }

    /// Sign a matched batch: returns the EIP-712 digest and the 65-byte
    /// secp256k1 signature for `ParametricGuard.settleNettedBatch`.
    pub fn sign_batch(
        &self,
        matched: &MatchedPair,
        deadline: u64,
        signer_epoch: u32,
        secret: &secp256k1::SecretKey,
    ) -> ([u8; 32], [u8; 65]) {
        let nonce = self.batch_nonce.max(1);
        let digest = batch_digest_with_domain(
            &self.policy.domain_separator,
            &self.policy.netted_batch_type_hash,
            signer_epoch,
            nonce,
            deadline,
            &matched.batch,
        );
        let sig = sign(&digest, secret);
        (digest, sig)
    }
}

/// Per-agent registry mapping for the proxy (states + compliance ledgers).
#[derive(Default)]
pub struct AgentRegistry {
    /// Tracked agent states (trajectory window + state-root chain).
    pub states: HashMap<[u8; 20], AgentState>,
}

impl AgentRegistry {
    /// The tracked state of an agent, creating the genesis state on first
    /// contact.
    pub fn state(&mut self, agent: [u8; 20]) -> &mut AgentState {
        self.states.entry(agent).or_insert_with(|| AgentState::genesis(agent))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vg_core::kernel::apply_accept;
    use vg_core::lorentz::SCALE;
    use vg_core::policy::Policy;

    const AGENT_A: [u8; 20] = [0xaa; 20];
    const AGENT_B: [u8; 20] = [0xbb; 20];
    const WETH: [u8; 20] = [0xa0; 20];
    const USDC: [u8; 20] = [0xb0; 20];
    const ROUTER: [u8; 20] = [0x11; 20];

    fn policy() -> Policy {
        Policy::compile(
            84532,
            [0x42; 20],
            4 * SCALE,
            5 * SCALE,
            &[ROUTER],
            &[WETH, USDC],
            16,
            1_000_000 * 10u128.pow(18),
            10_000 * 10u128.pow(18),
            50_000 * 10u128.pow(18),
        )
        .unwrap()
    }

    fn intent(agent: [u8; 20], nonce: u64, tin: [u8; 20], tout: [u8; 20]) -> TxInput {
        TxInput {
            agent_id: agent,
            nonce,
            deadline: 1_000_000,
            kind: TxKind::Swap,
            router: ROUTER,
            token_in: tin,
            token_out: tout,
            amount_in_raw: 10 * 10u128.pow(18),
            min_out_raw: 9 * 10u128.pow(18),
            assets_post: [SCALE / 2, 0, 0, 0, 0, 0, 0, 0],
            tau_post: SCALE,
            maturity: 0,
        }
    }

    #[test]
    fn opposing_intents_net_with_12bps_spread() {
        let mut engine = NettingEngine::new(policy());
        let mut registry = AgentRegistry::default();

        // Agent A: WETH -> USDC.
        let txa = intent(AGENT_A, 0, WETH, USDC);
        match engine.submit(registry.state(AGENT_A), txa.clone(), 0, 7) {
            SubmitOutcome::Certified(buf) => {
                let mut st = AgentState::genesis(AGENT_A);
                apply_accept(&mut st, &txa, &buf.cert).unwrap();
                registry.states.insert(AGENT_A, st);
            }
            SubmitOutcome::Refused(c) => panic!("A refused: {c}"),
        }
        // No match yet — buffer holds one side only.
        assert!(engine.try_match().is_none());

        // Agent B: USDC -> WETH (opposing).
        let txb = intent(AGENT_B, 0, USDC, WETH);
        match engine.submit(registry.state(AGENT_B), txb.clone(), 0, 7) {
            SubmitOutcome::Certified(buf) => {
                let mut st = AgentState::genesis(AGENT_B);
                apply_accept(&mut st, &txb, &buf.cert).unwrap();
                registry.states.insert(AGENT_B, st);
            }
            SubmitOutcome::Refused(c) => panic!("B refused: {c}"),
        }

        let matched = engine.try_match().expect("opposing intents must match");
        assert_eq!(matched.batch.agent_a, AGENT_A);
        assert_eq!(matched.batch.agent_b, AGENT_B);
        assert_eq!(matched.batch.token_a, WETH);
        assert_eq!(matched.batch.token_b, USDC);
        assert_eq!(matched.batch.netting_fee_bps, 12);
        // 12 bps of the matched notional (10e18).
        assert_eq!(matched.fee_raw, 10 * 10u128.pow(18) * 12 / 10_000);
        // Buffer drained of the matched pair.
        assert_eq!(engine.buffered(), 0);
        // No further match.
        assert!(engine.try_match().is_none());

        // The batch signature recovers the underwriter address.
        let secret = dev_key();
        let (digest, sig) = engine.sign_batch(&matched, 1_000_000, 7, &secret);
        let addr = vg_core::signer::recover_address(&digest, &sig).unwrap();
        let pk = secp256k1::PublicKey::from_secret_key(&secp256k1::Secp256k1::new(), &secret);
        let h = vg_core::attestation::keccak256(&pk.serialize_uncompressed()[1..]);
        let mut expect = [0u8; 20];
        expect.copy_from_slice(&h[12..]);
        assert_eq!(addr, expect);
    }

    #[test]
    fn non_crossing_or_same_direction_intents_do_not_match() {
        // Same direction: two WETH -> USDC intents can never oppose.
        {
            let mut engine = NettingEngine::new(policy());
            let mut registry = AgentRegistry::default();
            for (agent, nonce) in [(AGENT_A, 0u64), (AGENT_B, 0u64)] {
                let tx = intent(agent, nonce, WETH, USDC);
                match engine.submit(registry.state(agent), tx, 0, 7) {
                    SubmitOutcome::Certified(_) => {}
                    SubmitOutcome::Refused(c) => panic!("refused {c}"),
                }
            }
            assert_eq!(engine.buffered(), 2);
            assert!(engine.try_match().is_none());
        }
        // Prices do not cross: A demands more than B offers. (Isolated
        // buffer — a leftover plain WETH -> USDC intent with min_out 9e18
        // would legitimately cross B's cheap side below.)
        {
            let mut engine = NettingEngine::new(policy());
            let mut registry = AgentRegistry::default();
            let mut expensive = intent(AGENT_A, 0, WETH, USDC);
            expensive.min_out_raw = 100 * 10u128.pow(18);
            match engine.submit(registry.state(AGENT_A), expensive, 0, 7) {
                SubmitOutcome::Certified(_) => {}
                SubmitOutcome::Refused(c) => panic!("refused {c}"),
            }
            let mut cheap = intent(AGENT_B, 0, USDC, WETH);
            cheap.amount_in_raw = 10 * 10u128.pow(18);
            cheap.min_out_raw = 9 * 10u128.pow(18);
            match engine.submit(registry.state(AGENT_B), cheap, 0, 7) {
                SubmitOutcome::Certified(_) => {}
                SubmitOutcome::Refused(c) => panic!("refused {c}"),
            }
            // expensive-vs-cheap crosses only if cheap covers expensive's
            // demand — it does not (10e18 in < 100e18 demanded).
            assert!(engine.try_match().is_none());
        }
    }

    #[test]
    fn refused_intents_never_enter_the_buffer() {
        let mut engine = NettingEngine::new(policy());
        let mut registry = AgentRegistry::default();
        // Cone violation: portfolio far outside the cone.
        let mut bad = intent(AGENT_A, 0, WETH, USDC);
        bad.assets_post = [5 * SCALE, 0, 0, 0, 0, 0, 0, 0];
        match engine.submit(registry.state(AGENT_A), bad, 0, 7) {
            SubmitOutcome::Refused(9) => {} // ConeViolation
            other => panic!("expected cone refusal, got {other:?}"),
        }
        assert_eq!(engine.buffered(), 0);
    }

    #[test]
    fn crossing_is_fee_inclusive() {
        // v0.2 regression (min_out under the 12 bps spread): B's input
        // exactly covers A's min_out BEFORE the fee but not after — the
        // pair must NOT match (A would receive less than it demanded).
        let mut engine = NettingEngine::new(policy());
        let mut registry = AgentRegistry::default();
        // A: 10e18 in, demands 10e18 out (min_out = amount of B).
        let mut a = intent(AGENT_A, 0, WETH, USDC);
        a.min_out_raw = 10 * 10u128.pow(18);
        // B: 10e18 in, demands 9e18 out.
        let mut b = intent(AGENT_B, 0, USDC, WETH);
        b.min_out_raw = 9 * 10u128.pow(18);
        for (agent, tx) in [(AGENT_A, a), (AGENT_B, b)] {
            match engine.submit(registry.state(agent), tx, 0, 7) {
                SubmitOutcome::Certified(_) => {}
                SubmitOutcome::Refused(c) => panic!("refused {c}"),
            }
        }
        // Raw crossing: b.amount_in (10e18) >= a.min_out (10e18) ✓ — but
        // A receives amountB - feeB = 10e18 - 12e14 < 10e18. Fee-inclusive
        // matching must refuse this pair.
        assert!(engine.try_match().is_none(), "fee-inclusive crossing required");
    }

    /// A tUSD8-sized intent (8-decimal raw units: `0.05` = 5e6 …
    /// `1.00` = 1e8) — the audited raw-unit math must stay exact.
    fn tusd8_intent(
        agent: [u8; 20],
        nonce: u64,
        tin: [u8; 20],
        tout: [u8; 20],
        amount: u128,
        min_out: u128,
    ) -> TxInput {
        TxInput {
            agent_id: agent,
            nonce,
            deadline: 1_000_000,
            kind: TxKind::Swap,
            router: ROUTER,
            token_in: tin,
            token_out: tout,
            amount_in_raw: amount,
            min_out_raw: min_out,
            assets_post: [SCALE / 2, 0, 0, 0, 0, 0, 0, 0],
            tau_post: SCALE,
            maturity: 0,
        }
    }

    #[test]
    fn tusd8_eight_decimal_crossing_is_exact() {
        // 0.05 / 0.10 / 0.25 / 1.00 tUSD8 (raw 8-decimal units): the
        // 12 bps fee is non-zero on every leg, the fee split matches the
        // on-chain `(fee/2, fee − fee/2)` rounding, and crossing is
        // fee-inclusive exactly (min_out at delivered matches; min_out
        // at the raw amount refuses).
        for amount in [5_000_000u128, 10_000_000, 25_000_000, 100_000_000] {
            let fee = netting_fee(amount.min(amount));
            assert!(fee > 0, "the fee must be non-zero at 8 decimals ({amount})");
            let fee_a = fee / 2;
            let fee_b = fee - fee_a;
            let delivered = amount - fee_b; // what each side receives

            // Matching case: min_out sits exactly at the delivered leg.
            let mut engine = NettingEngine::new(policy());
            let mut registry = AgentRegistry::default();
            let a = tusd8_intent(AGENT_A, 0, WETH, USDC, amount, delivered);
            let b = tusd8_intent(AGENT_B, 0, USDC, WETH, amount, delivered);
            for (agent, tx) in [(AGENT_A, a), (AGENT_B, b)] {
                match engine.submit(registry.state(agent), tx, 0, 7) {
                    SubmitOutcome::Certified(_) => {}
                    SubmitOutcome::Refused(c) => panic!("refused {c} at amount {amount}"),
                }
            }
            let m = engine.try_match().expect("the tUSD8 pair must cross");
            assert_eq!(m.fee_raw, fee);
            assert_eq!(m.batch.amount_a, amount);
            assert_eq!(m.batch.amount_b, amount);

            // Refusing case: demanding the full amount back cannot cross
            // after the fee (fee-inclusive, zero slippage theater).
            let mut engine = NettingEngine::new(policy());
            let mut registry = AgentRegistry::default();
            let a = tusd8_intent(AGENT_A, 0, WETH, USDC, amount, amount);
            let b = tusd8_intent(AGENT_B, 0, USDC, WETH, amount, amount);
            for (agent, tx) in [(AGENT_A, a), (AGENT_B, b)] {
                match engine.submit(registry.state(agent), tx, 0, 7) {
                    SubmitOutcome::Certified(_) => {}
                    SubmitOutcome::Refused(c) => panic!("refused {c}"),
                }
            }
            assert!(
                engine.try_match().is_none(),
                "min_out = amount must not cross fee-inclusively ({amount})"
            );
        }
    }

    #[test]
    fn tusd8_royalty_carve_out_leaves_crossing_untouched() {
        // AUD-19 exactness: the Topological Royalty is carved OUT of the
        // fee legs on-chain (25% of the fee, floored at 1 raw unit) —
        // the off-chain fee-inclusive crossing, the matched pair, and
        // the agents' delivered amounts are IDENTICAL with or without
        // the royalty; the royalty never exceeds a fee leg.
        for amount in [5_000_000u128, 16_667, 100_000_000] {
            let fee = netting_fee(amount);
            let fee_a = fee / 2;
            let fee_b = fee - fee_a;
            let delivered = amount - fee_b;
            // The on-chain split math (ParametricGuard._royaltyOf):
            let royalty_of = |leg: u128| -> u128 {
                if leg == 0 {
                    0
                } else {
                    let r = leg * 2_500 / 10_000;
                    if r == 0 { 1 } else { r }
                }
            };
            let (ra, rb) = (royalty_of(fee_a), royalty_of(fee_b));
            assert!(ra <= fee_a && rb <= fee_b, "royalty never exceeds its fee leg");
            assert!(ra + rb > 0, "a non-zero fee pays a non-zero royalty");
            // Treasury/LP + royalty == the full fee legs (nothing on top).
            assert_eq!((fee_a - ra) + ra + (fee_b - rb) + rb, fee);

            let mut engine = NettingEngine::new(policy());
            let mut registry = AgentRegistry::default();
            let a = tusd8_intent(AGENT_A, 0, WETH, USDC, amount, delivered);
            let b = tusd8_intent(AGENT_B, 0, USDC, WETH, amount, delivered);
            for (agent, tx) in [(AGENT_A, a), (AGENT_B, b)] {
                match engine.submit(registry.state(agent), tx, 0, 7) {
                    SubmitOutcome::Certified(_) => {}
                    SubmitOutcome::Refused(c) => panic!("refused {c}"),
                }
            }
            let m = engine.try_match().expect("crossing unchanged by the carve");
            // Delivered amounts are IDENTICAL to the no-royalty case: the
            // crossing math has no royalty term (the carve is fee-side
            // only), and the pair still crosses at the same min_outs.
            assert_eq!(m.fee_raw, fee, "the total user spread stays 12 bps");
        }
    }

    fn dev_key() -> secp256k1::SecretKey {
        let raw = vg_core::attestation::keccak256(b"VERIGROUND-DEV-SIGNER");
        secp256k1::SecretKey::from_slice(&raw).unwrap()
    }
}
