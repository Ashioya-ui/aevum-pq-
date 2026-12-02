//! # Policy — the compiled acceptance policy
//!
//! A [`Policy`] is **compiled once** (the only place in `vg-core` where heap
//! allocation is allowed) and then treated as immutable: every hot-path
//! check in [`crate::kernel`] reads it by reference and performs zero heap
//! allocation. The policy carries the whitelists (routers / tokens), the
//! Lorentz parameters `ε` and `τ_H` (fixed-point raw, scale `S = 10^9`), the
//! exposure-window guards of `docs/lorentz_bridge_derivation.md` §3.1, and
//! the risk caps mirrored on-chain in `ParametricGuard`.
//!
//! Whitelists are stored in fixed-size arrays (`lookup` is a linear scan
//! over ≤ 8 routers / ≤ 16 tokens — no allocation, no hashing, constant
//! memory), matching the zero-allocation hot-path rule.

use crate::lorentz::{EPS_RAW_MAX, RAW_COORD_MAX, SLACK_MIN};

/// Maximum whitelisted routers.
pub const MAX_ROUTERS: usize = 8;
/// Maximum whitelisted tokens.
pub const MAX_TOKENS: usize = 16;

/// Policy compilation errors (fail-closed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PolicyError {
    /// A whitelisted list exceeds the fixed capacity.
    TooManyEntries,
    /// The Lorentz coupling ε is outside `1 ≤ raw ≤ 2^34`.
    EpsilonOutOfRange,
    /// The horizon τ_H is outside `0 < raw ≤ 2^60`.
    TauHOutOfRange,
    /// A volume cap is zero or unreasonably large.
    CapOutOfRange,
}

/// The compiled acceptance policy (immutable after compilation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Policy {
    /// EIP-712 chain id (`chainId`).
    pub chain_id: u64,
    /// EIP-712 verifying contract (`verifyingContract`) — `ParametricGuard`.
    pub verifying_contract: [u8; 20],
    /// Lorentz coupling `ε` (fixed-point raw, `1 ≤ raw ≤ 2^34`).
    pub eps_raw: i128,
    /// Exposure horizon `τ_H` (fixed-point raw, `0 < raw ≤ 2^60`).
    pub tau_h_raw: i128,
    /// Minimum cone slack `Δ_min` in raw units (≥ `SLACK_MIN`).
    pub slack_min_raw: i128,
    /// Per-agent per-epoch action cap (window size, ≤ `MAX_ACTIONS`).
    pub max_actions_per_epoch: u8,
    /// Whitelisted routers (zero-padded fixed array + live count).
    pub routers: [[u8; 20]; MAX_ROUTERS],
    /// Number of live router entries.
    pub router_count: u8,
    /// Whitelisted tokens (zero-padded fixed array + live count).
    pub tokens: [[u8; 20]; MAX_TOKENS],
    /// Number of live token entries.
    pub token_count: u8,
    /// `maxInsuredVolumePerBlock` (raw token units).
    pub max_insured_volume_per_block: u128,
    /// `maxPayoutPerTx` — 1% of TVL (raw token units).
    pub max_payout_per_tx: u128,
    /// `rollingWindowCap` — 5% of TVL per rolling window (raw token units).
    pub rolling_window_cap: u128,
    /// EIP-712 domain separator over `(chainId, verifyingContract)`
    /// (cached at compile time — a pure function of the policy, so the
    /// hot-path digest computation reads it instead of re-hashing the
    /// domain pieces; byte-identical to
    /// `signer::domain_separator(chain_id, verifying_contract)`).
    pub domain_separator: [u8; 32],
    /// `keccak256` of the `ActionCertificate` EIP-712 type string (cached).
    pub action_cert_type_hash: [u8; 32],
    /// `keccak256` of the `NettedBatchCertificate` EIP-712 type string
    /// (cached).
    pub netted_batch_type_hash: [u8; 32],
}

impl Policy {
    /// Compile a policy from raw ingredients. Validates every guard from
    /// §3.1 of the derivation (fail-closed at compile time, so the hot path
    /// can trust them).
    pub fn compile(
        chain_id: u64,
        verifying_contract: [u8; 20],
        eps_raw: i128,
        tau_h_raw: i128,
        routers: &[[u8; 20]],
        tokens: &[[u8; 20]],
        max_actions_per_epoch: u8,
        max_insured_volume_per_block: u128,
        max_payout_per_tx: u128,
        rolling_window_cap: u128,
    ) -> Result<Policy, PolicyError> {
        if routers.len() > MAX_ROUTERS || tokens.len() > MAX_TOKENS {
            return Err(PolicyError::TooManyEntries);
        }
        if !(1..=EPS_RAW_MAX).contains(&eps_raw) {
            return Err(PolicyError::EpsilonOutOfRange);
        }
        if !(1..=RAW_COORD_MAX).contains(&tau_h_raw) {
            return Err(PolicyError::TauHOutOfRange);
        }
        if max_actions_per_epoch as usize > crate::lorentz::MAX_ACTIONS
            || max_actions_per_epoch == 0
        {
            return Err(PolicyError::CapOutOfRange);
        }
        if max_insured_volume_per_block == 0
            || max_payout_per_tx == 0
            || rolling_window_cap == 0
            || max_payout_per_tx > max_insured_volume_per_block
            || rolling_window_cap > max_insured_volume_per_block
        {
            return Err(PolicyError::CapOutOfRange);
        }
        let mut r = [[0u8; 20]; MAX_ROUTERS];
        for (i, x) in routers.iter().enumerate() {
            r[i] = *x;
        }
        let mut t = [[0u8; 20]; MAX_TOKENS];
        for (i, x) in tokens.iter().enumerate() {
            t[i] = *x;
        }
        Ok(Policy {
            chain_id,
            verifying_contract,
            eps_raw,
            tau_h_raw,
            slack_min_raw: SLACK_MIN,
            max_actions_per_epoch,
            routers: r,
            router_count: routers.len() as u8,
            tokens: t,
            token_count: tokens.len() as u8,
            max_insured_volume_per_block,
            max_payout_per_tx,
            rolling_window_cap,
            domain_separator: crate::signer::domain_separator(chain_id, &verifying_contract),
            action_cert_type_hash: crate::signer::eip712_type_hash(crate::signer::ACTION_CERT_TYPE),
            netted_batch_type_hash: crate::signer::eip712_type_hash(
                crate::signer::NETTED_BATCH_TYPE,
            ),
        })
    }

    /// Whitelist lookup — zero-allocation linear scan.
    #[inline]
    pub fn router_allowed(&self, router: &[u8; 20]) -> bool {
        self.routers.iter().take(self.router_count as usize).any(|r| r == router)
    }

    /// Whitelist lookup — zero-allocation linear scan.
    #[inline]
    pub fn token_allowed(&self, token: &[u8; 20]) -> bool {
        self.tokens.iter().take(self.token_count as usize).any(|t| t == token)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn demo_policy() -> Policy {
        Policy::compile(
            84532,
            [0x42; 20],
            4 * crate::lorentz::SCALE,  // ε = 4
            5 * crate::lorentz::SCALE,  // τ_H = 5
            &[[0x11; 20], [0x22; 20]],
            &[[0xa0; 20], [0xb0; 20]],
            16,
            1_000_000_000_000_000_000,
            10_000_000_000_000_000,
            50_000_000_000_000_000,
        )
        .unwrap()
    }

    #[test]
    fn compile_validates_guards() {
        let p = demo_policy();
        assert!(p.router_allowed(&[0x11; 20]));
        assert!(p.token_allowed(&[0xb0; 20]));
        assert!(!p.router_allowed(&[0x99; 20]));
        assert!(!p.token_allowed(&[0x99; 20]));
        // Cached EIP-712 values match the recomputing definitions.
        assert_eq!(
            p.domain_separator,
            crate::signer::domain_separator(p.chain_id, &p.verifying_contract)
        );
        assert_eq!(
            p.action_cert_type_hash,
            crate::signer::eip712_type_hash(crate::signer::ACTION_CERT_TYPE)
        );
        assert_eq!(
            p.netted_batch_type_hash,
            crate::signer::eip712_type_hash(crate::signer::NETTED_BATCH_TYPE)
        );
        // ε out of range.
        assert_eq!(
            Policy::compile(1, [0; 20], 0, SCALE_TEST, &[], &[], 16, 1, 1, 1),
            Err(PolicyError::EpsilonOutOfRange)
        );
        assert_eq!(
            Policy::compile(1, [0; 20], EPS_RAW_MAX + 1, SCALE_TEST, &[], &[], 16, 1, 1, 1),
            Err(PolicyError::EpsilonOutOfRange)
        );
        // τ_H out of range.
        assert_eq!(
            Policy::compile(1, [0; 20], SCALE_TEST, 0, &[], &[], 16, 1, 1, 1),
            Err(PolicyError::TauHOutOfRange)
        );
        // Too many entries.
        let many: Vec<[u8; 20]> = (0..9).map(|i| [i; 20]).collect();
        assert_eq!(
            Policy::compile(1, [0; 20], SCALE_TEST, SCALE_TEST, &many, &[], 16, 1, 1, 1),
            Err(PolicyError::TooManyEntries)
        );
        // Zero caps refused.
        assert_eq!(
            Policy::compile(1, [0; 20], SCALE_TEST, SCALE_TEST, &[], &[], 16, 0, 1, 1),
            Err(PolicyError::CapOutOfRange)
        );
        // Action cap must be positive and ≤ MAX_ACTIONS.
        assert_eq!(
            Policy::compile(1, [0; 20], SCALE_TEST, SCALE_TEST, &[], &[], 0, 1, 1, 1),
            Err(PolicyError::CapOutOfRange)
        );
    }

    const SCALE_TEST: i128 = crate::lorentz::SCALE;

    #[test]
    fn fee_and_leverage_curves_match_derivation() {
        use crate::lorentz::{fee_bps, max_leverage_bps};
        assert_eq!(fee_bps(10_000), 5);
        assert_eq!(fee_bps(0), 25);
        assert_eq!(max_leverage_bps(10_000), 50_000);
        assert_eq!(max_leverage_bps(0), 10_000);
        assert_eq!(max_leverage_bps(5_000), 20_000);
    }
}
