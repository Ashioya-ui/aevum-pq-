//! # vg-core — the formally-verified underwriter core
//!
//! VERIGROUND DeFi v0.1 (Machine Clearinghouse Edition). One Lean 4 → Rust
//! mathematical engine (`LorentzSieve` + `slackBps` + `agentStateRoot`)
//! powering four institutional DeFi primitives:
//!
//! 1. **Formally-verified prime brokerage** — undercollateralized
//!    intra-epoch credit lines bounded by the Lorentz solvency cone
//!    ([`kernel`], [`policy`]).
//! 2. **A2A dark pool & sub-block intent netting** — the netting math and
//!    batch digests ([`signer`], `vg-proxy/src/netting.rs`).
//! 3. **Cryptographic regulatory clearing** — the append-only Merkle audit
//!    ledger producing privacy-preserving `complianceRoot`s ([`attestation`]).
//! 4. **Agent-CDS & Lorentz slack derivatives** — parametric `slackBps`
//!    breach feeds for `AgentCDSMarket` ([`lorentz::slack_bps`]).
//!
//! Layer discipline (see `docs/lorentz_bridge_derivation.md`):
//! **Layer 1** is the pure `OrdField` algebra of `lean/SelfApproaching.lean`
//! + `lean/LorentzSieve.lean` + `lean/LorentzUnderwriter.lean` (zero
//! Mathlib, zero `sorry`); **Layer 2** is this crate: the checked-`i128`
//! fixed-point refinement with scale `S = 10^9`, conservative rounding
//! toward refusal, and `rust_accept(tx) ⇒ lean_ordfield_invariant(tx)`.
//!
//! Hot-path rules for [`kernel::verify_tx`]: zero heap allocation, zero
//! floats, checked arithmetic throughout, fail-closed refusals.

pub mod attestation;
pub mod geodesic;
pub mod kernel;
pub mod lorentz;
pub mod policy;
pub mod pq_wots;
pub mod seal;
pub mod signer;

pub use attestation::{
    compliance_leaf, keccak256, keccak256_2, merkle_root, verify_inclusion,
    DecisionKind, Ledger,
};
pub use kernel::{
    apply_accept, verify_tx, ActionCertificate, AgentState, Decision,
    ProofCarryingRefusal, RefusalCode, TxInput, TxKind,
};
pub use lorentz::{
    check_cone, check_halfspace, check_reduction, cone_slack, fee_bps,
    ip_lorentz_floor, max_leverage_bps, nsq_l_raw_min, slack_bps, state_hash,
    LState, MAX_ACTIONS, MAX_ASSETS, SCALE,
};
pub use policy::{Policy, PolicyError};
pub use pq_wots::{
    batch_pq_message, encode_proof_abi, seal_pq_message, verify_proof, PqError,
    PqProof, WotsKeystore, WOTS_LEN, WOTS_W, XMSS_HEIGHT, XMSS_LEAVES,
};
pub use seal::{
    centroid_of, map_direction, seal_digest, seal_epoch, separated, verify_seal,
    GeometricSeal, CAP_MAX, MAX_DOT, SEAL_DIM, SEAL_TRIES,
};
pub use signer::{
    batch_digest, batch_digest_with_domain, cert_digest, cert_digest_with_domain,
    domain_separator, eip712_type_hash, sign, NettedIntent, ACTION_CERT_TYPE, DOMAIN_NAME,
    DOMAIN_VERSION, NETTED_BATCH_TYPE,
};
