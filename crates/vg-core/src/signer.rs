//! # Signer — secp256k1 EIP-712 typed-data signatures
//!
//! Signs `ActionCertificate` and `NettedBatchCertificate` digests in
//! EIP-712 form over the domain
//! `VERIGROUND(string name, string version, uint256 chainId, address
//! verifyingContract)`, verified on-chain with OpenZeppelin
//! `ECDSA.recover`. Signatures are Ethereum-style 65-byte `(r ‖ s ‖ v)`,
//! `v ∈ {27, 28}`.
//!
//! Digest computation (`cert_digest`, `batch_digest`) is pure and
//! allocation-free, so the kernel can call it in the hot path; the ECDSA
//! signing itself is used off-chain by vg-proxy.

use crate::attestation::keccak256;
use secp256k1::{
    ecdsa::{RecoverableSignature, RecoveryId},
    Message, Secp256k1, SecretKey,
};

/// Domain name of the clearinghouse.
pub const DOMAIN_NAME: &str = "VERIGROUND";
/// Domain version (v0.2: the certificate type gained the signed
/// `volume` / `maturity` fields — old signatures are invalidated by
/// design).
pub const DOMAIN_VERSION: &str = "0.2";

/// EIP-712 type string of `ActionCertificate`. Field order is the ABI
/// encoding order of the struct hash below.
pub const ACTION_CERT_TYPE: &str = "ActionCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,uint32 refusalCode,int64 slackBps,int64 maxLeverageBps,address agentId,bytes32 prevStateHash,bytes32 nextStateHash,bytes32 complianceLeaf,uint256 volume,uint64 maturity)";

/// EIP-712 type string of `NettedBatchCertificate` (Category 2 A2A dark
/// pool netting).
pub const NETTED_BATCH_TYPE: &str = "NettedBatchCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,address agentA,address agentB,address tokenA,address tokenB,uint256 amountA,uint256 amountB,uint16 nettingFeeBps,bytes32 intentADigest,bytes32 intentBDigest,bytes32 stateRootA,bytes32 stateRootB)";

/// The EIP-712 domain separator:
/// `keccak256(abi.encode(typeHash, nameHash, versionHash, chainId,
/// verifyingContract))`.
pub fn domain_separator(chain_id: u64, verifying_contract: &[u8; 20]) -> [u8; 32] {
    // Exactly 5 words (160 bytes) — every byte is written; never leave
    // zero slack in the preimage (it would silently change the digest).
    let mut buf = [0u8; 160];
    buf[0..32].copy_from_slice(&keccak256(
        b"EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)",
    ));
    buf[32..64].copy_from_slice(&keccak256(DOMAIN_NAME.as_bytes()));
    buf[64..96].copy_from_slice(&keccak256(DOMAIN_VERSION.as_bytes()));
    buf[96 + 24..128].copy_from_slice(&chain_id.to_be_bytes());
    buf[128 + 12..160].copy_from_slice(verifying_contract);
    keccak256(&buf)
}

/// `keccak256` of an EIP-712 type string — the `typeHash` word of the
/// struct hash. Cached in `vg_core::policy::Policy` at compile time so
/// the hot path never re-hashes the constant type strings.
pub fn eip712_type_hash(type_string: &str) -> [u8; 32] {
    keccak256(type_string.as_bytes())
}

#[inline]
fn put_u256(buf: &mut [u8], at: usize, x: u64) {
    // Solidity `abi.encode` left-pads uint64 to 256 bits (right-aligned).
    buf[at..at + 24].copy_from_slice(&[0u8; 24]);
    buf[at + 24..at + 32].copy_from_slice(&x.to_be_bytes());
}

#[inline]
fn put_i256(buf: &mut [u8], at: usize, x: i64) {
    // Solidity `abi.encode` sign-extends int64 to 256 bits.
    let bytes = x.to_be_bytes();
    buf[at..at + 24].copy_from_slice(&[if x < 0 { 0xff } else { 0x00 }; 24]);
    buf[at + 24..at + 32].copy_from_slice(&bytes);
}

#[inline]
fn put_address(buf: &mut [u8], at: usize, a: &[u8; 20]) {
    buf[at + 12..at + 32].copy_from_slice(a);
}

/// The core EIP-712 digest of an `ActionCertificate` over a
/// **precomputed** domain separator and type hash (both cached in
/// `vg_core::policy::Policy`, pure functions of the policy —
/// byte-identical to the recomputing [`cert_digest`]). This is the
/// hot-path entry used by `verify_tx`: no constant re-hashing.
/// `keccak256(0x1901 ‖ domainSeparator ‖ structHash)` with
/// `structHash = keccak256(typeHash ‖ fields…)`. Pure, allocation-free.
#[allow(clippy::too_many_arguments)]
pub fn cert_digest_with_domain(
    domain: &[u8; 32],
    type_hash: &[u8; 32],
    signer_epoch: u32,
    nonce: u64,
    deadline: u64,
    refusal_code: u32,
    slack_bps: i64,
    max_leverage_bps: i64,
    agent_id: &[u8; 20],
    prev_state_hash: &[u8; 32],
    next_state_hash: &[u8; 32],
    compliance_leaf: &[u8; 32],
    volume: u128,
    maturity: u64,
) -> [u8; 32] {
    let mut buf = [0u8; 416]; // 13 words: typeHash + 12 fields
    buf[0..32].copy_from_slice(type_hash);
    // uint64 fields are left-aligned into their 32-byte slots.
    put_u256(&mut buf, 32, signer_epoch as u64);
    put_u256(&mut buf, 64, nonce);
    put_u256(&mut buf, 96, deadline);
    put_u256(&mut buf, 128, refusal_code as u64);
    put_i256(&mut buf, 160, slack_bps);
    put_i256(&mut buf, 192, max_leverage_bps);
    put_address(&mut buf, 224, agent_id);
    buf[256..288].copy_from_slice(prev_state_hash);
    buf[288..320].copy_from_slice(next_state_hash);
    buf[320..352].copy_from_slice(compliance_leaf);
    // volume: u128 right-aligned in its word (like amountA/amountB).
    buf[352 + 16..384].copy_from_slice(&volume.to_be_bytes());
    // maturity: u64 right-aligned in its word.
    put_u256(&mut buf, 384, maturity);
    let struct_hash = keccak256(&buf);
    let mut d = [0u8; 66];
    d[0] = 0x19;
    d[1] = 0x01;
    d[2..34].copy_from_slice(domain);
    d[34..66].copy_from_slice(&struct_hash);
    keccak256(&d)
}

/// The EIP-712 digest of an `ActionCertificate`:
/// `keccak256(0x1901 ‖ domainSeparator ‖ structHash)` with
/// `structHash = keccak256(typeHash ‖ fields…)`. Pure, allocation-free.
/// Recomputes the domain separator and type hash; hot-path callers use
/// [`cert_digest_with_domain`] with the `Policy`-cached values instead.
#[allow(clippy::too_many_arguments)]
pub fn cert_digest(
    chain_id: u64,
    verifying_contract: &[u8; 20],
    signer_epoch: u32,
    nonce: u64,
    deadline: u64,
    refusal_code: u32,
    slack_bps: i64,
    max_leverage_bps: i64,
    agent_id: &[u8; 20],
    prev_state_hash: &[u8; 32],
    next_state_hash: &[u8; 32],
    compliance_leaf: &[u8; 32],
    volume: u128,
    maturity: u64,
) -> [u8; 32] {
    cert_digest_with_domain(
        &domain_separator(chain_id, verifying_contract),
        &eip712_type_hash(ACTION_CERT_TYPE),
        signer_epoch,
        nonce,
        deadline,
        refusal_code,
        slack_bps,
        max_leverage_bps,
        agent_id,
        prev_state_hash,
        next_state_hash,
        compliance_leaf,
        volume,
        maturity,
    )
}

/// The matched intent pair of a netted batch (Category 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NettedIntent {
    /// Agent identity of side A.
    pub agent_a: [u8; 20],
    /// Agent identity of side B.
    pub agent_b: [u8; 20],
    /// Token A sells (agent A's input token).
    pub token_a: [u8; 20],
    /// Token B sells (agent B's input token — must equal A's output).
    pub token_b: [u8; 20],
    /// Raw amount side A delivers.
    pub amount_a: u128,
    /// Raw amount side B delivers.
    pub amount_b: u128,
    /// Internal netting spread captured by the protocol (12 bps).
    pub netting_fee_bps: u16,
    /// EIP-712 digest of side A's verified intent certificate.
    pub intent_a_digest: [u8; 32],
    /// EIP-712 digest of side B's verified intent certificate.
    pub intent_b_digest: [u8; 32],
    /// Agent A's `agentStateRoot` after its certified action.
    pub state_root_a: [u8; 32],
    /// Agent B's `agentStateRoot` after its certified action.
    pub state_root_b: [u8; 32],
}

/// The core EIP-712 digest of a `NettedBatchCertificate` over a
/// **precomputed** domain separator and type hash (cached in
/// `vg_core::policy::Policy`). Pure, allocation-free.
pub fn batch_digest_with_domain(
    domain: &[u8; 32],
    type_hash: &[u8; 32],
    signer_epoch: u32,
    nonce: u64,
    deadline: u64,
    batch: &NettedIntent,
) -> [u8; 32] {
    let mut buf = [0u8; 480]; // 15 words: typeHash + 14 fields
    buf[0..32].copy_from_slice(type_hash);
    put_u256(&mut buf, 32, signer_epoch as u64);
    put_u256(&mut buf, 64, nonce);
    put_u256(&mut buf, 96, deadline);
    put_address(&mut buf, 128, &batch.agent_a);
    put_address(&mut buf, 160, &batch.agent_b);
    put_address(&mut buf, 192, &batch.token_a);
    put_address(&mut buf, 224, &batch.token_b);
    buf[256 + 16..288].copy_from_slice(&batch.amount_a.to_be_bytes());
    buf[288 + 16..320].copy_from_slice(&batch.amount_b.to_be_bytes());
    put_u256(&mut buf, 320, batch.netting_fee_bps as u64);
    buf[352..384].copy_from_slice(&batch.intent_a_digest);
    buf[384..416].copy_from_slice(&batch.intent_b_digest);
    buf[416..448].copy_from_slice(&batch.state_root_a);
    buf[448..480].copy_from_slice(&batch.state_root_b);
    let struct_hash = keccak256(&buf);
    let mut d = [0u8; 66];
    d[0] = 0x19;
    d[1] = 0x01;
    d[2..34].copy_from_slice(domain);
    d[34..66].copy_from_slice(&struct_hash);
    keccak256(&d)
}

/// The EIP-712 digest of a `NettedBatchCertificate` (fields as in
/// [`NETTED_BATCH_TYPE`]). Pure, allocation-free.
pub fn batch_digest(
    chain_id: u64,
    verifying_contract: &[u8; 20],
    signer_epoch: u32,
    nonce: u64,
    deadline: u64,
    batch: &NettedIntent,
) -> [u8; 32] {
    batch_digest_with_domain(
        &domain_separator(chain_id, verifying_contract),
        &eip712_type_hash(NETTED_BATCH_TYPE),
        signer_epoch,
        nonce,
        deadline,
        batch,
    )
}

/// Sign a 32-byte digest with secp256k1, returning the Ethereum-style
/// 65-byte signature `(r ‖ s ‖ v)`, `v = 27 + recoveryId`.
pub fn sign(digest: &[u8; 32], secret: &SecretKey) -> [u8; 65] {
    let secp = Secp256k1::signing_only();
    let msg = Message::from_digest(*digest);
    let sig: RecoverableSignature = secp.sign_ecdsa_recoverable(&msg, secret);
    let (rec_id, bytes) = sig.serialize_compact();
    let mut out = [0u8; 65];
    out[..64].copy_from_slice(&bytes);
    out[64] = 27 + rec_id.to_i32() as u8;
    out
}

/// Recover the Ethereum address of a signature over a digest — the
/// off-chain mirror of OpenZeppelin `ECDSA.recover`.
pub fn recover_address(digest: &[u8; 32], sig: &[u8; 65]) -> Option<[u8; 20]> {
    if sig[64] != 27 && sig[64] != 28 {
        return None;
    }
    let rec_id = RecoveryId::from_i32(sig[64] as i32 - 27).ok()?;
    let rec_sig = RecoverableSignature::from_compact(&sig[..64], rec_id).ok()?;
    let secp = Secp256k1::verification_only();
    let msg = Message::from_digest(*digest);
    let pk = secp.recover_ecdsa(&msg, &rec_sig).ok()?;
    let uncompressed = pk.serialize_uncompressed();
    let h = keccak256(&uncompressed[1..]);
    let mut addr = [0u8; 20];
    addr.copy_from_slice(&h[12..]);
    Some(addr)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(b: u8) -> SecretKey {
        let mut raw = [0u8; 32];
        raw[0] = b;
        raw[31] = 1;
        SecretKey::from_slice(&raw).unwrap()
    }

    #[test]
    fn cert_digest_is_deterministic_and_domain_bound() {
        let d1 = cert_digest(
            84532,
            &[0x42; 20],
            7,
            3,
            1_000,
            0,
            8_000,
            40_000,
            &[0x43; 20],
            &[1; 32],
            &[2; 32],
            &[3; 32], 1_000_000, 0,
        );
        let d2 = cert_digest(
            84532,
            &[0x42; 20],
            7,
            3,
            1_000,
            0,
            8_000,
            40_000,
            &[0x43; 20],
            &[1; 32],
            &[2; 32],
            &[3; 32], 1_000_000, 0,
        );
        assert_eq!(d1, d2);
        // Different chain → different digest (domain binding).
        let d3 = cert_digest(
            1,
            &[0x42; 20],
            7,
            3,
            1_000,
            0,
            8_000,
            40_000,
            &[0x43; 20],
            &[1; 32],
            &[2; 32],
            &[3; 32], 1_000_000, 0,
        );
        assert_ne!(d1, d3);
        // Any field change flips the digest.
        let d4 = cert_digest(
            84532,
            &[0x42; 20],
            7,
            3,
            1_000,
            0,
            8_001,
            40_000,
            &[0x43; 20],
            &[1; 32],
            &[2; 32],
            &[3; 32], 1_000_000, 0,
        );
        assert_ne!(d1, d4);
    }

    #[test]
    fn sign_and_recover_roundtrip() {
        let sk = key(1);
        let digest = cert_digest(
            84532,
            &[0x42; 20],
            7,
            3,
            1_000,
            0,
            8_000,
            40_000,
            &[0x43; 20],
            &[1; 32],
            &[2; 32],
            &[3; 32], 1_000_000, 0,
        );
        let sig = sign(&digest, &sk);
        assert!(sig[64] == 27 || sig[64] == 28);
        let addr = recover_address(&digest, &sig).expect("recover");
        let pk = secp256k1::PublicKey::from_secret_key(&Secp256k1::new(), &sk);
        let uncompressed = pk.serialize_uncompressed();
        let h = keccak256(&uncompressed[1..]);
        let mut expected = [0u8; 20];
        expected.copy_from_slice(&h[12..]);
        assert_eq!(addr, expected);
        // Tampered digest does not recover the same address.
        let other = keccak256(b"other");
        assert_ne!(recover_address(&other, &sig), Some(addr));
        // Bad v byte rejected.
        let mut bad = sig;
        bad[64] = 5;
        assert!(recover_address(&digest, &bad).is_none());
    }

    #[test]
    fn batch_digest_is_deterministic() {
        let b = NettedIntent {
            agent_a: [0xaa; 20],
            agent_b: [0xbb; 20],
            token_a: [0xa0; 20],
            token_b: [0xb0; 20],
            amount_a: 10u128.pow(18),
            amount_b: 3_000 * 10u128.pow(18),
            netting_fee_bps: 12,
            intent_a_digest: [1; 32],
            intent_b_digest: [2; 32],
            state_root_a: [3; 32],
            state_root_b: [4; 32],
        };
        let d1 = batch_digest(84532, &[0x42; 20], 7, 1, 9_999, &b);
        let d2 = batch_digest(84532, &[0x42; 20], 7, 1, 9_999, &b);
        assert_eq!(d1, d2);
        let mut b2 = b;
        b2.netting_fee_bps = 13;
        assert_ne!(d1, batch_digest(84532, &[0x42; 20], 7, 1, 9_999, &b2));
    }

    #[test]
    fn with_domain_digests_match_recomputing_variants() {
        // The Policy-cached fast path must be byte-identical to the
        // recomputing digests (the cached domain separator and type
        // hashes are pure functions of the same inputs).
        let domain = domain_separator(84532, &[0x42; 20]);
        let type_hash = eip712_type_hash(ACTION_CERT_TYPE);
        assert_eq!(
            cert_digest_with_domain(
                &domain, &type_hash, 7, 3, 1_000, 0, 8_000, 40_000, &[0x43; 20], &[1; 32],
                &[2; 32], &[3; 32], 1_000_000, 0,
            ),
            cert_digest(
                84532, &[0x42; 20], 7, 3, 1_000, 0, 8_000, 40_000, &[0x43; 20], &[1; 32],
                &[2; 32], &[3; 32], 1_000_000, 0,
            )
        );
        let b = NettedIntent {
            agent_a: [0xaa; 20],
            agent_b: [0xbb; 20],
            token_a: [0xa0; 20],
            token_b: [0xb0; 20],
            amount_a: 10u128.pow(18),
            amount_b: 3_000 * 10u128.pow(18),
            netting_fee_bps: 12,
            intent_a_digest: [1; 32],
            intent_b_digest: [2; 32],
            state_root_a: [3; 32],
            state_root_b: [4; 32],
        };
        assert_eq!(
            batch_digest_with_domain(
                &domain,
                &eip712_type_hash(NETTED_BATCH_TYPE),
                7,
                1,
                9_999,
                &b
            ),
            batch_digest(84532, &[0x42; 20], 7, 1, 9_999, &b)
        );
    }

    #[test]
    fn keccak_helper_matches_two_step_update() {
        let a = [7u8; 33];
        let b = [9u8; 17];
        let mut joined = Vec::with_capacity(50);
        joined.extend_from_slice(&a);
        joined.extend_from_slice(&b);
        assert_eq!(crate::attestation::keccak256_2(&a, &b), keccak256(&joined));
    }
}
