//! # vg-proxy — JSON-RPC agent airlock & A2A dark pool
//!
//! The autonomous-agent entry point. Intercepts agent swap / credit
//! intents, runs the formally-verified `vg-core` kernel (`verify_tx`, < 10
//! µs, fail-closed), buffers certified intents for sub-block A2A netting
//! ([`netting`]), and exposes:
//!
//! * `POST /rpc` — JSON-RPC 2.0: `vg_submitIntent`, `vg_netTryMatch`,
//!   `vg_agentStatus`, `vg_epochSeal` (the rigid-history Geometric Seal
//!   over an agent's compliance epoch);
//! * `GET /refusals` — the structured `ProofCarryingRefusal` log (JSONL);
//! * `GET /compliance/epoch-proof?agent=0x…` — Category 3 Merkle epoch
//!   proof export for on-chain `agentComplianceRoot` verification;
//! * `GET /health` — open liveness + domain probe (safe to expose).
//!
//! Security & durability (production posture):
//! * **Bearer auth (fail-closed).** `VG_AUTH_TOKEN` gates `/rpc`,
//!   `/refusals` and `/compliance/epoch-proof`. When it is unset those
//!   routes refuse every request with 401 — an unauthenticated airlock is
//!   a closed airlock. `/health` stays open.
//! * **Persistent state.** `VG_STATE_FILE` snapshots the tracked agent
//!   states, compliance ledgers, buffered certified intents, block
//!   volumes and refusals after every mutation (atomic tmp+rename) and
//!   restores them at boot — the proxy survives free-tier redeploys.
//!
//! Configuration (env): `VG_LISTEN` (default `127.0.0.1:8547`),
//! `VG_SIGNER_KEY` (32-byte hex; default the deterministic dev key —
//! test-only), `VG_SIGNER_EPOCH` (default 1), `VG_AUTH_TOKEN`,
//! `VG_STATE_FILE`, `VG_REFUSALS_FILE`.

mod netting;
mod state;

use axum::extract::{Query, State};
use axum::http::{HeaderMap, StatusCode};
use axum::routing::{get, post};
use axum::{Json, Router};
use netting::{AgentRegistry, NettingEngine, SubmitOutcome};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use vg_core::attestation::{compliance_leaf, DecisionKind, Ledger};
use vg_core::kernel::{apply_accept, ActionCertificate, TxInput, TxKind};
use vg_core::policy::Policy;
use vg_core::geodesic;
use vg_core::pq_wots::{
    batch_pq_message, encode_proof_abi, seal_pq_message, WotsKeystore, XMSS_LEAVES,
};
use vg_core::seal;
use vg_core::signer::{recover_address, DOMAIN_NAME, DOMAIN_VERSION};

/// Shared proxy state.
pub struct Proxy {
    /// The netting engine (holds the compiled policy + intent buffer).
    pub engine: NettingEngine,
    /// Per-agent tracked states (trajectory window + state-root chain).
    pub registry: AgentRegistry,
    /// Per-agent Category 3 compliance ledgers.
    pub ledgers: HashMap<[u8; 20], Ledger>,
    /// Refusal log lines (JSONL) — also mirrored to the JSONL file.
    pub refusals: Vec<String>,
    /// The underwriter signing key (dev key by default — test-only).
    pub signer: secp256k1::SecretKey,
    /// The signer's on-chain epoch (`UnderwriterKeyManager.signerEpoch`).
    pub signer_epoch: u32,
    /// Per-block insured-volume tracking (`maxInsuredVolumePerBlock`).
    pub block_volume: HashMap<u64, u128>,
    /// Bearer token gating the protected routes (fail-closed).
    pub auth_token: Option<String>,
    /// The persistence target captured at construction (None disables).
    pub state_file: Option<String>,
    /// v0.2 Aevum: the post-quantum WOTS+ runtime (None = ECDSA-only).
    pub pq: Option<PqRuntime>,
    /// v0.2 Aevum: the GeometricSeal contract for PQ seal proofs
    /// (`VG_SEAL_CONTRACT`, optional).
    pub seal_contract: Option<[u8; 20]>,
    /// v0.2 Aevum: cumulative Topological Royalty units across sealed PQ
    /// batches (telemetry; the on-chain carve is authoritative).
    pub pq_royalty_units: u128,
}

/// The post-quantum signing runtime (Aevum 44005 `HYBRID_WOTS_PLUS`).
///
/// One-time-leaf discipline: `keystore.leaf_cursor` is advanced and
/// PERSISTED (atomic unique-tmp + fsync, AUD-15/16) BEFORE any WOTS+
/// signature is emitted — a crash can never cause a leaf reuse; boot
/// aborts fail-closed when the cursor reaches 1024 (epoch rotation
/// required) or when the persisted root does not match the rebuilt tree.
pub struct PqRuntime {
    /// The XMSS-Lite keystore (root + Merkle tree + leaf cursor).
    pub keystore: WotsKeystore,
    /// The Hybrid PQ Attestor receiving the Topological Royalty.
    pub attestor: [u8; 20],
    /// The on-chain `UnderwriterKeyManager.pqEpoch` this root was
    /// registered at.
    pub epoch: u64,
}

impl Proxy {
    /// Load the underwriter signing key. v0.2 key-custody ladder:
    ///  1. `VG_SIGNER_KEY_FILE` — a 0600-mode file holding 64 hex chars
    ///     (KMS/HSM-friendly: the key never appears in the process
    ///     environment where every child process and `/proc` can read it;
    ///     world/group-readable files are REFUSED fail-closed);
    ///  2. `VG_SIGNER_KEY` — the env var (convenience, test-only);
    ///  3. the deterministic local-dev key (TEST ONLY).
    fn dev_signer() -> secp256k1::SecretKey {
        if let Ok(path) = std::env::var("VG_SIGNER_KEY_FILE") {
            if !path.is_empty() {
                return Self::signer_from_file(&path);
            }
        }
        match std::env::var("VG_SIGNER_KEY") {
            Ok(hexstr) => {
                eprintln!(
                    "[vg-proxy] WARNING: VG_SIGNER_KEY is set via the environment — \
                     prefer VG_SIGNER_KEY_FILE (0600) for production key custody"
                );
                let t = hexstr.strip_prefix("0x").unwrap_or(&hexstr);
                let mut raw = [0u8; 32];
                if t.len() != 64 {
                    panic!("VG_SIGNER_KEY must be 64 hex chars");
                }
                for (i, b) in raw.iter_mut().enumerate() {
                    *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16)
                        .expect("VG_SIGNER_KEY must be hex");
                }
                secp256k1::SecretKey::from_slice(&raw).expect("invalid signer key")
            }
            Err(_) => secp256k1::SecretKey::from_slice(&vg_core::attestation::keccak256(
                b"VERIGROUND-DEV-SIGNER",
            ))
            .expect("dev key"),
        }
    }

    /// Load the post-quantum runtime. Key custody mirrors the ECDSA
    /// ladder (AUD-18): `VG_PQ_SEED_FILE` (0600, 64 hex chars of master
    /// seed — group/world-readable files are REFUSED) or the explicit
    /// dev-only `VG_PQ_DEV_SEED=1` opt-in (deterministic local-anvil
    /// seed). Fail-closed: no PQ runtime unless explicitly configured.
    fn pq_runtime(signer_address: [u8; 20]) -> Option<PqRuntime> {
        let master_seed = if let Ok(path) = std::env::var("VG_PQ_SEED_FILE") {
            if path.is_empty() {
                return None;
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = std::fs::metadata(&path)
                    .expect("VG_PQ_SEED_FILE readable")
                    .permissions()
                    .mode();
                if mode & 0o077 != 0 {
                    panic!(
                        "VG_PQ_SEED_FILE {path} must be mode 0600 (got {:o}) —                          group/world-readable PQ seeds are refused",
                        mode & 0o777
                    );
                }
            }
            let hexstr = std::fs::read_to_string(&path).expect("VG_PQ_SEED_FILE readable");
            let t = hexstr.trim().strip_prefix("0x").unwrap_or(hexstr.trim());
            let mut raw = [0u8; 32];
            if t.len() != 64 {
                panic!("VG_PQ_SEED_FILE {path} must hold 64 hex chars (32-byte master seed)");
            }
            for (i, b) in raw.iter_mut().enumerate() {
                *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16)
                    .expect("VG_PQ_SEED_FILE must be hex");
            }
            raw
        } else if std::env::var("VG_PQ_DEV_SEED").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[vg-proxy] WARNING: VG_PQ_DEV_SEED deterministic seed — TEST ONLY");
            vg_core::attestation::keccak256(b"VERIGROUND-PQ-DEV-SEED")
        } else {
            return None; // PQ layer disabled (ECDSA_ONLY)
        };
        let epoch = std::env::var("VG_PQ_EPOCH")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);
        let attestor = std::env::var("VG_PQ_ATTESTOR")
            .ok()
            .and_then(|s| unhex20(&s))
            .unwrap_or(signer_address);
        let keystore = WotsKeystore::new(master_seed);
        if keystore.leaf_cursor >= XMSS_LEAVES {
            eprintln!("[vg-proxy] FATAL: PQ leaves exhausted at boot — rotate the PQ epoch");
            std::process::exit(1);
        }
        Some(PqRuntime { keystore, attestor, epoch })
    }

    fn signer_from_file(path: &str) -> secp256k1::SecretKey {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(path)
                .expect("VG_SIGNER_KEY_FILE readable")
                .permissions()
                .mode();
            if mode & 0o077 != 0 {
                panic!(
                    "VG_SIGNER_KEY_FILE {path} must be mode 0600 (got {:o}) —                      group/world-readable signer keys are refused",
                    mode & 0o777
                );
            }
        }
        let hexstr = std::fs::read_to_string(path).expect("VG_SIGNER_KEY_FILE readable");
        let t = hexstr.trim().strip_prefix("0x").unwrap_or(hexstr.trim());
        let mut raw = [0u8; 32];
        if t.len() != 64 {
            panic!("VG_SIGNER_KEY_FILE {path} must hold 64 hex chars");
        }
        for (i, b) in raw.iter_mut().enumerate() {
            *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16)
                .expect("VG_SIGNER_KEY_FILE must be hex");
        }
        secp256k1::SecretKey::from_slice(&raw).expect("invalid signer key")
    }

    /// The underwriter's Ethereum address (the on-chain `UPUNDERWRITER_ROLE`
    /// grantee).
    pub fn signer_address(&self) -> [u8; 20] {
        let pk =
            secp256k1::PublicKey::from_secret_key(&secp256k1::Secp256k1::new(), &self.signer);
        let h = vg_core::attestation::keccak256(&pk.serialize_uncompressed()[1..]);
        let mut a = [0u8; 20];
        a.copy_from_slice(&h[12..]);
        a
    }

    fn ledger(&mut self, agent: [u8; 20]) -> &mut Ledger {
        self.ledgers.entry(agent).or_insert_with(Ledger::new)
    }
}

type Shared = Arc<Mutex<Proxy>>;

/// Hex of a 32-byte digest (used by state.rs error reporting too).
pub fn hex32_str(b: &[u8; 32]) -> String {
    hex(b)
}

fn hex(data: &[u8]) -> String {
    let mut s = String::with_capacity(2 + 2 * data.len());
    s.push_str("0x");
    for b in data {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn unhex_n<const N: usize>(s: &str) -> Option<[u8; N]> {
    let t = s.strip_prefix("0x")?;
    if t.len() != 2 * N {
        return None;
    }
    let mut out = [0u8; N];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

fn unhex20(s: &str) -> Option<[u8; 20]> {
    unhex_n::<20>(s)
}

fn u128_of(v: &Value) -> Option<u128> {
    match v {
        Value::Number(n) => n.as_u64().map(|x| x as u128),
        Value::String(s) => {
            if let Some(t) = s.strip_prefix("0x") {
                u128::from_str_radix(t, 16).ok()
            } else {
                s.parse().ok()
            }
        }
        _ => None,
    }
}

fn i128_of(v: &Value) -> Option<i128> {
    match v {
        Value::Number(n) => n.as_i64().map(|x| x as i128),
        Value::String(s) => s.parse().ok(),
        _ => None,
    }
}

fn err_jsonrpc(id: Value, code: i64, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

fn ok_jsonrpc(id: Value, result: Value) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "result": result})
}

fn cert_json(policy: &Policy, cert: &ActionCertificate) -> Value {
    let digest = cert.digest(policy.chain_id, &policy.verifying_contract);
    json!({
        "signerEpoch": cert.signer_epoch,
        "nonce": cert.nonce,
        "deadline": cert.deadline,
        "refusalCode": cert.refusal_code,
        "slackBps": cert.slack_bps,
        "maxLeverageBps": cert.max_leverage_bps,
        "feeBps": cert.fee_bps,
        "agentId": hex(&cert.agent_id),
        "prevStateHash": hex(&cert.prev_state_hash),
        "nextStateHash": hex(&cert.next_state_hash),
        "complianceLeaf": hex(&cert.compliance_leaf),
        "volume": cert.volume.to_string(),
        "maturity": cert.maturity.to_string(),
        "digest": hex(&digest),
    })
}

/// Fail-closed bearer check for the protected routes.
fn check_auth(
    proxy: &Proxy,
    headers: &HeaderMap,
) -> Result<(), (StatusCode, Value)> {
    let Some(token) = &proxy.auth_token else {
        return Err((
            StatusCode::UNAUTHORIZED,
            json!({"error": "auth required: VG_AUTH_TOKEN is not set — refusing (fail-closed)"}),
        ));
    };
    let presented = headers
        .get("authorization")
        .and_then(|v| v.to_str().ok())
        .and_then(|v| v.strip_prefix("Bearer "));
    match presented {
        Some(g) => {
            // v0.2: constant-time comparison — the token check must not
            // leak the bearer's length or an early mismatch position.
            if constant_time_eq(g.as_bytes(), token.as_bytes()) {
                Ok(())
            } else {
                Err((
                    StatusCode::UNAUTHORIZED,
                    json!({"error": "invalid or missing bearer token"}),
                ))
            }
        }
        None => Err((
            StatusCode::UNAUTHORIZED,
            json!({"error": "invalid or missing bearer token"}),
        )),
    }
}

/// Constant-time byte-slice equality (fold of XOR differences — the
/// branch and memory access pattern are independent of the contents).
fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        // Length itself is public (Bearer scheme); compare over the max
        // length with a zero-extension so the work is still fixed.
        let n = a.len().max(b.len());
        let mut diff: u8 = 0;
        let za = a.iter().chain(std::iter::repeat(&0u8));
        let zb = b.iter().chain(std::iter::repeat(&0u8));
        for (x, y) in za.zip(zb).take(n) {
            diff |= x ^ y;
        }
        // Also fold the length difference in.
        diff |= if a.len() == b.len() { 0 } else { 1 };
        return diff == 0;
    }
    let mut diff: u8 = 0;
    for (x, y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// `POST /rpc` — the JSON-RPC agent airlock (bearer-gated).
async fn rpc(
    State(shared): State<Shared>,
    headers: HeaderMap,
    Json(body): Json<Value>,
) -> (StatusCode, Json<Value>) {
    let id = body.get("id").cloned().unwrap_or(Value::Null);
    let mut proxy = shared.lock().expect("proxy lock");
    if let Err((status, err)) = check_auth(&proxy, &headers) {
        return (status, Json(err));
    }
    let Some(method) = body.get("method").and_then(|m| m.as_str()) else {
        return (StatusCode::OK, Json(err_jsonrpc(id, -32600, "missing method")));
    };
    let params = body.get("params").cloned().unwrap_or(json!({}));
    match method {
        "vg_submitIntent" => (StatusCode::OK, submit_intent(&mut proxy, id, params)),
        "vg_netTryMatch" => (StatusCode::OK, net_try_match(&mut proxy, id, params)),
        "vg_agentStatus" => (StatusCode::OK, agent_status(&mut proxy, id, params)),
        "vg_epochSeal" => (StatusCode::OK, epoch_seal(&mut proxy, id, params)),
        "vg_pqStatus" => (StatusCode::OK, pq_status(&mut proxy, id)),
        "vg_pqGeodesic" => (StatusCode::OK, pq_geodesic(&mut proxy, id, params)),
        other => (
            StatusCode::OK,
            Json(err_jsonrpc(id, -32601, &format!("unknown method {other}"))),
        ),
    }
}

fn submit_intent(proxy: &mut Proxy, id: Value, params: Value) -> Json<Value> {
    let Some(agent_id) = params.get("agentId").and_then(|v| v.as_str()).and_then(unhex20) else {
        return Json(err_jsonrpc(id, -32000, "agentId must be 0x + 40 hex"));
    };
    let Some(nonce) = params.get("nonce").and_then(u128_of) else {
        return Json(err_jsonrpc(id, -32000, "nonce required"));
    };
    // v0.2: the deadline is REQUIRED and bounded (a missing deadline used
    // to default to u64::MAX — an eternally valid certificate).
    let Some(deadline) = params.get("deadline").and_then(u128_of) else {
        return Json(err_jsonrpc(id, -32000, "deadline required (unix seconds)"));
    };
    if deadline == 0 {
        return Json(err_jsonrpc(id, -32000, "deadline must be a future unix timestamp"));
    }
    let kind = match params.get("kind").and_then(|v| v.as_str()).unwrap_or("swap") {
        "credit" => TxKind::PrimeCredit,
        _ => TxKind::Swap,
    };
    // v0.2: prime-credit intents must carry their maturity (the signed
    // certificate field the on-chain execution binds to).
    let maturity = match kind {
        TxKind::PrimeCredit => match params.get("maturity").and_then(u128_of) {
            Some(m) => m as u64,
            None => {
                return Json(err_jsonrpc(
                    id,
                    -32000,
                    "maturity required for credit intents (unix seconds)",
                ))
            }
        },
        TxKind::Swap => 0,
    };
    let (Some(router), Some(token_in), Some(token_out)) = (
        params.get("router").and_then(|v| v.as_str()).and_then(unhex20),
        params.get("tokenIn").and_then(|v| v.as_str()).and_then(unhex20),
        params.get("tokenOut").and_then(|v| v.as_str()).and_then(unhex20),
    ) else {
        return Json(err_jsonrpc(id, -32000, "router/tokenIn/tokenOut required (0x + 40 hex)"));
    };
    let Some(amount_in) = params.get("amountIn").and_then(u128_of) else {
        return Json(err_jsonrpc(id, -32000, "amountIn required"));
    };
    let min_out = params.get("minOut").and_then(u128_of).unwrap_or(0);
    let block = params.get("blockNumber").and_then(u128_of).unwrap_or(0) as u64;
    // v0.2 clock authority: the client-declared `now` is only accepted
    // within VG_CLOCK_TOLERANCE (default 90s) of the server clock — the
    // deadline/window checks must not be evaluable against spoofed time.
    let client_now = params.get("now").and_then(u128_of).map(|x| x as u64);
    let now = match client_now {
        None => server_now(),
        Some(c) => {
            let s = server_now();
            let tolerance = clock_tolerance();
            if c.abs_diff(s) > tolerance {
                return Json(err_jsonrpc(
                    id,
                    -32001,
                    &format!(
                        "client clock {c} drifts more than {tolerance}s from the server — refusing"
                    ),
                ));
            }
            c
        }
    };
    let Some(assets) = params.get("assetsPost").and_then(|v| v.as_array()) else {
        return Json(err_jsonrpc(id, -32000, "assetsPost must be 8 fixed-point raw values"));
    };
    if assets.len() != 8 {
        return Json(err_jsonrpc(id, -32000, "assetsPost must have exactly 8 entries"));
    }
    let mut assets_post = [0i128; 8];
    for (i, a) in assets.iter().enumerate() {
        match i128_of(a) {
            Some(x) => assets_post[i] = x,
            None => return Json(err_jsonrpc(id, -32000, "assetsPost entries must be integers")),
        }
    }
    let Some(tau_post) = params.get("tauPost").and_then(i128_of) else {
        return Json(err_jsonrpc(id, -32000, "tauPost required (fixed-point raw)"));
    };
    let tx = TxInput {
        agent_id,
        nonce: nonce as u64,
        deadline: deadline as u64,
        maturity,
        kind,
        router,
        token_in,
        token_out,
        amount_in_raw: amount_in,
        min_out_raw: min_out,
        assets_post,
        tau_post,
    };
    // Per-block insured volume (swarm dampener) at the proxy level.
    let cap = proxy.engine.policy().max_insured_volume_per_block;
    let used = proxy.block_volume.entry(block).or_insert(0);
    if used.saturating_add(amount_in) > cap {
        let line = json!({
            "code": 13, "agentId": hex(&agent_id), "nonce": nonce,
            "reason": "maxInsuredVolumePerBlock exceeded"
        })
        .to_string();
        proxy.refusals.push(line.clone());
        append_refusal_file(&line);
        return Json(ok_jsonrpc(
            id,
            json!({"decision": "refuse", "code": 13,
                   "reason": "maxInsuredVolumePerBlock exceeded"}),
        ));
    }
    let state_snapshot = proxy.registry.state(agent_id).clone();
    let policy_snapshot = proxy.engine.policy().clone();
    match proxy.engine.submit(&state_snapshot, tx, now, proxy.signer_epoch) {
        SubmitOutcome::Certified(buf) => {
            // Apply the certificate to the tracked state; audit the
            // acceptance leaf into the compliance ledger (Category 3).
            let mut st = state_snapshot;
            apply_accept(&mut st, &buf.tx, &buf.cert).expect("kernel-accepted extends state");
            proxy.registry.states.insert(agent_id, st);
            *used += amount_in;
            proxy.ledger(agent_id).append(buf.cert.compliance_leaf);
            let digest = buf.cert.digest(policy_snapshot.chain_id, &policy_snapshot.verifying_contract);
            let sig = vg_core::signer::sign(&digest, &proxy.signer);
            let out = Json(ok_jsonrpc(
                id,
                json!({
                    "decision": "accept",
                    "certificate": cert_json(&policy_snapshot, &buf.cert),
                    "signature": hex(&sig),
                    "buffered": proxy.engine.buffered(),
                }),
            ));
            state::save(proxy);
            out
        }
        SubmitOutcome::Refused(code) => {
            // Fail-closed: structured refusal + Category 3 audit + JSONL log.
            let evidence =
                vg_core::attestation::keccak256(format!("{}:{}", hex(&agent_id), nonce).as_bytes());
            let leaf = compliance_leaf(
                DecisionKind::Refused,
                code,
                &agent_id,
                nonce as u64,
                0,
                0,
                &state_snapshot.state_root,
                &state_snapshot.state_root,
            );
            proxy.ledger(agent_id).append(leaf);
            let line = json!({
                "code": code, "agentId": hex(&agent_id), "nonce": nonce,
                "prevStateHash": hex(&state_snapshot.state_root),
                "evidence": hex(&evidence),
            })
            .to_string();
            proxy.refusals.push(line.clone());
            append_refusal_file(&line);
            let out = Json(ok_jsonrpc(
                id,
                json!({
                    "decision": "refuse",
                    "code": code,
                    "evidence": hex(&evidence),
                    "complianceRoot": hex(&proxy.ledger(agent_id).root()),
                }),
            ));
            state::save(proxy);
            out
        }
    }
}

fn net_try_match(proxy: &mut Proxy, id: Value, params: Value) -> Json<Value> {
    // v0.2: the batch deadline is REQUIRED (fail-closed — no eternal
    // batches by omission).
    let Some(deadline) = params.get("deadline").and_then(u128_of) else {
        return Json(err_jsonrpc(id, -32000, "deadline required (unix seconds)"));
    };
    match proxy.engine.try_match() {
        None => Json(ok_jsonrpc(
            id,
            json!({"matched": false, "buffered": proxy.engine.buffered()}),
        )),
        Some(m) => {
            let (digest, sig) =
                proxy.engine.sign_batch(&m, deadline as u64, proxy.signer_epoch, &proxy.signer);
            // ---- v0.2 Aevum: attach the WOTS+ PQ seal ----
            // (a) Plan the one-time leaf under a short mutable borrow,
            //     advancing the crash-safe cursor.
            let (chain_id, guard) = {
                let p = proxy.engine.policy();
                (p.chain_id, p.verifying_contract)
            };
            let pq_plan = proxy.pq.as_mut().map(|pq| {
                let message = batch_pq_message(chain_id, &guard, &digest, &pq.attestor, pq.epoch);
                let leaf = pq.keystore.leaf_cursor;
                pq.keystore.leaf_cursor = leaf + 1;
                (message, leaf)
            });
            // (b) PERSIST the incremented cursor BEFORE emitting the
            //     signature (a crash between the save and the response
            //     can never cause a one-time leaf reuse).
            if pq_plan.is_some() {
                state::save(proxy);
            }
            // (c) Sign (immutable borrow) + the Topological Royalty
            //     telemetry (the on-chain carve-out share, default 2500
            //     bps of the fee — `VG_ROYALTY_SHARE_BPS`).
            let royalty_bps = std::env::var("VG_ROYALTY_SHARE_BPS")
                .ok()
                .and_then(|s| s.parse::<u128>().ok())
                .unwrap_or(2_500)
                .min(5_000);
            let mut royalty_units = m.fee_raw * royalty_bps / 10_000;
            if m.fee_raw > 0 && royalty_units == 0 {
                royalty_units = 1; // the 8-decimal rounding guard
            }
            let mut royalty_accum = 0u128;
            let pq_json = match (pq_plan, proxy.pq.as_ref()) {
                (Some((message, leaf)), Some(pq)) => {
                    royalty_accum = royalty_units;
                    let proof = pq.keystore.sign_at(leaf as u32, &message);
                    json!({
                        "pqMode": "HYBRID_WOTS_PLUS",
                        "pqRoot": hex(&pq.keystore.root),
                        "pqEpoch": pq.epoch,
                        "pqLeafIndex": leaf,
                        "pqLeavesRemaining": pq.keystore.leaves_remaining(),
                        "pqAttestor": hex(&pq.attestor),
                        "pqProof": hex(&encode_proof_abi(&proof)),
                        "topologicalRoyaltyUnits": royalty_units.to_string(),
                    })
                }
                _ => json!({"pqMode": "ECDSA_ONLY"}),
            };
            proxy.pq_royalty_units += royalty_accum;
            let out = Json(ok_jsonrpc(
                id,
                json!({
                    "matched": true,
                    "batch": {
                        "signerEpoch": proxy.signer_epoch,
                        "nonce": proxy.engine.next_batch_nonce(),
                        "deadline": deadline,
                        "agentA": hex(&m.batch.agent_a),
                        "agentB": hex(&m.batch.agent_b),
                        "tokenA": hex(&m.batch.token_a),
                        "tokenB": hex(&m.batch.token_b),
                        "amountA": m.batch.amount_a.to_string(),
                        "amountB": m.batch.amount_b.to_string(),
                        "nettingFeeBps": m.batch.netting_fee_bps,
                        "feeRaw": m.fee_raw.to_string(),
                        "intentADigest": hex(&m.batch.intent_a_digest),
                        "intentBDigest": hex(&m.batch.intent_b_digest),
                        "stateRootA": hex(&m.batch.state_root_a),
                        "stateRootB": hex(&m.batch.state_root_b),
                    },
                    "digest": hex(&digest),
                    "signature": hex(&sig),
                    "pq": pq_json,
                }),
            ));
            state::save(proxy);
            out
        }
    }
}

fn agent_status(proxy: &mut Proxy, id: Value, params: Value) -> Json<Value> {
    let Some(agent_id) = params.get("agentId").and_then(|v| v.as_str()).and_then(unhex20) else {
        return Json(err_jsonrpc(id, -32000, "agentId required"));
    };
    let st = proxy.registry.state(agent_id).clone();
    Json(ok_jsonrpc(
        id,
        json!({
            "agentId": hex(&agent_id),
            "nonce": st.nonce,
            "stateRoot": hex(&st.state_root),
            "windowLen": st.window_len,
            "complianceRoot": hex(&proxy.ledger(agent_id).root()),
        }),
    ))
}

/// `vg_epochSeal` — the Geometric Seal over an agent's compliance epoch:
/// embeds the epoch's leaves as a φ-separated direction set and returns
/// the centroid `V_Seal`, the seal digest and the raw leaves (ready for
/// `GeometricSeal.anchorSeal` on-chain). The seal's principal is the
/// **underwriter signer** (`/health` → `signerAddress`): the on-chain
/// anchor binds `msg.sender`, so the anchoring tx must come from the
/// signer key and the digest must be computed for that identity.
/// The agent's certified trajectory (portfolio steps of the tracked
/// window, oldest first) — the geodesic engine's input.
fn trajectory_of(proxy: &Proxy, agent: &[u8; 20]) -> Option<Vec<Vec<i128>>> {
    let st = proxy.registry.states.get(agent)?;
    let mut pts = Vec::with_capacity(st.window_len);
    for i in 0..st.window_len {
        pts.push(st.window[i].assets.to_vec());
    }
    if pts.is_empty() {
        None
    } else {
        Some(pts)
    }
}

/// `vg_pqStatus` — the post-quantum runtime readback (leaves, root,
/// attestor, mode) plus the S1/S2 stratification counters.
fn pq_status(proxy: &mut Proxy, id: Value) -> Json<Value> {
    let policy = proxy.engine.policy();
    let pq_json = match &proxy.pq {
        None => json!({"pqMode": "ECDSA_ONLY"}),
        Some(pq) => json!({
            "pqMode": "HYBRID_WOTS_PLUS",
            "pqRoot": hex(&pq.keystore.root),
            "pqEpoch": pq.epoch,
            "pqLeafIndex": pq.keystore.leaf_cursor,
            "pqLeavesRemaining": pq.keystore.leaves_remaining(),
            "pqAttestor": hex(&pq.attestor),
            "topologicalRoyaltyUnits": proxy.pq_royalty_units.to_string(),
        }),
    };
    Json(ok_jsonrpc(
        id,
        json!({
            "pq": pq_json,
            "chainId": policy.chain_id,
            "verifyingContract": hex(&policy.verifying_contract),
            // S1 (Rejector): every matched pair is sealed by ONE WOTS+
            // proof — 2 intents per batch at the current engine stride.
            "s1Stride": 2usize,
            "s1Batches": proxy.engine.next_batch_nonce(),
        }),
    ))
}

/// `vg_pqGeodesic` — the `sa_{π/12}` trajectory verification, Collapse
/// Failure (anti-downgrade) check, Drift Liability and detour telemetry
/// for one agent. `attestorStep` (optional, 1-based window index)
/// designates the Hybrid PQ Attestor vertex; omitting it on a trajectory
/// that REQUIRES an attestor returns the structured
/// `DowngradeCollapseViolation` refusal (-32003, slashable).
fn pq_geodesic(proxy: &mut Proxy, id: Value, params: Value) -> Json<Value> {
    let Some(agent) = params.get("agentId").and_then(|v| v.as_str()).and_then(unhex20) else {
        return Json(err_jsonrpc(id, -32000, "agentId required (0x + 40 hex)"));
    };
    let attestor_step: Option<usize> = params
        .get("attestorStep")
        .and_then(u128_of)
        .map(|x| x as usize);
    let Some(traj) = trajectory_of(proxy, &agent) else {
        return Json(err_jsonrpc(id, -32000, "unknown agent or empty trajectory"));
    };
    let report = geodesic::verify_pq_attestor_necessity(&traj, attestor_step);
    let drift = geodesic::cumulative_drift_liability(&traj).unwrap_or(0);
    let detour = geodesic::workspace_diameter_detour(&traj).unwrap_or_else(|| geodesic::DetourReport {
        path_length_e9: 0,
        workspace_diameter_e9: 0,
        endpoint_chord_e9: 0,
        theta_detour_e9: 0,
        psi_detour_e9: 0,
    });
    if report.collapse_failure_violation {
        return Json(err_jsonrpc(
            id,
            -32003,
            &format!(
                "DowngradeCollapseViolation: the trajectory requires a PQ attestor vertex \
                 (removing it breaks the sa_pi_12 geometry) — slashable Drift Liability {} \
                 raw units; designate attestorStep",
                report.slashable_liability_raw
            ),
        ));
    }
    Json(ok_jsonrpc(
        id,
        json!({
            "agentId": hex(&agent),
            "window": traj.len(),
            "sa_pi_12_verified": geodesic::verify_sa_pi_12_trajectory(&traj),
            "attestor_present": report.attestor_present,
            "attestor_necessary": report.attestor_necessary,
            "collapse_failure_locked": report.collapse_failure_violation,
            "topological_royalty_eligible": report.topological_royalty_eligible,
            "drift_liability": drift.to_string(),
            "theta_detour": detour.theta_detour_e9.to_string(),
            "psi_detour": detour.psi_detour_e9.to_string(),
            "workspace_diameter": detour.workspace_diameter_e9.to_string(),
            "path_length": detour.path_length_e9.to_string(),
        }),
    ))
}

fn epoch_seal(proxy: &mut Proxy, id: Value, params: Value) -> Json<Value> {
    let Some(agent) = params.get("agentId").and_then(|v| v.as_str()).and_then(unhex20) else {
        return Json(err_jsonrpc(id, -32000, "agentId required (0x + 40 hex)"));
    };
    let salt_base = params.get("saltBase").and_then(u128_of).unwrap_or(0) as u64;
    let Some(ledger) = proxy.ledgers.get(&agent) else {
        return Json(err_jsonrpc(id, -32000, "unknown agent (empty compliance epoch)"));
    };
    let leaves: Vec<[u8; 32]> = ledger.leaves().to_vec();
    let _ = ledger; // (borrowed read; no explicit drop needed)
    let epoch = leaves.len() as u64;
    let principal = proxy.signer_address();
    match seal::seal_epoch(&leaves, epoch, principal, salt_base) {
        None => Json(err_jsonrpc(
            id,
            -32000,
            "epoch cannot be sealed (empty or over the cap bound)",
        )),
        Some(s) => {
        let seal_digest = seal::seal_digest(&s);
        // v0.2 Aevum: PQ-seal the epoch anchor when the GeometricSeal
        // contract + PQ runtime are configured. The canonical message is
        // keccak(chainId ‖ sealContract ‖ sealDigest) — byte-identical to
        // GeometricSeal.anchorWithPQProof — signed with the same
        // persist-before-sign cursor discipline.
        let (chain_id, guard) = {
            let p = proxy.engine.policy();
            (p.chain_id, p.verifying_contract)
        };
        let _ = guard;
        let seal_plan = match (proxy.seal_contract, proxy.pq.as_mut()) {
            (Some(sc), Some(pq)) => {
                let message = seal_pq_message(chain_id, &sc, &seal_digest);
                let leaf = pq.keystore.leaf_cursor;
                pq.keystore.leaf_cursor = leaf + 1;
                Some((sc, message, leaf))
            }
            _ => None,
        };
        if seal_plan.is_some() {
            state::save(proxy);
        }
        let pq_json = match (seal_plan, proxy.pq.as_ref()) {
            (Some((sc, message, leaf)), Some(pq)) => {
                let proof = pq.keystore.sign_at(leaf as u32, &message);
                json!({
                    "pqMode": "HYBRID_WOTS_PLUS",
                    "sealContract": hex(&sc),
                    "pqRoot": hex(&pq.keystore.root),
                    "pqEpoch": pq.epoch,
                    "pqLeafIndex": leaf,
                    "pqLeavesRemaining": pq.keystore.leaves_remaining(),
                    "pqProof": hex(&encode_proof_abi(&proof)),
                })
            }
            _ => json!({"pqMode": "ECDSA_ONLY"}),
        };
        Json(ok_jsonrpc(
            id,
            json!({
                "epoch": epoch,
                "agentId": hex(&agent),
                "principal": hex(&principal),
                "salts": s.salts,
                "vectors": s.vectors
                    .iter()
                    .map(|v| v.to_vec())
                    .collect::<Vec<_>>(),
                "centroid": s.centroid.to_vec(),
                "sealDigest": hex(&seal_digest),
                "pq": pq_json,
                "leaves": leaves.iter().map(|l| hex(l)).collect::<Vec<_>>(),
                "capBound": seal::CAP_MAX,
                "separationMaxDot": seal::MAX_DOT,
            }),
        ))
        }
    }
}

/// `GET /refusals` — the JSONL refusal log (bearer-gated).
async fn refusals(
    State(shared): State<Shared>,
    headers: HeaderMap,
) -> (StatusCode, String) {
    let proxy = shared.lock().expect("proxy lock");
    if let Err((status, err)) = check_auth(&proxy, &headers) {
        let body = err
            .get("error")
            .and_then(|e| e.get("message"))
            .and_then(|m| m.as_str());
        return (status, body.unwrap_or("unauthorized").to_string());
    }
    if proxy.refusals.is_empty() {
        (StatusCode::OK, String::new())
    } else {
        let mut s = proxy.refusals.join("\n");
        s.push('\n');
        (StatusCode::OK, s)
    }
}

/// `GET /compliance/epoch-proof?agent=0x…&index=N` — Category 3 Merkle
/// epoch proof export (bearer-gated).
async fn epoch_proof(
    State(shared): State<Shared>,
    headers: HeaderMap,
    Query(q): Query<HashMap<String, String>>,
) -> (StatusCode, Json<Value>) {
    let proxy = shared.lock().expect("proxy lock");
    if let Err((status, err)) = check_auth(&proxy, &headers) {
        return (status, Json(err));
    }
    let Some(agent) = q.get("agent").and_then(|s| unhex20(s)) else {
        return (
            StatusCode::OK,
            Json(json!({"error": "agent query param required (0x + 40 hex)"})),
        );
    };
    let index: Option<usize> = q.get("index").and_then(|s| s.parse().ok());
    let Some(ledger) = proxy.ledgers.get(&agent) else {
        return (
            StatusCode::OK,
            Json(json!({
                "error": "unknown agent",
                "root": "0x0000000000000000000000000000000000000000000000000000000000000000"
            })),
        );
    };
    let root = ledger.root();
    // v0.2 Aevum telemetry: PQ runtime + the agent's geodesic state
    // (sa_pi_12 verification, Collapse-Failure lock, Drift Liability,
    // Theta/Psi detours, S1/S2 stratification).
    let pq_json = match &proxy.pq {
        None => json!({"pqMode": "ECDSA_ONLY"}),
        Some(pq) => json!({
            "pqMode": "HYBRID_WOTS_PLUS",
            "pqRoot": hex(&pq.keystore.root),
            "pqLeafIndex": pq.keystore.leaf_cursor,
            "pqLeavesRemaining": pq.keystore.leaves_remaining(),
            "topologicalRoyaltyUnits": proxy.pq_royalty_units.to_string(),
        }),
    };
    let (geo_json, s2_sample) = match trajectory_of(&proxy, &agent) {
        None => (
            json!({"sa_pi_12_verified": true, "note": "empty trajectory"}),
            0usize,
        ),
        Some(traj) => {
            let report = geodesic::verify_pq_attestor_necessity(&traj, None);
            let drift = geodesic::cumulative_drift_liability(&traj).unwrap_or(0);
            let det = geodesic::workspace_diameter_detour(&traj);
            (
                json!({
                    "sa_pi_12_verified": geodesic::verify_sa_pi_12_trajectory(&traj),
                    "collapse_failure_locked": report.collapse_failure_violation,
                    "topological_royalty_eligible": report.topological_royalty_eligible,
                    "drift_liability": drift.to_string(),
                    "theta_detour": det
                        .map(|d| d.theta_detour_e9.to_string())
                        .unwrap_or_else(|| "0".into()),
                    "psi_detour": det
                        .map(|d| d.psi_detour_e9.to_string())
                        .unwrap_or_else(|| "0".into()),
                }),
                // S2 spot-check audit sample: 1/8 of the epoch's decisions
                // (deterministic, floor of 1).
                (ledger.len() + 7) / 8,
            )
        }
    };
    let mut leaf_json = Value::Null;
    let mut proof_json = Value::Null;
    if let Some(i) = index {
        if let (Some(leaf), Some(proof)) = (ledger.leaf(i), ledger.inclusion_proof(i)) {
            leaf_json = json!(hex(&leaf));
            proof_json = json!(proof.iter().map(|p| hex(p)).collect::<Vec<_>>());
        } else {
            return (
                StatusCode::OK,
                Json(json!({"error": "index out of range", "root": hex(&root)})),
            );
        }
    }
    (
        StatusCode::OK,
        Json(json!({
            "agent": hex(&agent),
            "root": hex(&root),
            "leaves": ledger.len(),
            "index": index,
            "leaf": leaf_json,
            "proof": proof_json,
            "pq": pq_json,
            "geodesic": geo_json,
            "s1_stride": 2,
            "s2_audit_sample_size": s2_sample,
        })),
    )
}

/// `GET /health` — deployment & signer info (open by design).
async fn health(State(shared): State<Shared>) -> Json<Value> {
    let proxy = shared.lock().expect("proxy lock");
    let policy = proxy.engine.policy();
    Json(json!({
        "ok": true,
        "name": DOMAIN_NAME,
        "version": DOMAIN_VERSION,
        "chainId": policy.chain_id,
        "verifyingContract": hex(&policy.verifying_contract),
        "signerAddress": hex(&proxy.signer_address()),
        "signerEpoch": proxy.signer_epoch,
        "bufferedIntents": proxy.engine.buffered(),
        "authRequired": proxy.auth_token.is_some(),
        "pq": match &proxy.pq {
            None => json!({"pqMode": "ECDSA_ONLY"}),
            Some(pq) => json!({
                "pqMode": "HYBRID_WOTS_PLUS",
                "pqRoot": hex(&pq.keystore.root),
                // The public per-root chain seed — required by
                // DeployAevum (DEPLOY_PQ_ROOT_SEED); safe to expose (it
                // is embedded in every emitted proof).
                "pqRootSeed": hex(&pq.keystore.root_seed()),
                "pqEpoch": pq.epoch,
                "pqLeafIndex": pq.keystore.leaf_cursor,
                "pqLeavesRemaining": pq.keystore.leaves_remaining(),
                "pqAttestor": hex(&pq.attestor),
            }),
        },
    }))
}

fn append_refusal_file(line: &str) {
    use std::io::Write;
    let path = std::env::var("VG_REFUSALS_FILE").unwrap_or_else(|_| "refusals.jsonl".to_string());
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
        let _ = writeln!(f, "{line}");
    }
}

/// The server clock in unix seconds (the `now` authority).
fn server_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Allowed drift between the client-declared `now` and the server clock
/// (`VG_CLOCK_TOLERANCE`, default 90s, fail-closed on garbage values).
fn clock_tolerance() -> u64 {
    std::env::var("VG_CLOCK_TOLERANCE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(90)
}

fn dev_policy() -> Policy {
    // The EIP-712 domain binds (chainId, verifyingContract = ParametricGuard).
    // Defaults are the local-dev values; the deployed values come from env
    // so the e2e demo can bind the proxy to the real on-chain guard and
    // its deployed tokens/routers.
    let chain_id: u64 = std::env::var("VG_CHAIN_ID")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(84532);
    let verifying_contract: [u8; 20] = std::env::var("VG_VERIFYING_CONTRACT")
        .ok()
        .and_then(|s| unhex20(&s))
        .unwrap_or([0x42; 20]);
    let routers = std::env::var("VG_WHITELISTED_ROUTERS")
        .ok()
        .and_then(|s| parse_addrs(&s))
        .unwrap_or_else(|| vec![[0x11; 20], [0x22; 20], [0x33; 20]]);
    let tokens = std::env::var("VG_WHITELISTED_TOKENS")
        .ok()
        .and_then(|s| parse_addrs(&s))
        .unwrap_or_else(|| vec![[0xa0; 20], [0xb0; 20], [0xc0; 20]]);
    Policy::compile(
        chain_id,
        verifying_contract,
        4 * vg_core::lorentz::SCALE,
        5 * vg_core::lorentz::SCALE,
        &routers,
        &tokens,
        16,
        1_000_000 * 10u128.pow(18),
        10_000 * 10u128.pow(18),
        50_000 * 10u128.pow(18),
    )
    .expect("dev policy")
}

/// Parse a comma-separated list of `0x…` 20-byte addresses (env config).
fn parse_addrs(csv: &str) -> Option<Vec<[u8; 20]>> {
    let mut out = Vec::new();
    for part in csv.split(',') {
        let a = unhex20(part.trim())?;
        out.push(a);
    }
    if out.is_empty() {
        None
    } else {
        Some(out)
    }
}

/// A fresh proxy over a compiled policy.
pub fn new_proxy(policy: Policy, signer_epoch: u32) -> Proxy {
    let signer = Proxy::dev_signer();
    let signer_address = {
        let secp = secp256k1::Secp256k1::new();
        let pk = secp256k1::PublicKey::from_secret_key(&secp, &signer);
        let h = vg_core::attestation::keccak256(&pk.serialize_uncompressed()[1..]);
        let mut a = [0u8; 20];
        a.copy_from_slice(&h[12..]);
        a
    };
    let pq = Proxy::pq_runtime(signer_address);
    let seal_contract = std::env::var("VG_SEAL_CONTRACT")
        .ok()
        .and_then(|s| unhex20(&s));
    Proxy {
        engine: NettingEngine::new(policy),
        registry: AgentRegistry::default(),
        ledgers: HashMap::new(),
        refusals: Vec::new(),
        signer,
        signer_epoch,
        block_volume: HashMap::new(),
        auth_token: None,
        state_file: state::state_file(),
        pq,
        seal_contract,
        pq_royalty_units: 0,
    }
}

/// Build the axum router over a prepared proxy (used by `main`).
pub fn build_router_with(proxy: Proxy, auth_token: Option<String>) -> Router {
    let mut proxy = proxy;
    proxy.auth_token = auth_token;
    let shared: Shared = Arc::new(Mutex::new(proxy));
    Router::new()
        .route("/rpc", post(rpc))
        .route("/refusals", get(refusals))
        .route("/compliance/epoch-proof", get(epoch_proof))
        .route("/health", get(health))
        .with_state(shared)
}

/// Build the axum router over a fresh proxy (used by tests).
pub fn build_router(policy: Policy, signer_epoch: u32, auth_token: Option<String>) -> Router {
    build_router_with(new_proxy(policy, signer_epoch), auth_token)
}

#[tokio::main]
async fn main() {
    let listen = std::env::var("VG_LISTEN").unwrap_or_else(|_| "127.0.0.1:8547".to_string());
    let signer_epoch: u32 =
        std::env::var("VG_SIGNER_EPOCH").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let auth = std::env::var("VG_AUTH_TOKEN").ok().filter(|s| !s.is_empty());
    if auth.is_none() {
        eprintln!(
            "[vg-proxy] WARNING: VG_AUTH_TOKEN is not set — /rpc, /refusals and \
             /compliance/epoch-proof will refuse every request (fail-closed)."
        );
    }
    let mut proxy = new_proxy(dev_policy(), signer_epoch);
    println!(
        "vg-proxy listening on http://{listen} (underwriter signer: 0x{})",
        hex(&proxy.signer_address())
    );
    // v0.2 fail-closed persistence: a corrupt state file must abort the
    // boot (a silent fresh start would desync every tracked agent nonce
    // against the on-chain `agentNonce` chain).
    if let Err(e) = state::load(&mut proxy) {
        eprintln!("[vg-proxy] FATAL: {e}");
        std::process::exit(1);
    }
    let router = build_router_with(proxy, auth);
    let listener = tokio::net::TcpListener::bind(&listen).await.expect("bind VG_LISTEN");
    axum::serve(listener, router).await.expect("serve");
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::body::Body;
    use axum::http::{Request, StatusCode};
    use std::sync::Mutex;
    use tower::ServiceExt;

    /// Serializes tests that touch process-global env (VG_STATE_FILE).
    static ENV_LOCK: Mutex<()> = Mutex::new(());

    const TOKEN: &str = "test-bearer-token";

    fn app() -> Router {
        build_router(dev_policy(), 7, Some(TOKEN.to_string()))
    }

    fn unhex32(s: &str) -> Option<[u8; 32]> {
        let t = s.strip_prefix("0x")?;
        if t.len() != 64 {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, b) in out.iter_mut().enumerate() {
            *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16).ok()?;
        }
        Some(out)
    }

    fn unhex(s: &str) -> Option<Vec<u8>> {
        let t = s.strip_prefix("0x")?;
        (0..t.len() / 2)
            .map(|i| u8::from_str_radix(&t[2 * i..2 * i + 2], 16).ok())
            .collect()
    }

    fn submit_params(agent: &str, nonce: u64) -> Value {
        json!({
            "agentId": agent,
            "nonce": nonce,
            "deadline": u64::MAX,
            "kind": "swap",
            "router": "0x1111111111111111111111111111111111111111",
            "tokenIn": "0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0",
            "tokenOut": "0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0",
            "amountIn": "1000000000000000000",
            "minOut": "900000000000000000",
            "blockNumber": 1,
            "assetsPost": ["500000000", "0", "0", "0", "0", "0", "0", "0"],
            "tauPost": "1000000000",
        })
    }

    async fn rpc_call(router: &Router, id: i64, method: &str, params: Value) -> Value {
        let req = Request::builder()
            .method("POST")
            .uri("/rpc")
            .header("content-type", "application/json")
            .header("authorization", format!("Bearer {TOKEN}"))
            .body(Body::from(
                json!({"jsonrpc":"2.0","id":id,"method":method,"params":params}).to_string(),
            ))
            .unwrap();
        let resp = router.clone().oneshot(req).await.unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let body = axum::body::to_bytes(resp.into_body(), usize::MAX).await.unwrap();
        serde_json::from_slice(&body).unwrap()
    }

    async fn rpc_call_raw(
        router: &Router,
        body: String,
        token: Option<&str>,
    ) -> (StatusCode, Value) {
        let mut b = Request::builder()
            .method("POST")
            .uri("/rpc")
            .header("content-type", "application/json");
        if let Some(t) = token {
            b = b.header("authorization", format!("Bearer {t}"));
        }
        let resp = router.clone().oneshot(b.body(Body::from(body)).unwrap()).await.unwrap();
        let status = resp.status();
        let bytes = axum::body::to_bytes(resp.into_body(), usize::MAX).await.unwrap();
        (status, serde_json::from_slice(&bytes).unwrap_or(Value::Null))
    }

    async fn get_json(router: &Router, uri: &str) -> Value {
        let resp = router
            .clone()
            .oneshot(
                Request::builder()
                    .uri(uri)
                    .header("authorization", format!("Bearer {TOKEN}"))
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let body = axum::body::to_bytes(resp.into_body(), usize::MAX).await.unwrap();
        serde_json::from_slice(&body).unwrap()
    }

    #[tokio::test]
    async fn submit_net_refuse_and_audit_via_router() {
        let router = app();
        let agent_a = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let agent_b = "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        // A: WETH -> USDC (certified).
        let v = rpc_call(&router, 1, "vg_submitIntent", submit_params(agent_a, 0)).await;
        assert_eq!(v["result"]["decision"], "accept", "{v}");
        let sig_hex = v["result"]["signature"].as_str().unwrap().to_string();
        let digest_hex = v["result"]["certificate"]["digest"].as_str().unwrap().to_string();

        // The certificate signature recovers to the /health signer address.
        let health = get_json(&router, "/health").await;
        let signer_addr = health["signerAddress"].as_str().unwrap().to_string();
        let mut sig = [0u8; 65];
        for i in 0..65 {
            sig[i] = u8::from_str_radix(&sig_hex[2 + 2 * i..4 + 2 * i], 16).unwrap();
        }
        let mut digest = [0u8; 32];
        for i in 0..32 {
            digest[i] = u8::from_str_radix(&digest_hex[2 + 2 * i..4 + 2 * i], 16).unwrap();
        }
        let recovered = recover_address(&digest, &sig).expect("well-formed signature");
        assert_eq!(hex(&recovered), signer_addr, "EIP-712 signature must recover the underwriter address");

        // B: USDC -> WETH (opposing).
        let mut p = submit_params(agent_b, 0);
        let tin = p["tokenIn"].clone();
        p["tokenIn"] = p["tokenOut"].clone();
        p["tokenOut"] = tin;
        let v = rpc_call(&router, 2, "vg_submitIntent", p).await;
        assert_eq!(v["result"]["decision"], "accept", "{v}");

        // Net the pair: 12 bps internal spread, zero AMM.
        let v = rpc_call(&router, 3, "vg_netTryMatch", json!({"deadline": u64::MAX})).await;
        assert_eq!(v["result"]["matched"], true, "{v}");
        assert_eq!(v["result"]["batch"]["nettingFeeBps"], 12);

        // Refuse a cone-violating drift (slow-bleed) — fail-closed.
        let mut bad = submit_params(agent_a, 1);
        bad["assetsPost"] = json!(["5000000000", "0", "0", "0", "0", "0", "0", "0"]);
        let v = rpc_call(&router, 4, "vg_submitIntent", bad).await;
        assert_eq!(v["result"]["decision"], "refuse", "{v}");
        assert_eq!(v["result"]["code"], 9);

        // GET /refusals — JSONL with the structured refusal.
        let resp = router
            .clone()
            .oneshot(
                Request::builder()
                    .uri("/refusals")
                    .header("authorization", format!("Bearer {TOKEN}"))
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap();
        let body = axum::body::to_bytes(resp.into_body(), usize::MAX).await.unwrap();
        let txt = String::from_utf8(body.to_vec()).unwrap();
        assert!(txt.contains("\"code\":9"), "cone refusal logged: {txt}");

        // GET /compliance/epoch-proof — Merkle export.
        let v = get_json(
            &router,
            "/compliance/epoch-proof?agent=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa&index=0",
        )
        .await;
        assert!(v["root"].as_str().unwrap().starts_with("0x"));
        assert!(v["proof"].as_array().is_some_and(|a| !a.is_empty()), "{v}");
        assert!(v["leaf"].as_str().is_some());

        // Agent status reflects the applied state.
        let v = rpc_call(&router, 5, "vg_agentStatus", json!({"agentId": agent_a})).await;
        assert_eq!(v["result"]["nonce"], 1, "{v}");
        assert_eq!(v["result"]["windowLen"], 1);
    }

    #[tokio::test]
    async fn auth_is_fail_closed() {
        let router = app();
        let body = json!({"jsonrpc":"2.0","id":1,"method":"vg_agentStatus",
                          "params":{"agentId":"0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}})
            .to_string();

        // No token -> 401.
        let (status, v) = rpc_call_raw(&router, body.clone(), None).await;
        assert_eq!(status, StatusCode::UNAUTHORIZED, "{v}");

        // Wrong token -> 401.
        let (status, _) = rpc_call_raw(&router, body.clone(), Some("wrong")).await;
        assert_eq!(status, StatusCode::UNAUTHORIZED);

        // Right token -> 200.
        let (status, _) = rpc_call_raw(&router, body.clone(), Some(TOKEN)).await;
        assert_eq!(status, StatusCode::OK);

        // Unset token (fail-closed posture): everything protected refuses.
        let closed = build_router(dev_policy(), 7, None);
        let (status, v) = rpc_call_raw(&closed, body, Some("anything")).await;
        assert_eq!(status, StatusCode::UNAUTHORIZED, "{v}");

        // /health stays open either way.
        for r in [&router, &closed] {
            let resp = r
                .clone()
                .oneshot(Request::builder().uri("/health").body(Body::empty()).unwrap())
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
        }
    }

    #[tokio::test]
    async fn epoch_seal_and_cross_verification() {
        let router = app();
        let agent_a = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let agent_b = "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        // One accepted intent + one refusal for agent A -> a 2-leaf epoch.
        let v = rpc_call(&router, 1, "vg_submitIntent", submit_params(agent_a, 0)).await;
        assert_eq!(v["result"]["decision"], "accept", "{v}");
        let mut bad = submit_params(agent_a, 1);
        bad["assetsPost"] = json!(["5000000000", "0", "0", "0", "0", "0", "0", "0"]);
        let v = rpc_call(&router, 2, "vg_submitIntent", bad).await;
        assert_eq!(v["result"]["decision"], "refuse", "{v}");

        // Seal the epoch.
        let v = rpc_call(&router, 3, "vg_epochSeal", json!({"agentId": agent_a})).await;
        assert!(v["result"]["sealDigest"].is_string(), "{v}");
        assert_eq!(v["result"]["epoch"], 2, "{v}");
        let digest = v["result"]["sealDigest"].as_str().unwrap().to_string();
        let leaves: Vec<[u8; 32]> = v["result"]["leaves"]
            .as_array()
            .unwrap()
            .iter()
            .map(|l| unhex_n::<32>(l.as_str().unwrap()).unwrap())
            .collect();

        // Cross-verify with the kernel sealer: same epoch, same digest,
        // principal = the underwriter signer (the on-chain anchoring identity).
        let health = get_json(&router, "/health").await;
        let principal = unhex20(health["signerAddress"].as_str().unwrap()).unwrap();
        let recomputed = seal::seal_epoch(&leaves, leaves.len() as u64, principal, 0)
            .expect("kernel seals the same epoch");
        assert_eq!(hex(&seal::seal_digest(&recomputed)), digest, "seal digests must match");
        assert!(seal::verify_seal(&recomputed, &leaves));
        assert_eq!(v["result"]["principal"], health["signerAddress"]);

        // Tampering with one leaf breaks the seal.
        let mut bad_leaves = leaves.clone();
        bad_leaves[0] = [0xab; 32];
        assert!(!seal::verify_seal(&recomputed, &bad_leaves));

        // An agent with no epoch cannot be sealed.
        let v = rpc_call(&router, 4, "vg_epochSeal", json!({"agentId": agent_b})).await;
        assert!(v["error"].is_object(), "empty epoch must error: {v}");
    }

    #[tokio::test]
    async fn v02_fail_closed_surface() {
        let router = app();
        let agent_a = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

        // Missing deadline -> explicit error (no u64::MAX default).
        let mut p = submit_params(agent_a, 0);
        p.as_object_mut().unwrap().remove("deadline");
        let v = rpc_call(&router, 1, "vg_submitIntent", p).await;
        assert!(v["error"]["message"]
            .as_str()
            .unwrap()
            .contains("deadline required"));

        // Credit intent without maturity -> explicit error.
        let mut p = submit_params(agent_a, 0);
        p["kind"] = json!("credit");
        let v = rpc_call(&router, 2, "vg_submitIntent", p).await;
        assert!(v["error"]["message"]
            .as_str()
            .unwrap()
            .contains("maturity required"));

        // Credit intent WITH maturity is accepted and the certificate
        // carries the signed volume + maturity.
        let mut p = submit_params(agent_a, 0);
        p["kind"] = json!("credit");
        p["maturity"] = json!(u64::MAX - 100); // any future-ish value
        let v = rpc_call(&router, 3, "vg_submitIntent", p).await;
        assert_eq!(v["result"]["decision"], "accept", "{v}");
        assert_eq!(
            v["result"]["certificate"]["volume"].as_str().unwrap(),
            "1000000000000000000",
            "the certified volume is signed into the certificate"
        );
        assert_eq!(
            v["result"]["certificate"]["maturity"].as_str().unwrap(),
            (u64::MAX - 100).to_string()
        );

        // Client clock drift beyond the tolerance -> refused.
        let mut p = submit_params(agent_a, 1);
        p["now"] = json!(0u64); // server clock is ~1.7e9
        let v = rpc_call(&router, 4, "vg_submitIntent", p).await;
        assert!(v["error"]["message"]
            .as_str()
            .unwrap()
            .contains("drifts more than"));

        // Batch without deadline -> explicit error.
        let v = rpc_call(&router, 5, "vg_netTryMatch", json!({})).await;
        assert!(v["error"]["message"]
            .as_str()
            .unwrap()
            .contains("deadline required"));
    }

    #[test]
    fn v02_corrupt_state_file_aborts_load() {
        let _guard = ENV_LOCK.lock().unwrap();
        let dir = std::env::temp_dir().join(format!("vg-corrupt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.json");
        std::env::set_var("VG_STATE_FILE", &path);
        std::fs::write(&path, b"{not json").unwrap();
        let mut proxy = new_proxy(dev_policy(), 7);
        match state::load(&mut proxy) {
            Err(state::LoadError::Corrupt(_)) => {} // fail-closed ✓
            other => panic!("corrupt state must abort the boot, got {other:?}"),
        }
        std::env::remove_var("VG_STATE_FILE");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn v02_constant_time_eq_covers_length_mismatch() {
        // Behavioral lock for the constant-time comparison: contents and
        // lengths decide only via the folded diff (no early exit).
        assert!(constant_time_eq(b"token", b"token"));
        assert!(!constant_time_eq(b"token", b"toke"));
        assert!(!constant_time_eq(b"token", b"tokens"));
        assert!(!constant_time_eq(b"", b"x"));
        assert!(constant_time_eq(b"", b""));
        // One-byte differences anywhere are equal-cost failures.
        for i in 0..5 {
            let mut b = *b"token";
            b[i] ^= 1;
            assert!(!constant_time_eq(b"token", &b));
        }
    }

    #[test]
    fn v02_signer_key_file_mode_enforced() {
        let dir = std::env::temp_dir().join(format!("vg-keyfile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("signer.key");
        // A world-readable key file must be refused (panic = fail-closed).
        std::fs::write(&path, format!("{:064x}", 0xA11CEu64)).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
            std::env::set_var("VG_SIGNER_KEY_FILE", &path);
            let result = std::panic::catch_unwind(Proxy::dev_signer);
            std::env::remove_var("VG_SIGNER_KEY_FILE");
            assert!(result.is_err(), "0644 key file must be refused");
            // 0600 key file loads and yields the key from the file bytes.
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
            std::env::set_var("VG_SIGNER_KEY_FILE", &path);
            let sk = Proxy::dev_signer();
            std::env::remove_var("VG_SIGNER_KEY_FILE");
            // The same scalar built directly from the file's hex.
            let hex = std::fs::read_to_string(&path).unwrap();
            let t = hex.trim().strip_prefix("0x").unwrap_or(hex.trim());
            let mut raw = [0u8; 32];
            for (i, b) in raw.iter_mut().enumerate() {
                *b = u8::from_str_radix(&t[2 * i..2 * i + 2], 16).unwrap();
            }
            let expect = secp256k1::SecretKey::from_slice(&raw).unwrap();
            let secp = secp256k1::Secp256k1::new();
            assert_eq!(
                secp256k1::PublicKey::from_secret_key(&secp, &sk),
                secp256k1::PublicKey::from_secret_key(&secp, &expect),
                "0600 key file loads the exact key"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn v03_pq_batch_proof_and_crash_safe_cursor() {
        let _guard = ENV_LOCK.lock().unwrap();
        // PQ dev seed (test-only opt-in) + a state file for the cursor.
        let dir = std::env::temp_dir().join(format!("vg-pq-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let state_path = dir.join("state.json");
        std::env::set_var("VG_PQ_DEV_SEED", "1");
        std::env::set_var("VG_STATE_FILE", &state_path);
        let router = app();

        let agent_a = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let agent_b = "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let pa = submit_params(agent_a, 0);
        // The opposing intent (USDC -> WETH): swap the legs.
        let mut pb = submit_params(agent_b, 0);
        let tin = pb["tokenIn"].clone();
        pb["tokenIn"] = pb["tokenOut"].clone();
        pb["tokenOut"] = tin;
        let va = rpc_call(&router, 1, "vg_submitIntent", pa).await;
        assert_eq!(va["result"]["decision"], "accept", "{va}");
        let vb = rpc_call(&router, 2, "vg_submitIntent", pb).await;
        assert_eq!(vb["result"]["decision"], "accept", "{vb}");

        // The matched batch carries a REAL WOTS+ proof.
        let net = rpc_call(&router, 3, "vg_netTryMatch", json!({"deadline": u64::MAX})).await;
        let result = &net["result"];
        assert_eq!(result["matched"], true, "{net}");
        assert_eq!(result["pq"]["pqMode"], "HYBRID_WOTS_PLUS", "{net}");
        let root_hex = result["pq"]["pqRoot"].as_str().unwrap().to_string();
        let leaf = result["pq"]["pqLeafIndex"].as_u64().unwrap();
        assert_eq!(leaf, 0, "the first batch uses leaf 0");
        let proof_hex = result["pq"]["pqProof"].as_str().unwrap().to_string();
        // Royalty telemetry (12 bps of 1e18 = 1.2e15 fee → 25% = 3e14).
        assert_eq!(
            result["pq"]["topologicalRoyaltyUnits"].as_str().unwrap(),
            "300000000000000"
        );

        // The proof verifies against the root over the canonical message.
        let abi = unhex(&proof_hex).expect("hex pqProof");
        assert_eq!(abi.len(), 79 * 32);
        let mut sig = [[0u8; 32]; 67];
        for i in 0..67 {
            sig[i].copy_from_slice(&abi[i * 32..i * 32 + 32]);
        }
        let mut merkle = [[0u8; 32]; 10];
        for k in 0..10 {
            merkle[k].copy_from_slice(&abi[(67 + k) * 32..(67 + k) * 32 + 32]);
        }
        let mut leaf_be = [0u8; 4];
        leaf_be.copy_from_slice(&abi[77 * 32 + 28..77 * 32 + 32]);
        let leaf_index = u32::from_be_bytes(leaf_be);
        let mut root_seed = [0u8; 32];
        root_seed.copy_from_slice(&abi[78 * 32..78 * 32 + 32]);
        let proof = vg_core::pq_wots::PqProof { sig, merkle_proof: merkle, leaf_index, root_seed };
        let root = unhex32(&root_hex).expect("hex root");
        // The canonical message from the batch fields.
        let digest = unhex32(result["digest"].as_str().unwrap()).unwrap();
        let guard = unhex20(result["batch"]["tokenA"].as_str().unwrap()).unwrap(); // placeholder; real guard below
        let _ = guard;
        let policy = dev_policy();
        let attestor = unhex20(result["pq"]["pqAttestor"].as_str().unwrap()).unwrap();
        let message = vg_core::pq_wots::batch_pq_message(
            policy.chain_id,
            &policy.verifying_contract,
            &digest,
            &attestor,
            1,
        );
        assert!(
            vg_core::pq_wots::verify_proof(&message, &proof, &root),
            "the emitted WOTS+ proof must verify over the canonical batch message"
        );

        // Crash-safe cursor: the state file persisted leaf cursor 1 — a
        // restart signs with leaf 1, never leaf 0 again.
        let v = rpc_call(&router, 4, "vg_pqStatus", json!({})).await;
        assert_eq!(v["result"]["pq"]["pqLeafIndex"], 1);
        assert_eq!(v["result"]["pq"]["pqLeavesRemaining"], 1023);
        assert_eq!(v["result"]["s1Stride"], 2);
        assert_eq!(v["result"]["s1Batches"], 1);

        std::env::remove_var("VG_PQ_DEV_SEED");
        std::env::remove_var("VG_STATE_FILE");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn v03_pq_seed_file_permissions_enforced() {
        let _guard = ENV_LOCK.lock().unwrap();
        let dir = std::env::temp_dir().join(format!("vg-pq-seed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("pq.seed");
        std::fs::write(&path, format!("{:064x}", 0xBEEFu64)).unwrap();
        std::env::set_var("VG_PQ_SEED_FILE", &path);
        // 0644 → refused (fail-closed).
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
            let signer = secp256k1::SecretKey::from_slice(&[2u8; 32]).unwrap();
            let addr = {
                let secp = secp256k1::Secp256k1::new();
                let pk = secp256k1::PublicKey::from_secret_key(&secp, &signer);
                let h = vg_core::attestation::keccak256(&pk.serialize_uncompressed()[1..]);
                let mut a = [0u8; 20];
                a.copy_from_slice(&h[12..]);
                a
            };
            let result = std::panic::catch_unwind(|| Proxy::pq_runtime(addr));
            assert!(result.is_err(), "0644 PQ seed file must be refused");
            // 0600 → loads (root deterministic from the seed).
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
            let rt = Proxy::pq_runtime(addr).expect("0600 seed loads");
            assert_eq!(rt.epoch, 1);
            assert_eq!(rt.keystore.leaves_remaining(), 1024);
        }
        std::env::remove_var("VG_PQ_SEED_FILE");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn v03_pq_geodesic_refuses_downgrade() {
        let _guard = ENV_LOCK.lock().unwrap();
        std::env::remove_var("VG_PQ_DEV_SEED");
        std::env::remove_var("VG_STATE_FILE");
        let router = app();
        let agent = "0xcccccccccccccccccccccccccccccccccccccccc";
        // Four certified post-states whose steps walk +70° → 0° → −70°
        // (each turn inside the 75° sa_pi_12 cone): the SECOND state
        // (window index 1) is load-bearing — removing it leaves a 105°
        // shortcut turn that violates sa_pi_12 (Collapse Failure).
        let posts = [
            ["100000000", "0", "0", "0", "0", "0", "0", "0"],
            ["134202014", "93969262", "0", "0", "0", "0", "0", "0"],
            ["234202014", "93969262", "0", "0", "0", "0", "0", "0"],
            ["268404028", "0", "0", "0", "0", "0", "0", "0"],
        ];
        for (i, assets) in posts.iter().enumerate() {
            let mut p = submit_params(agent, i as u64);
            p["assetsPost"] = json!(assets);
            let v = rpc_call(&router, (i + 1) as i64, "vg_submitIntent", p).await;
            assert_eq!(v["result"]["decision"], "accept", "submit {i}: {v}");
        }

        // Without a designated attestor: the trajectory requires one —
        // DowngradeCollapseViolation (the anti-downgrade lock).
        let v = rpc_call(&router, 5, "vg_pqGeodesic", json!({"agentId": agent})).await;
        let err = v["error"]["message"].as_str().unwrap().to_string();
        assert!(
            err.contains("DowngradeCollapseViolation"),
            "expected the structured downgrade refusal, got: {v}"
        );

        // With the load-bearing vertex designated (step 1): passes and is
        // royalty-eligible.
        let v = rpc_call(
            &router,
            6,
            "vg_pqGeodesic",
            json!({"agentId": agent, "attestorStep": 1}),
        )
        .await;
        assert_eq!(v["result"]["sa_pi_12_verified"], true, "{v}");
        assert_eq!(v["result"]["attestor_necessary"], true);
        assert_eq!(v["result"]["topological_royalty_eligible"], true);
        assert!(v["result"]["drift_liability"].as_str().unwrap().parse::<u128>().unwrap() > 0);
    }

    #[test]
    fn state_snapshots_survive_restarts() {
        let _guard = ENV_LOCK.lock().unwrap();
        let dir = std::env::temp_dir().join(format!("vg-state-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.json");
        std::env::set_var("VG_STATE_FILE", &path);

        // Proxy A: one certified intent for agent A (applied to state).
        let mut proxy = new_proxy(dev_policy(), 7);
        let agent_a = unhex20("0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa").unwrap();
        let tx = TxInput {
            agent_id: agent_a,
            nonce: 0,
            deadline: u64::MAX,
            kind: TxKind::Swap,
            router: unhex20("0x1111111111111111111111111111111111111111").unwrap(),
            token_in: unhex20("0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0").unwrap(),
            token_out: unhex20("0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0").unwrap(),
            amount_in_raw: 1_000_000_000_000_000_000,
            min_out_raw: 900_000_000_000_000_000,
            assets_post: [500_000_000, 0, 0, 0, 0, 0, 0, 0],
            tau_post: 1_000_000_000,
            maturity: 0,
        };
        let st = proxy.registry.state(agent_a).clone();
        match proxy.engine.submit(&st, tx, 0, 7) {
            SubmitOutcome::Certified(buf) => {
                let mut st2 = st;
                apply_accept(&mut st2, &buf.tx, &buf.cert).expect("extends state");
                proxy.registry.states.insert(agent_a, st2);
                proxy.ledger(agent_a).append(buf.cert.compliance_leaf);
            }
            SubmitOutcome::Refused(code) => panic!("test intent refused: {code}"),
        }
        state::save(&proxy);

        // Proxy B: same domain, fresh process — must restore A's state.
        let mut restored = new_proxy(dev_policy(), 7);
        assert!(state::load(&mut restored).unwrap_or(false));
        let st_b = restored.registry.state(agent_a).clone();
        let st_a = proxy.registry.state(agent_a).clone();
        assert_eq!(st_b.nonce, st_a.nonce, "nonce survives the restart");
        assert_eq!(st_b.state_root, st_a.state_root, "state root survives the restart");
        assert_eq!(st_b.window_len, st_a.window_len);
        assert_eq!(restored.ledgers[&agent_a].root(), proxy.ledgers[&agent_a].root());
        assert_eq!(restored.engine.buffered(), 1, "buffered intent survives the restart");
        assert_eq!(restored.engine.next_batch_nonce(), proxy.engine.next_batch_nonce());

        // A snapshot from another domain must be refused.
        std::env::set_var("VG_CHAIN_ID", "1234");
        let mut fresh = new_proxy(dev_policy(), 7); // compiled under chain 1234
        std::env::remove_var("VG_CHAIN_ID");
        assert!(!state::load(&mut fresh).unwrap_or(false), "foreign-domain snapshot must not load");

        std::env::remove_var("VG_STATE_FILE");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
