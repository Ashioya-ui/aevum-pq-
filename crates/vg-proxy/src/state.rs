//! # Persistent proxy state (the free-tier survival kit)
//!
//! The proxy's tracked state — agent trajectory windows, compliance
//! ledgers, buffered certified intents, block volumes, refusals — is
//! in-memory by default and dies with the process (a free-tier host
//! redeploys/sleeps constantly). When `VG_STATE_FILE` is set, the proxy
//! writes a JSON snapshot **after every mutation** (atomic tmp+rename)
//! and reloads it at boot, so a restarted proxy resumes from the exact
//! state it left: no lost agent nonces, no lost state roots, no lost
//! buffered intents.
//!
//! The snapshot is deliberately plain JSON (human-inspectable, cheap to
//! debug); the refusal log keeps its own JSONL file sink
//! (`VG_REFUSALS_FILE`) and is mirrored here so restarts do not lose the
//! in-memory copy.

use crate::netting::{BufferedIntent, NettingEngine};
use crate::Proxy;
use serde_json::{json, Value};
use std::collections::HashMap;
use vg_core::kernel::{ActionCertificate, AgentState, TxInput, TxKind};
use vg_core::lorentz::{LState, MAX_ACTIONS};
use vg_core::attestation::Ledger;

fn hex(data: &[u8]) -> String {
    let mut s = String::with_capacity(2 + 2 * data.len());
    s.push_str("0x");
    for b in data {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn unhex(s: &str) -> Option<Vec<u8>> {
    let t = s.strip_prefix("0x")?;
    if t.len() % 2 != 0 {
        return None;
    }
    (0..t.len() / 2)
        .map(|i| u8::from_str_radix(&t[2 * i..2 * i + 2], 16).ok())
        .collect()
}

fn unhex20(s: &str) -> Option<[u8; 20]> {
    unhex(s).and_then(|v| v.try_into().ok())
}

fn unhex32(s: &str) -> Option<[u8; 32]> {
    unhex(s).and_then(|v| v.try_into().ok())
}

fn u128_of(v: &Value) -> Option<u128> {
    match v {
        Value::Number(n) => n.as_u64().map(|x| x as u128),
        Value::String(s) => s.parse().ok(),
        _ => None,
    }
}

fn u64_of(v: &Value) -> Option<u64> {
    match v {
        Value::Number(n) => n.as_u64(),
        Value::String(s) => s.parse().ok(),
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

/// The configured state file (None = persistence disabled).
pub fn state_file() -> Option<String> {
    std::env::var("VG_STATE_FILE").ok().filter(|s| !s.is_empty())
}// ------------------------------------------------------------------ save

fn tx_json(tx: &TxInput) -> Value {
    json!({
        "agentId": hex(&tx.agent_id),
        "nonce": tx.nonce.to_string(),
        "deadline": tx.deadline.to_string(),
        "maturity": tx.maturity.to_string(),
        "kind": if matches!(tx.kind, TxKind::PrimeCredit) { "credit" } else { "swap" },
        "router": hex(&tx.router),
        "tokenIn": hex(&tx.token_in),
        "tokenOut": hex(&tx.token_out),
        "amountIn": tx.amount_in_raw.to_string(),
        "minOut": tx.min_out_raw.to_string(),
        "assetsPost": tx.assets_post.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
        "tauPost": tx.tau_post.to_string(),
    })
}

fn cert_json(cert: &ActionCertificate) -> Value {
    json!({
        "signerEpoch": cert.signer_epoch,
        "nonce": cert.nonce.to_string(),
        "deadline": cert.deadline.to_string(),
        "refusalCode": cert.refusal_code,
        "slackBps": cert.slack_bps.to_string(),
        "maxLeverageBps": cert.max_leverage_bps.to_string(),
        "feeBps": cert.fee_bps.to_string(),
        "agentId": hex(&cert.agent_id),
        "prevStateHash": hex(&cert.prev_state_hash),
        "nextStateHash": hex(&cert.next_state_hash),
        "complianceLeaf": hex(&cert.compliance_leaf),
        "volume": cert.volume.to_string(),
        "maturity": cert.maturity.to_string(),
    })
}

fn state_json(st: &AgentState) -> Value {
    let window: Vec<Value> = st.window[..st.window_len]
        .iter()
        .map(|s| {
            json!({
                "assets": s.assets.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
                "tau": s.tau.to_string(),
            })
        })
        .collect();
    json!({
        "nonce": st.nonce.to_string(),
        "stateRoot": hex(&st.state_root),
        "windowLen": st.window_len,
        "window": window,
    })
}

/// Serialize the whole proxy state.
pub fn snapshot_json(proxy: &Proxy) -> Value {
    let mut states = serde_json::Map::new();
    for (agent, st) in &proxy.registry.states {
        states.insert(hex(agent), state_json(st));
    }
    let mut ledgers = serde_json::Map::new();
    for (agent, ledger) in &proxy.ledgers {
        ledgers.insert(
            hex(agent),
            json!({ "leaves": ledger.leaves().iter().map(|l| hex(l)).collect::<Vec<_>>() }),
        );
    }
    let buffer: Vec<Value> = proxy
        .engine
        .buffer_snapshot()
        .iter()
        .map(|b| json!({ "tx": tx_json(&b.tx), "cert": cert_json(&b.cert) }))
        .collect();
    json!({
        "version": 1,
        "chainId": proxy.engine.policy().chain_id,
        "verifyingContract": hex(&proxy.engine.policy().verifying_contract),
        "signerEpoch": proxy.signer_epoch,
        "states": states,
        "ledgers": ledgers,
        "blockVolume": proxy
            .block_volume
            .iter()
            .map(|(b, v)| (b.to_string(), v.to_string()))
            .collect::<HashMap<String, String>>(),
        "refusals": proxy.refusals,
        "buffer": buffer,
        "batchNonce": proxy.engine.next_batch_nonce().to_string(),
        // v0.2 Aevum: the crash-safe WOTS+ cursor — persisted atomically
        // BEFORE any signature is emitted (see net_try_match).
        "pq": match &proxy.pq {
            None => Value::Null,
            Some(pq) => json!({
                "root": hex(&pq.keystore.root),
                "leafIndex": pq.keystore.leaf_cursor.to_string(),
                "epoch": pq.epoch.to_string(),
                "attestor": hex(&pq.attestor),
            }),
        },
    })
}

/// Write the snapshot atomically (tmp file + rename). The path is
/// captured on the proxy at construction time (see `Proxy::state_file`),
/// so a test or operator changing the env mid-flight never redirects
/// another instance's snapshots.
pub fn save(proxy: &Proxy) {
    use std::io::Write;
    let Some(path) = &proxy.state_file else { return };
    let path = path.clone();
    // v0.2: unique tmp name (a second proxy process or a crashed writer
    // can never interleave into the same tmp file) + fsync before the
    // atomic rename, so a crash never leaves a torn or empty snapshot.
    let tmp = format!("{path}.{}.tmp", std::process::id());
    let body = serde_json::to_string_pretty(&snapshot_json(proxy)).unwrap_or_default();
    let wrote = std::fs::File::create(&tmp).and_then(|mut f| {
        f.write_all(body.as_bytes())?;
        f.sync_all()
    });
    match wrote {
        Ok(()) => {
            if let Err(e) = std::fs::rename(&tmp, &path) {
                eprintln!("[vg-proxy] state rename failed: {e}");
            }
        }
        Err(e) => eprintln!("[vg-proxy] state write failed ({tmp}): {e}"),
    }
}

// ------------------------------------------------------------------ load

fn tx_of(v: &Value) -> Option<TxInput> {
    Some(TxInput {
        agent_id: unhex20(v.get("agentId")?.as_str()?)?,
        nonce: u64_of(v.get("nonce")?)?,
        deadline: u64_of(v.get("deadline")?)?,
        maturity: v.get("maturity").and_then(u64_of).unwrap_or(0),
        kind: match v.get("kind").and_then(|k| k.as_str()) {
            Some("credit") => TxKind::PrimeCredit,
            _ => TxKind::Swap,
        },
        router: unhex20(v.get("router")?.as_str()?)?,
        token_in: unhex20(v.get("tokenIn")?.as_str()?)?,
        token_out: unhex20(v.get("tokenOut")?.as_str()?)?,
        amount_in_raw: u128_of(v.get("amountIn")?)?,
        min_out_raw: u128_of(v.get("minOut").unwrap_or(&json!(0)))?,
        assets_post: {
            let arr = v.get("assetsPost")?.as_array()?;
            if arr.len() != 8 {
                return None;
            }
            let mut a = [0i128; 8];
            for (i, x) in arr.iter().enumerate() {
                a[i] = i128_of(x)?;
            }
            a
        },
        tau_post: i128_of(v.get("tauPost")?)?,
    })
}

fn cert_of(v: &Value) -> ActionCertificate {
    let g = |k: &str| v.get(k).cloned().unwrap_or(json!(0));
    ActionCertificate {
        signer_epoch: u64_of(&g("signerEpoch")).unwrap_or(0) as u32,
        nonce: u64_of(&g("nonce")).unwrap_or(0),
        deadline: u64_of(&g("deadline")).unwrap_or(0),
        refusal_code: u64_of(&g("refusalCode")).unwrap_or(0) as u32,
        slack_bps: i128_of(&g("slackBps")).unwrap_or(0) as i64,
        max_leverage_bps: i128_of(&g("maxLeverageBps")).unwrap_or(0) as i64,
        fee_bps: i128_of(&g("feeBps")).unwrap_or(0) as i64,
        agent_id: v
            .get("agentId")
            .and_then(|x| x.as_str())
            .and_then(unhex20)
            .unwrap_or([0; 20]),
        volume: u128_of(&g("volume")).unwrap_or(0),
        maturity: u64_of(&g("maturity")).unwrap_or(0),
        prev_state_hash: v
            .get("prevStateHash")
            .and_then(|x| x.as_str())
            .and_then(unhex32)
            .unwrap_or([0; 32]),
        next_state_hash: v
            .get("nextStateHash")
            .and_then(|x| x.as_str())
            .and_then(unhex32)
            .unwrap_or([0; 32]),
        compliance_leaf: v
            .get("complianceLeaf")
            .and_then(|x| x.as_str())
            .and_then(unhex32)
            .unwrap_or([0; 32]),
    }
}

fn state_of(agent: [u8; 20], v: &Value) -> Option<AgentState> {
    let window_len = v.get("windowLen").and_then(u64_of).unwrap_or(0) as usize;
    if window_len > MAX_ACTIONS {
        return None;
    }
    let mut window = [LState::genesis(); MAX_ACTIONS];
    let arr = v.get("window").and_then(|w| w.as_array())?;
    for (i, w) in arr.iter().take(window_len).enumerate() {
        let assets_arr = w.get("assets").and_then(|a| a.as_array())?;
        if assets_arr.len() != 8 {
            return None;
        }
        let mut assets = [0i128; 8];
        for (k, x) in assets_arr.iter().enumerate() {
            assets[k] = i128_of(x)?;
        }
        window[i] = LState { assets, tau: i128_of(w.get("tau")?)? };
    }
    Some(AgentState {
        agent_id: agent,
        nonce: u64_of(v.get("nonce")?)?,
        state_root: unhex32(v.get("stateRoot")?.as_str()?)?,
        window,
        window_len,
    })
}

/// Why a state file was refused at boot (fail-closed diagnostics).
#[derive(Debug)]
pub enum LoadError {
    /// The persisted PQ root does not match the rebuilt WOTS+ tree (the
    /// VG_PQ_SEED_FILE master seed changed — refusing to sign under a
    /// foreign root).
    PqRootMismatch { path: String, persisted: [u8; 32], rebuilt: [u8; 32] },
    /// Corrupt JSON — the process must NOT start fresh (nonce desync).
    Corrupt(String),
    /// Unknown snapshot version.
    UnknownVersion(String),
    /// Snapshot belongs to another EIP-712 domain.
    WrongDomain(String),
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoadError::Corrupt(p) => {
                write!(f, "state file {p} is not valid JSON — refusing to start (fail-closed)")
            }
            LoadError::UnknownVersion(p) => {
                write!(f, "state file {p} has an unknown version — refusing to start")
            }
            LoadError::WrongDomain(p) => {
                write!(f, "state file {p} belongs to another domain — starting fresh")
            }
            LoadError::PqRootMismatch { path, persisted, rebuilt } => write!(
                f,
                "state file {path} persisted PQ root {} but the VG_PQ_SEED_FILE rebuilds {} —                  refusing to start (fail-closed)",
                crate::hex32_str(&persisted),
                crate::hex32_str(&rebuilt)
            ),
        }
    }
}

/// Load a snapshot into a proxy. v0.2 fail-closed semantics:
///  * missing file / wrong domain → `Ok(false)` (fresh start is safe);
///  * corrupt JSON / unknown version → `Err(..)` — the caller must exit,
///    because silently restarting would desync every tracked agent nonce
///    against the on-chain `agentNonce` chain (crash-recovery integrity).
pub fn load(proxy: &mut Proxy) -> Result<bool, LoadError> {
    let Some(path) = proxy.state_file.clone() else { return Ok(false) };
    let Ok(body) = std::fs::read_to_string(&path) else {
        eprintln!("[vg-proxy] no state file at {path} — starting fresh");
        return Ok(false);
    };
    let Ok(v) = serde_json::from_str::<Value>(&body) else {
        return Err(LoadError::Corrupt(path));
    };
    if v.get("version").and_then(u64_of) != Some(1) {
        return Err(LoadError::UnknownVersion(path));
    }
    // Domain guard: a snapshot from another chain/guard must never load.
    let chain = v.get("chainId").and_then(u64_of).unwrap_or(0);
    let vc = v
        .get("verifyingContract")
        .and_then(|x| x.as_str())
        .and_then(unhex20);
    let policy = proxy.engine.policy().clone();
    if chain != policy.chain_id || vc != Some(policy.verifying_contract) {
        return Err(LoadError::WrongDomain(path));
    }
    let mut states: HashMap<[u8; 20], AgentState> = HashMap::new();
    if let Some(m) = v.get("states").and_then(|s| s.as_object()) {
        for (agent_hex, sv) in m {
            if let Some(agent) = unhex20(agent_hex) {
                if let Some(st) = state_of(agent, sv) {
                    states.insert(agent, st);
                }
            }
        }
    }
    let mut ledgers: HashMap<[u8; 20], Ledger> = HashMap::new();
    if let Some(m) = v.get("ledgers").and_then(|s| s.as_object()) {
        for (agent_hex, lv) in m {
            let Some(agent) = unhex20(agent_hex) else { continue };
            let mut ledger = Ledger::new();
            if let Some(leaves) = lv.get("leaves").and_then(|l| l.as_array()) {
                for leaf in leaves {
                    if let Some(bytes) = leaf.as_str().and_then(unhex32) {
                        ledger.append(bytes);
                    }
                }
            }
            ledgers.insert(agent, ledger);
        }
    }
    let mut block_volume: HashMap<u64, u128> = HashMap::new();
    if let Some(m) = v.get("blockVolume").and_then(|s| s.as_object()) {
        for (b, vol) in m {
            if let (Some(b), Some(vol)) = (b.parse::<u64>().ok(), vol.as_str().and_then(|x| x.parse().ok())) {
                block_volume.insert(b, vol);
            }
        }
    }
    let refusals: Vec<String> = v
        .get("refusals")
        .and_then(|r| r.as_array())
        .map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect())
        .unwrap_or_default();
    let mut buffer: Vec<BufferedIntent> = Vec::new();
    if let Some(arr) = v.get("buffer").and_then(|b| b.as_array()) {
        for entry in arr {
            if let Some(tx) = entry.get("tx").and_then(tx_of) {
                buffer.push(BufferedIntent { tx, cert: entry.get("cert").map(cert_of).unwrap_or(cert_of(&json!(0))) });
            }
        }
    }
    let batch_nonce = v
        .get("batchNonce")
        .and_then(|b| b.as_str().and_then(|x| x.parse().ok()).or_else(|| u64_of(b)))
        .unwrap_or(0);
    proxy.engine = NettingEngine::restore(policy, buffer, batch_nonce);
    proxy.registry.states = states;
    proxy.ledgers = ledgers;
    proxy.block_volume = block_volume;
    proxy.refusals = refusals;
    // v0.2: restore the crash-safe WOTS+ cursor. Fail-closed on a root
    // mismatch (the master seed changed — never sign under a foreign
    // root). A cursor at the cap aborts (epoch rotation required).
    if let (Some(pqv), Some(pq)) = (v.get("pq"), proxy.pq.as_mut()) {
        if !pqv.is_null() {
            let persisted = pqv
                .get("root")
                .and_then(|x| x.as_str())
                .and_then(unhex32);
            if persisted != Some(pq.keystore.root) {
                return Err(LoadError::PqRootMismatch {
                    path,
                    persisted: persisted.unwrap_or([0; 32]),
                    rebuilt: pq.keystore.root,
                });
            }
            pq.keystore.leaf_cursor = u64_of(pqv.get("leafIndex").unwrap_or(&Value::Null))
                .or_else(|| pqv.get("leafIndex").and_then(|x| x.as_str()).and_then(|s| s.parse().ok()))
                .unwrap_or(0);
            if let Some(epoch) = pqv.get("epoch").and_then(|x| x.as_str()).and_then(|s| s.parse().ok()) {
                pq.epoch = epoch;
            }
            if pq.keystore.leaf_cursor >= vg_core::pq_wots::XMSS_LEAVES {
                eprintln!(
                    "[vg-proxy] FATAL: persisted PQ cursor exhausted ({} leaves) — rotate the PQ epoch",
                    pq.keystore.leaf_cursor
                );
                std::process::exit(1);
            }
        }
    }
    eprintln!(
        "[vg-proxy] state restored from {path}: {} agents, {} buffered intents, batch nonce {}",
        proxy.registry.states.len(),
        proxy.engine.buffered(),
        batch_nonce
    );
    Ok(true)
}
