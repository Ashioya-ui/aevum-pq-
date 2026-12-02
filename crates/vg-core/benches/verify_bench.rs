//! Criterion benchmark — `verify_tx()` with the full `lorentz.rs` check set
//! enabled. Acceptance: p99 < 10 µs.
//!
//! In addition to the Criterion measurement loops below, a direct p99
//! percentile measurement is printed, since Criterion's own summary
//! reports mean/median. Run with:
//!
//! ```text
//! cargo bench -p vg-core
//! ```

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use vg_core::kernel::{
    verify_tx, AgentState, Decision, TxInput, TxKind, CERT_TAUS, CERT_TRAJECTORY,
};
use vg_core::lorentz::SCALE;
use vg_core::policy::Policy;

const AGENT: [u8; 20] = [0x42; 20];

fn bench_policy() -> Policy {
    Policy::compile(
        84532,
        [0x42; 20],
        4 * SCALE,  // ε = 4
        5 * SCALE,  // τ_H = 5
        &[[0x11; 20], [0x22; 20], [0x33; 20]],
        &[[0xa0; 20], [0xb0; 20], [0xc0; 20]],
        16,
        1_000_000 * 10u128.pow(18),
        10_000 * 10u128.pow(18),
        50_000 * 10u128.pow(18),
    )
    .expect("policy")
}

fn trajectory_tx(k: usize) -> TxInput {
    TxInput {
        agent_id: AGENT,
        nonce: k as u64,
        deadline: u64::MAX,
        kind: TxKind::Swap,
        router: [0x11; 20],
        token_in: [0xa0; 20],
        token_out: [0xb0; 20],
        amount_in_raw: 10u128.pow(18),
        min_out_raw: 9 * 10u128.pow(17),
        assets_post: CERT_TRAJECTORY[k],
        tau_post: CERT_TAUS[k],
    }
}

fn deep_state() -> AgentState {
    // The worst case for the C5 halfspace loop: a 15-state certified
    // trajectory window (14 adjacent-pair checks per append).
    let policy = bench_policy();
    let mut state = AgentState::genesis(AGENT);
    for k in 0..CERT_TRAJECTORY.len() - 1 {
        let t = trajectory_tx(k);
        match verify_tx(&policy, &state, &t, 0, 7) {
            Decision::Accept(cert) => {
                vg_core::kernel::apply_accept(&mut state, &t, &cert).unwrap();
            }
            Decision::Refuse(r) => panic!("setup refused at {k}: {r:?}"),
        }
    }
    state
}

fn bench_verify(c: &mut Criterion) {
    let policy = bench_policy();
    let state = deep_state();
    let good = trajectory_tx(CERT_TRAJECTORY.len() - 1);
    let bad_cone = {
        let mut t = trajectory_tx(CERT_TRAJECTORY.len() - 1);
        // Push the portfolio far outside the solvency cone.
        t.assets_post = [5 * SCALE, 0, 0, 0, 0, 0, 0, 0];
        t
    };

    let mut group = c.benchmark_group("verify_tx");
    group.throughput(criterion::Throughput::Elements(1));
    group.bench_function(BenchmarkId::new("accept_deep_window", "14pairs"), |b| {
        b.iter(|| verify_tx(&policy, &state, &good, 0, 7))
    });
    group.bench_function(BenchmarkId::new("refuse_cone", "fail_closed"), |b| {
        b.iter(|| verify_tx(&policy, &state, &bad_cone, 0, 7))
    });
    group.finish();

    // Direct p99 measurement: 200k samples of the worst-case accept path.
    let samples: usize = 200_000;
    let mut durations = Vec::with_capacity(samples);
    let state = deep_state();
    let good = trajectory_tx(CERT_TRAJECTORY.len() - 1);
    for _ in 0..samples {
        let t0 = std::time::Instant::now();
        let d = verify_tx(&policy, &state, &good, 0, 7);
        let dt = t0.elapsed();
        durations.push(dt.as_nanos() as u64);
        std::hint::black_box(&d);
    }
    durations.sort_unstable();
    let at = |q: f64| durations[(q * (samples - 1) as f64) as usize];
    println!("\n[p99-check] verify_tx (deep window, accept path) over {samples} runs:");
    println!("[p99-check]   p50  = {:>6} ns", at(0.50));
    println!("[p99-check]   p95  = {:>6} ns", at(0.95));
    println!(
        "[p99-check]   p99  = {:>6} ns  ({:.3} µs)",
        at(0.99),
        at(0.99) as f64 / 1000.0
    );
    println!("[p99-check]   p999 = {:>6} ns", at(0.999));
    println!("[p99-check]   max  = {:>6} ns", durations[samples - 1]);
    assert!(
        at(0.99) < 10_000,
        "acceptance criterion: verify_tx p99 < 10 µs (got {} ns)",
        at(0.99)
    );
}

criterion_group!(benches, bench_verify);
criterion_main!(benches);
