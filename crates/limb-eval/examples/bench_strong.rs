//! Reproducible strong-reduction & census benchmark harness for `limb-eval`.
//!
//! Usage:
//!   cargo run --release -p limb-eval --example bench_strong -- <path-to-tests> [trials]
//!   cargo run --release -p limb-eval --example bench_strong -- --census [len]

use limb_codec::{blc, lid, Limits, Node, Status};
use limb_eval::{batch, Engine};
use std::env;
use std::fs;
use std::time::Instant;

fn bench_corpus(path: &str, trials: usize) {
    let raw = fs::read_to_string(path).expect("failed to read BLC test file");
    let cases: Vec<(&str, &str)> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let pair = l.split_once(": ").map_or(l, |(_, rest)| rest);
            if let Some((src, dst)) = pair.split_once(" - ") {
                (src.trim(), dst.trim())
            } else {
                let mut it = pair.split_whitespace();
                let src = it.next().expect("missing source BLC");
                let dst = it.next().expect("missing expected BLC");
                (src, dst)
            }
        })
        .collect();
    println!("Corpus: {path} ({} cases, {trials} trials)", cases.len());

    let limits = Limits {
        context: 0,
        steps: u64::MAX,
        nodes: 100_000,
    };

    // 1. Direct tree / BLC (`auto` mode — Engine::normalize_tree)
    let mut engine = Engine::default();
    let mut tree: Vec<Node> = Vec::new();
    let mut out: Vec<Node> = Vec::new();
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut text = String::new();

    let mut auto_times_ms = Vec::with_capacity(trials);
    let mut exact_beta = 0usize;
    let mut total_steps = 0u128;
    for t in 0..trials {
        exact_beta = 0;
        total_steps = 0;
        let t0 = Instant::now();
        for &(src, expected) in &cases {
            blc::parse_into(src.as_bytes(), &mut tree, &mut pending).expect("valid BLC");
            let (status, steps) = engine
                .normalize_tree(&tree, limits, &mut out)
                .expect("eval succeeded");
            if status == Status::Normal {
                blc::format_into(&out, &mut text).expect("format BLC");
                if text == expected {
                    exact_beta += 1;
                }
            }
            total_steps += u128::from(steps);
        }
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        if t < trials {
            auto_times_ms.push(ms);
        }
    }
    auto_times_ms.sort_by(|a, b| a.total_cmp(b));
    let auto_median = auto_times_ms[auto_times_ms.len() / 2];
    println!(
        "  auto (direct tree): {exact_beta}/{} exact beta | median {auto_median:.2} ms (min {:.2} ms) | logical steps = {total_steps}",
        cases.len(),
        auto_times_ms[0],
    );

    // 2. Codec profile (encode + decode across all cases)
    let mut enc_ns = 0u128;
    let mut dec_ns = 0u128;
    let mut roundtrip_ok = 0usize;
    for &(src, _) in &cases {
        blc::parse_into(src.as_bytes(), &mut tree, &mut pending).expect("valid BLC");
        let t0 = Instant::now();
        let rank = lid::encode(&tree, 0).expect("encode LID");
        enc_ns += t0.elapsed().as_nanos();
        let t1 = Instant::now();
        rank.decode(0, &mut out).expect("decode LID");
        dec_ns += t1.elapsed().as_nanos();
        if tree == out {
            roundtrip_ok += 1;
        }
    }
    println!(
        "  codec roundtrip:    {roundtrip_ok}/{} exact | encode {:.2} ms | decode {:.2} ms",
        cases.len(),
        enc_ns as f64 / 1e6,
        dec_ns as f64 / 1e6,
    );

    // 3. LID mode (BLC -> LID -> Engine::normalize -> BLC)
    let t0 = Instant::now();
    let mut lid_exact = 0usize;
    let mut lid_steps = 0u128;
    for &(src, expected) in &cases {
        blc::parse_into(src.as_bytes(), &mut tree, &mut pending).expect("valid BLC");
        let rank = lid::encode(&tree, 0).expect("encode LID");
        let row = engine.normalize(&rank, limits).expect("normalize LID");
        if row.status == Status::Normal {
            row.rank
                .as_ref()
                .expect("normal rank")
                .decode(0, &mut out)
                .expect("decode normal");
            blc::format_into(&out, &mut text).expect("format normal");
            if text == expected {
                lid_exact += 1;
            }
        }
        lid_steps += u128::from(row.steps);
    }
    let lid_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  lid  (via BigUint): {lid_exact}/{} exact beta | total {lid_ms:.2} ms | logical steps = {lid_steps}",
        cases.len(),
    );
}

fn bench_census(len: usize) {
    let limits = Limits {
        context: 0,
        steps: 256,
        nodes: 4096,
    };
    let t0 = Instant::now();
    let counts = batch::counts(0, len, limits, batch::Mode::Parallel).expect("census");
    let elapsed = t0.elapsed().as_secs_f64();
    let rate = len as f64 / elapsed / 1e6;
    println!(
        "Census [0, {len}) (steps=256, nodes=4096): {counts:?} in {:.3} s ({rate:.2} M LID/s)",
        elapsed
    );
}

fn dump_oracle(count: u64) {
    let mut engine = Engine::default();
    let mut tree = Vec::new();
    let mut blc_src = String::new();
    let mut blc_nf = String::new();
    let limits = Limits {
        context: 0,
        steps: 64,
        nodes: 4096,
    };
    for n in 0..count {
        lid::decode(n, 0, &mut tree).expect("decode");
        blc::format_into(&tree, &mut blc_src).expect("format");
        let step1 = engine.step(&limb_codec::Rank::Small(n), 0).expect("step");
        let step_str = match step1 {
            None => "-".to_owned(),
            Some(r) => r.to_biguint().to_string(),
        };
        let row = engine
            .normalize(&limb_codec::Rank::Small(n), limits)
            .expect("norm");
        let nf_str = if row.status == Status::Normal {
            row.rank.as_ref().unwrap().decode(0, &mut tree).unwrap();
            blc::format_into(&tree, &mut blc_nf).unwrap();
            blc_nf.as_str()
        } else {
            "-"
        };
        println!(
            "{n} {blc_src} {step_str} {:?} {} {nf_str}",
            row.status, row.steps
        );
    }
}

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("--census") => {
            let len: usize = args
                .next()
                .map(|s| s.parse().expect("valid len"))
                .unwrap_or(10_000_000);
            bench_census(len);
        }
        Some("--oracle-dump") => {
            let count: u64 = args
                .next()
                .map(|s| s.parse().expect("valid count"))
                .unwrap_or(2048);
            dump_oracle(count);
        }
        Some(path) => {
            let trials: usize = args
                .next()
                .map(|s| s.parse().expect("valid trials"))
                .unwrap_or(7);
            bench_corpus(path, trials);
        }
        None => {
            eprintln!(
                "Usage: bench_strong <corpus-path> [trials] | --census [len] | --oracle-dump [count]"
            );
            std::process::exit(1);
        }
    }
}
