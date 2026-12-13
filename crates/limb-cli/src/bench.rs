//! Reproducible benchmark subcommands for the `limb` CLI.

use limb_codec::{blc, lid, Limits, Node, Rank, Status};
use limb_eval::{batch, Engine};
use limb_index::{best_expansions, InverseIndex};
use std::fs;
use std::hint::black_box;
use std::time::Instant;

pub fn bench_corpus(path: &str, trials: usize) -> Result<(), String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("failed to read {path}: {e}"))?;
    let cases: Vec<(&str, &str)> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let pair = l.split_once(": ").map_or(l, |(_, rest)| rest);
            if let Some((src, dst)) = pair.split_once(" - ") {
                (src.trim(), dst.trim())
            } else {
                let mut it = pair.split_whitespace();
                (it.next().unwrap_or(""), it.next().unwrap_or(""))
            }
        })
        .collect();
    println!("Corpus: {path} ({} cases, {trials} trials)", cases.len());
    let limits = Limits {
        context: 0,
        steps: u64::MAX,
        nodes: 100_000,
    };
    let mut engine = Engine::default();
    let mut tree: Vec<Node> = Vec::new();
    let mut out: Vec<Node> = Vec::new();
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut text = String::new();

    let mut times = Vec::with_capacity(trials.max(1));
    let mut exact = 0usize;
    let mut total_steps = 0u128;
    for _ in 0..trials.max(1) {
        exact = 0;
        total_steps = 0;
        let t0 = Instant::now();
        for &(src, expected) in &cases {
            blc::parse_into(src.as_bytes(), &mut tree, &mut pending)
                .ok_or_else(|| format!("invalid BLC in {path}"))?;
            let (status, steps) = engine
                .normalize_tree(&tree, limits, &mut out)
                .ok_or("evaluation overflow")?;
            if status == Status::Normal {
                blc::format_into(&out, &mut text).ok_or("BLC format error")?;
                if text == expected {
                    exact += 1;
                }
            }
            total_steps += u128::from(steps);
        }
        times.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    times.sort_by(f64::total_cmp);
    println!(
        "  auto (direct tree): {exact}/{} exact beta | median {:.2} ms (min {:.2} ms) | logical steps = {total_steps}",
        cases.len(),
        times[times.len() / 2],
        times[0],
    );

    let mut enc_ns = 0u128;
    let mut dec_ns = 0u128;
    let mut rt_ok = 0usize;
    for &(src, _) in &cases {
        blc::parse_into(src.as_bytes(), &mut tree, &mut pending).ok_or("invalid BLC")?;
        let t0 = Instant::now();
        let rank = lid::encode(&tree, 0).ok_or("LID encode overflow")?;
        enc_ns += t0.elapsed().as_nanos();
        let t1 = Instant::now();
        rank.decode(0, &mut out).ok_or("LID decode overflow")?;
        dec_ns += t1.elapsed().as_nanos();
        if tree == out {
            rt_ok += 1;
        }
    }
    println!(
        "  codec roundtrip:    {rt_ok}/{} exact | encode {:.2} ms | decode {:.2} ms",
        cases.len(),
        enc_ns as f64 / 1e6,
        dec_ns as f64 / 1e6,
    );
    Ok(())
}

pub fn bench_census(len: usize) -> Result<(), String> {
    let limits = Limits {
        context: 0,
        steps: 256,
        nodes: 4096,
    };
    let t0 = Instant::now();
    let counts = batch::counts(0, len, limits, batch::Mode::Parallel).ok_or("census overflow")?;
    let secs = t0.elapsed().as_secs_f64();
    println!(
        "Census [0, {len}) (steps=256, nodes=4096): {counts:?} in {secs:.3} s ({:.2} M LID/s)",
        len as f64 / secs / 1e6,
    );
    Ok(())
}

pub fn bench_index() -> Result<(), String> {
    let t0 = Instant::now();
    let table = InverseIndex::new(0, 1_000_000).map_err(str::to_owned)?;
    let build_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t1 = Instant::now();
    let mut hits = 0usize;
    for n in 0..1_000_000u64 {
        hits += usize::from(black_box(table.minimum(&Rank::Small(n))).is_some());
    }
    let lookup_ms = t1.elapsed().as_secs_f64() * 1000.0;
    println!(
        "InverseIndex [0, 1M): {} edges ({} distinct, {:.1} MiB) | build {build_ms:.2} ms | 1M min lookups {lookup_ms:.2} ms ({hits} hits)",
        table.edges(),
        table.distinct(),
        table.storage_bytes() as f64 / (1024.0 * 1024.0),
    );
    let targets: Vec<Rank> = (0..20_000).map(Rank::Small).collect();
    let t2 = Instant::now();
    let exps = best_expansions(&targets, 1_000_000).map_err(|e| format!("{e:?}"))?;
    let found = exps.iter().filter(|x| x.is_some()).count();
    println!(
        "extract::best_expansions [0, 20k): {found}/20000 in {:.2} ms",
        t2.elapsed().as_secs_f64() * 1000.0,
    );
    Ok(())
}
