//! Reproducible benchmark for `limb-index` (`InverseIndex` 1M build + 1M minimum lookups,
//! plus `extract::best_expansions` on 20k closed ranks).

use limb_codec::Rank;
use limb_index::{best_expansions, InverseIndex};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    let t0 = Instant::now();
    let table = InverseIndex::new(0, 1_000_000).expect("build inverse index");
    let build_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    let mut found = 0usize;
    for n in 0..1_000_000u64 {
        found += usize::from(black_box(table.minimum(&Rank::Small(n))).is_some());
    }
    let lookup_ms = t1.elapsed().as_secs_f64() * 1000.0;
    println!(
        "InverseIndex [0, 1M): {} edges ({} distinct, {} big, {:.1} MiB) | build {:.2} ms | 1M min lookups {:.2} ms ({found} hits)",
        table.edges(),
        table.distinct(),
        table.big_edges(),
        table.storage_bytes() as f64 / (1024.0 * 1024.0),
        build_ms,
        lookup_ms,
    );

    let targets: Vec<Rank> = (0..20_000).map(Rank::Small).collect();
    let t2 = Instant::now();
    let exps = best_expansions(&targets, 1_000_000).expect("extract");
    let extract_ms = t2.elapsed().as_secs_f64() * 1000.0;
    let hits = exps.iter().filter(|x| x.is_some()).count();
    println!(
        "extract::best_expansions [0, 20k): {hits}/20000 strictly smaller predecessors in {:.2} ms",
        extract_ms,
    );
}
