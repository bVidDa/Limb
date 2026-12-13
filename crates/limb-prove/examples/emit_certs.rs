//! Emit real Lean 4.36.0 normalization (`N`) and divergence (`C`) certificates for
//! census exceptions and golden witnesses, ready for live verification by `lean/Verify.lean`.
//!
//! Usage:
//!   cargo run --release -p limb-prove --example emit_certs -- <out-file> [limit]

use limb_codec::Limits;
use limb_eval::batch;
use limb_prove::cert::{prove_normal, CertBatch};
use limb_prove::trap::prove_divergence;
use std::env;
use std::fs;
use std::time::Instant;

fn main() {
    let mut args = env::args().skip(1);
    let out_path = args
        .next()
        .unwrap_or_else(|| "target/lean/certs_sample.txt".to_owned());
    let limit: usize = args
        .next()
        .map(|s| s.parse().expect("valid limit"))
        .unwrap_or(100_000);

    let t0 = Instant::now();
    let scan = batch::scan(
        0,
        limit,
        Limits {
            context: 0,
            steps: 256,
            nodes: 4096,
        },
        true,
    )
    .expect("scan failed");
    let mut batch = CertBatch::default();

    // Include first 64 normalizing LIDs as positive N-witnesses too.
    for lid in 0..64u64 {
        if let Some(cert) = prove_normal(lid, 64, 512) {
            batch.normals.push(cert);
        }
    }

    let mut unproved = 0usize;
    for (lid, _) in &scan.exceptions {
        if let Some(div) = prove_divergence(*lid, 4, 8, 16_384) {
            batch.divergences.push(div);
        } else if let Some(norm) = prove_normal(*lid, 4096, 8192) {
            batch.normals.push(norm);
        } else {
            unproved += 1;
        }
    }
    // Also ensure golden periodic witness 735273 is included when limit > 735273.
    if limit > 735_273
        && !batch.divergences.iter().any(|c| c.lid == 735_273)
        && !batch.normals.iter().any(|c| c.lid == 735_273)
    {
        if let Some(div) = prove_divergence(735_273, 4, 8, 16_384) {
            batch.divergences.push(div);
        }
    }

    let text = batch.format_lean().expect("valid sorted certificate batch");
    if let Some(parent) = std::path::Path::new(&out_path).parent() {
        fs::create_dir_all(parent).expect("create output dir");
    }
    fs::write(&out_path, &text).expect("write cert file");
    println!(
        "Emitted {} certificates ({} divergence, {} normal, {} unproved of {} exceptions) in {:.3} s -> {out_path}",
        batch.total(),
        batch.divergences.len(),
        batch.normals.len(),
        unproved,
        scan.exceptions.len(),
        t0.elapsed().as_secs_f64(),
    );
}
