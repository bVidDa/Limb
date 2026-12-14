//! Exact Solomonoff universal prior `m(x)`, prefix Kolmogorov complexity `K(x)`,
//! and Levin speed prior `S(x)` over closed BLC programs in exact `u128` (`2^{-128}`)
//! and arbitrary-precision rational arithmetic — zero floats.

use crate::census::CensusConfig;
use crate::enum_blc::{blc_width, enumerate_prefix, split_prefixes, MAX_BLC_BITS};
use limb_codec::{blc, Node, Status};
use limb_eval::machine::Machine;
use num_bigint::BigUint;
use num_integer::Integer;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use smallvec::SmallVec;
use std::collections::HashMap;

/// Exact reduced non-negative rational `num / den`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactRatio {
    pub num: BigUint,
    pub den: BigUint,
}

impl ExactRatio {
    /// Construct a reduced exact rational from a `Q0.128` fixed-point value `v / 2^128`.
    pub fn from_q128(v: u128) -> Self {
        if v == 0 {
            return Self {
                num: BigUint::ZERO,
                den: BigUint::from(1u8),
            };
        }
        let tz = v.trailing_zeros() as usize;
        let num = BigUint::from(v >> tz);
        let den = BigUint::from(1u8) << (128 - tz);
        let g = num.gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }
}

/// Exact AIT statistics for a single normal form `x` over closed BLC programs `|p| <= max_bits`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolomonoffEntry {
    pub nf_blc: String,
    pub nf_bits: usize,
    pub k_bits: usize,
    pub min_program_blc: String,
    pub count: u64,
    pub prior_q128: u128,
    pub speed_prior_lo_q128: u128,
    pub speed_prior_hi_q128: u128,
    pub min_levin_kt: usize,
}

impl SolomonoffEntry {
    /// Exact reduced rational representation of `m(x)`.
    pub fn prior_ratio(&self) -> ExactRatio {
        ExactRatio::from_q128(self.prior_q128)
    }
}

/// Aggregated Solomonoff / Kolmogorov / Levin distribution over `4..=max_bits`.
#[derive(Clone, Debug)]
pub struct SolomonoffReport {
    pub max_bits: usize,
    pub total_programs: u64,
    pub total_normal: u64,
    pub total_distinct: usize,
    pub total_mass_q128: u128,
    pub compressed_count: usize,
    pub entries: Vec<SolomonoffEntry>,
}

type NfKey = SmallVec<[(u64, u64); 16]>;

struct Acc {
    nf_nodes: SmallVec<[Node; 16]>,
    nf_bits: usize,
    k_bits: usize,
    min_prog: SmallVec<[Node; 16]>,
    count: u64,
    prior_q128: u128,
    speed_lo_q128: u128,
    speed_hi_q128: u128,
    min_levin_kt: usize,
}

#[inline]
fn nf_key(nf: &[Node]) -> NfKey {
    nf.iter().map(|n| (n.k, n.v)).collect()
}

#[inline]
fn ceil_log2(n: u64) -> usize {
    if n <= 1 {
        0
    } else {
        (u64::BITS - (n - 1).leading_zeros()) as usize
    }
}

fn record(map: &mut HashMap<NfKey, Acc>, nf: &[Node], prog: &[Node], prog_bits: usize, steps: u64) {
    let weight = 1u128 << (128 - prog_bits);
    let denom = u128::from(steps) + 1;
    let speed_lo = weight / denom;
    let speed_hi = weight.div_ceil(denom);
    let kt = prog_bits + ceil_log2(steps.saturating_add(1));
    let key = nf_key(nf);

    if let Some(acc) = map.get_mut(&key) {
        acc.count += 1;
        acc.prior_q128 += weight;
        acc.speed_lo_q128 += speed_lo;
        acc.speed_hi_q128 += speed_hi;
        if kt < acc.min_levin_kt {
            acc.min_levin_kt = kt;
        }
        if prog_bits < acc.k_bits {
            acc.k_bits = prog_bits;
            acc.min_prog.clear();
            acc.min_prog.extend_from_slice(prog);
        }
    } else {
        map.insert(
            key,
            Acc {
                nf_nodes: SmallVec::from_slice(nf),
                nf_bits: blc_width(nf) as usize,
                k_bits: prog_bits,
                min_prog: SmallVec::from_slice(prog),
                count: 1,
                prior_q128: weight,
                speed_lo_q128: speed_lo,
                speed_hi_q128: speed_hi,
                min_levin_kt: kt,
            },
        );
    }
}

fn merge_maps(dst: &mut HashMap<NfKey, Acc>, src: HashMap<NfKey, Acc>) {
    for (k, v) in src {
        if let Some(acc) = dst.get_mut(&k) {
            acc.count += v.count;
            acc.prior_q128 += v.prior_q128;
            acc.speed_lo_q128 += v.speed_lo_q128;
            acc.speed_hi_q128 += v.speed_hi_q128;
            if v.min_levin_kt < acc.min_levin_kt {
                acc.min_levin_kt = v.min_levin_kt;
            }
            if v.k_bits < acc.k_bits {
                acc.k_bits = v.k_bits;
                acc.min_prog = v.min_prog;
            }
        } else {
            dst.insert(k, v);
        }
    }
}

/// Maximum BLC bit length supported by exact `Q0.128` Solomonoff weighting (`1u128 << (128 - L)`).
pub const MAX_SOLOMONOFF_BITS: usize = 127;

/// Compute exact bounded Solomonoff prior `m(x)`, Kolmogorov complexity `K(x)`, and Levin
/// speed prior `S(x)` over all closed BLC programs of length `4..=max_bits`.
/// If `top_k > 0`, returns only the top `top_k` normal forms ranked by `m(x)` (descending).
pub fn solomonoff_distribution(
    max_bits: usize,
    top_k: usize,
    cfg: CensusConfig,
) -> SolomonoffReport {
    if !(4..=MAX_SOLOMONOFF_BITS.min(MAX_BLC_BITS)).contains(&max_bits) {
        return SolomonoffReport {
            max_bits,
            total_programs: 0,
            total_normal: 0,
            total_distinct: 0,
            total_mass_q128: 0,
            compressed_count: 0,
            entries: Vec::new(),
        };
    }

    let mut global_map: HashMap<NfKey, Acc> = HashMap::new();
    let mut total_programs = 0u64;
    let mut total_normal = 0u64;

    for bits in 4..=max_bits {
        let tasks = if cfg.parallel {
            split_prefixes(bits, cfg.target_tasks)
        } else {
            split_prefixes(bits, 1)
        };
        if tasks.is_empty() {
            continue;
        }
        let run_chunk = |state: &crate::enum_blc::PrefixState| -> (u64, u64, HashMap<NfKey, Acc>) {
            let mut machine = Machine::default();
            let mut out = Vec::with_capacity(64);
            let mut local: HashMap<NfKey, Acc> = HashMap::new();
            let mut progs = 0u64;
            let mut norms = 0u64;
            enumerate_prefix(state, &mut |tree, has_redex| {
                progs += 1;
                if !has_redex {
                    norms += 1;
                    record(&mut local, tree, tree, bits, 0);
                    return;
                }
                if let Some((Status::Normal, steps)) =
                    machine.run(tree, 0, cfg.steps, cfg.nodes, &mut out)
                {
                    norms += 1;
                    record(&mut local, &out, tree, bits, steps);
                }
            });
            (progs, norms, local)
        };

        #[cfg(not(target_arch = "wasm32"))]
        let partials: Vec<_> = if cfg.parallel && tasks.len() > 1 {
            tasks.par_iter().map(run_chunk).collect()
        } else {
            tasks.iter().map(run_chunk).collect()
        };
        #[cfg(target_arch = "wasm32")]
        let partials: Vec<_> = tasks.iter().map(run_chunk).collect();

        for (p, n, local) in partials {
            total_programs += p;
            total_normal += n;
            merge_maps(&mut global_map, local);
        }
    }

    let total_distinct = global_map.len();
    let mut total_mass_q128 = 0u128;
    let mut compressed_count = 0usize;
    let mut items: Vec<(NfKey, Acc)> = Vec::with_capacity(total_distinct);
    for (k, v) in global_map {
        total_mass_q128 += v.prior_q128;
        if v.k_bits < v.nf_bits {
            compressed_count += 1;
        }
        items.push((k, v));
    }

    items.sort_by(|a, b| {
        b.1.prior_q128
            .cmp(&a.1.prior_q128)
            .then_with(|| a.1.k_bits.cmp(&b.1.k_bits))
            .then_with(|| a.1.nf_bits.cmp(&b.1.nf_bits))
    });
    if top_k > 0 && items.len() > top_k {
        items.truncate(top_k);
    }

    let entries = items
        .into_iter()
        .map(|(_, acc)| SolomonoffEntry {
            nf_blc: blc::format_blc(&acc.nf_nodes).unwrap_or_default(),
            nf_bits: acc.nf_bits,
            k_bits: acc.k_bits,
            min_program_blc: blc::format_blc(&acc.min_prog).unwrap_or_default(),
            count: acc.count,
            prior_q128: acc.prior_q128,
            speed_prior_lo_q128: acc.speed_lo_q128,
            speed_prior_hi_q128: acc.speed_hi_q128,
            min_levin_kt: acc.min_levin_kt,
        })
        .collect();

    SolomonoffReport {
        max_bits,
        total_programs,
        total_normal,
        total_distinct,
        total_mass_q128,
        compressed_count,
        entries,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solomonoff_top_term_is_identity_and_detects_first_compression() {
        let rep = solomonoff_distribution(21, 10, CensusConfig::default());
        assert_eq!(rep.entries[0].nf_blc, "0010");
        assert_eq!(rep.entries[0].k_bits, 4);
        assert_eq!(rep.entries[0].min_levin_kt, 4);
        assert!(rep.entries[0].prior_q128 > (1u128 << 124));
        assert!(rep.entries[0].speed_prior_lo_q128 <= rep.entries[0].speed_prior_hi_q128);
        assert!(rep.entries[0].speed_prior_hi_q128 <= rep.entries[0].prior_q128);
        // First BLC compression occurs at 21 bits (22-bit normal form produced by 21-bit program).
        assert!(rep.compressed_count >= 1);
    }

    #[test]
    fn rejects_bits_above_127_without_shift_panic() {
        let rep = solomonoff_distribution(128, 10, CensusConfig::default());
        assert_eq!(rep.total_programs, 0);
        assert!(rep.entries.is_empty());
    }
}
