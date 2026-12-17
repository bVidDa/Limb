//! High-throughput compact Tier-1 certificate records and dead-outer-lambda lifting helpers
//! for large BLC censuses (43-45+ bits).
//!
//! Pure Rust, zero floating-point operations, `wasm32-unknown-unknown` compatible.

use crate::certs::BlcCert;
use limb_codec::{Node, APP};
use limb_prove::extended_tables::extended_tables;
use limb_prove::fast::{Plan, Scratch, TableProof};
use limb_prove::tables::{self, format_lean_table, Table};
use limb_prove::trap::ProofKind;
use smallvec::SmallVec;
use std::sync::OnceLock;

/// Compact 16-byte Tier-1 divergent certificate record for BLC terms up to `64` bits.
///
/// Defers ASCII `format_blc` allocation until final output emission, slashing Phase-A
/// survivor memory by >25-50x on 43-45 bit exhaustive censuses:
/// - `bits_packed`: MSB-first packed BLC bitstring (bit 0 of the term is at bit `len - 1`).
/// - `len`: exact BLC bit-length (`1..=64`).
/// - `rounds`: complete development rounds (`0..=64`).
/// - `kind`: non-negative table index (`0..2461`) for `ProofKind::Table(idx)`, or negative
///   `-period` (`-64..=-1`) for `ProofKind::Periodic(period)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactBlcCert {
    pub bits_packed: u64,
    pub len: u8,
    pub rounds: u8,
    pub kind: i16,
}

const _: () = assert!(std::mem::size_of::<CompactBlcCert>() == 16);

impl CompactBlcCert {
    /// Pack a closed preorder `Node` slice (`<= 64` bits) and its [`TableProof`] into 16 bytes.
    pub fn from_proof(tree: &[Node], proof: TableProof) -> Option<Self> {
        let (bits_packed, len) = pack_blc_bits(tree)?;
        let rounds = u8::try_from(proof.rounds).ok()?;
        let kind = match proof.kind {
            ProofKind::Table(idx) => i16::try_from(idx).ok()?,
            ProofKind::Periodic(p) => i16::try_from(p).ok()?.checked_neg()?,
        };
        Some(Self {
            bits_packed,
            len,
            rounds,
            kind,
        })
    }

    /// Reconstruct the [`ProofKind`] from `self.kind`.
    #[inline]
    pub fn proof_kind(self) -> ProofKind {
        if self.kind >= 0 {
            ProofKind::Table(self.kind as usize)
        } else {
            ProofKind::Periodic((-self.kind) as usize)
        }
    }

    /// Returns `true` when this certificate is a safe-marking-table proof.
    #[inline]
    pub fn is_table(self) -> bool {
        self.kind >= 0
    }

    /// Returns `true` when this certificate is a periodic complete-development proof.
    #[inline]
    pub fn is_periodic(self) -> bool {
        self.kind < 0
    }

    /// Canonical `(len, bits_packed)` key matching `(blc.len(), blc)` lexicographic order.
    #[inline]
    pub fn sort_key(self) -> (u8, u64) {
        (self.len, self.bits_packed)
    }

    /// Unpack the packed BLC bitstring to ASCII `'0'`/`'1'`.
    pub fn blc_string(self) -> String {
        unpack_blc_bits(self.bits_packed, self.len)
    }

    /// Materialize a full [`BlcCert`] (empty beta paths) for `write_blc_pool` / `BlcVerify.lean`.
    pub fn to_blc_cert(self) -> BlcCert {
        BlcCert {
            blc: self.blc_string(),
            rounds: usize::from(self.rounds),
            kind: self.proof_kind(),
            paths: Vec::new(),
        }
    }

    /// Lift `M` -> `\x. M` (dead outer lambda, `00<bits>`) in O(1) when valid directly under `B`:
    /// periodic proofs or `unit_from1` safe tables with `len + 2 <= 64`.
    pub fn lift_dead_outer(self) -> Option<Self> {
        if self.len > 62 {
            return None;
        }
        let direct = self.kind < 0 || table_is_unit_from1(self.kind as usize);
        direct.then_some(Self {
            bits_packed: self.bits_packed,
            len: self.len + 2,
            rounds: self.rounds,
            kind: self.kind,
        })
    }
}

/// Zero-allocation MSB-first packing of a closed preorder `Node` tree (`<= 64` BLC bits).
pub fn pack_blc_bits(tree: &[Node]) -> Option<(u64, u8)> {
    let mut packed = 0u64;
    let mut len = 0u32;
    let mut depths = SmallVec::<[u64; 32]>::new();
    depths.push(0);
    for &node in tree {
        let d = depths.pop()?.checked_add(node.k)?;
        let lam_bits = u32::try_from(node.k.checked_mul(2)?).ok()?;
        if len + lam_bits > 64 {
            return None;
        }
        if lam_bits > 0 {
            packed = if lam_bits == 64 {
                0
            } else {
                packed << lam_bits
            };
            len += lam_bits;
        }
        if node.v == APP {
            if len + 2 > 64 {
                return None;
            }
            packed = (packed << 2) | 1;
            len += 2;
            depths.push(d);
            depths.push(d);
        } else {
            if node.v >= d {
                return None;
            }
            let ones = u32::try_from(d - node.v).ok()?;
            let var_bits = ones.checked_add(1)?;
            if len + var_bits > 64 {
                return None;
            }
            let ones_mask = (1u64 << ones) - 1;
            packed = if var_bits == 64 {
                ones_mask << 1
            } else {
                (packed << var_bits) | (ones_mask << 1)
            };
            len += var_bits;
        }
    }
    if !depths.is_empty() || len == 0 {
        return None;
    }
    Some((packed, len as u8))
}

/// Unpack an MSB-first packed BLC bitstring of exact length `len <= 64`.
pub fn unpack_blc_bits(bits_packed: u64, len: u8) -> String {
    let n = usize::from(len).min(64);
    let mut out = String::with_capacity(n);
    for shift in (0..n).rev() {
        out.push(if (bits_packed >> shift) & 1 != 0 {
            '1'
        } else {
            '0'
        });
    }
    out
}

/// Inline Phase-A Tier-1 safe-table / periodic complete-development check returning a
/// 16-byte [`CompactBlcCert`] without allocating a survivor `SmallVec<[Node; 16]>` or `String`.
///
/// Returns `None` when `bits > 64`, `bits == 0`, or Tier-1 (`short = true`) does not prove `tree`.
#[inline]
pub fn inline_tier1_check(
    tree: &[Node],
    bits: usize,
    plan: &Plan<'_>,
    scratch: &mut Scratch,
) -> Option<CompactBlcCert> {
    if bits == 0 || bits > 64 {
        return None;
    }
    let proof = scratch.find_nodes(tree, plan, true)?;
    let cert = CompactBlcCert::from_proof(tree, proof)?;
    debug_assert_eq!(usize::from(cert.len), bits);
    Some(cert)
}

/// Returns `true` iff catalog table `orig_idx` (`0..461` curated or `461..2461` extended)
/// satisfies `unit_from1` (mark `1` has only the single universal safe edge `(1, Some(0), 1)`),
/// meaning `Marked R [] M 1` implies `Marked R [] (\x. M) 1` directly without a `BW` wrapper.
pub fn table_is_unit_from1(orig_idx: usize) -> bool {
    static FLAGS: OnceLock<Vec<bool>> = OnceLock::new();
    let flags = FLAGS.get_or_init(|| {
        tables::catalog()
            .iter()
            .chain(extended_tables().iter())
            .map(|tbl| {
                tbl.by_fun
                    .get(1)
                    .is_some_and(|edges| edges.as_slice() == [(Some(0), 1)])
            })
            .collect()
    });
    flags.get(orig_idx).copied().unwrap_or(false)
}

fn is_blc_bits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1')
}

fn extract_cert_blc<'a>(tokens: &[&'a str]) -> Option<&'a str> {
    let tag = *tokens.first()?;
    match tag {
        "B" | "BN" | "BH" | "BR" | "BP" | "BA" | "BU" | "BNR" | "BI" | "BW" | "BCTL" => {
            tokens.get(1).copied().filter(|s| is_blc_bits(s))
        }
        "BS" | "BInd" | "BC" | "BIx" | "BT2" | "BT" | "BLI" | "BRy" => {
            tokens.get(2).copied().filter(|s| is_blc_bits(s))
        }
        "BE" => tokens
            .get(1)
            .copied()
            .filter(|s| is_blc_bits(s))
            .or_else(|| tokens.get(2).copied().filter(|s| is_blc_bits(s))),
        _ => None,
    }
}

fn shift_single_path(path: &str, prefix: &str) -> String {
    if path == "-" || path == "r" {
        prefix.to_owned()
    } else if let Some(rest) = path.strip_prefix('r') {
        format!("r{prefix}{rest}")
    } else {
        format!("{prefix}{path}")
    }
}

fn shift_pre_paths(pre: &str, prefix: &str) -> String {
    if pre == "-" {
        "-".to_owned()
    } else {
        pre.split(',')
            .map(|p| shift_single_path(p, prefix))
            .collect::<Vec<_>>()
            .join(",")
    }
}

/// Lift any single `BlcVerify.lean` certificate line from a closed term `M` to its dead-outer-lambda
/// wrapper `\x^k. M` (`00...<inner>` of target length `bits`, defaulting to `k = 1` dead lambda):
///
/// - When `cert_line` is `B <inner> <rounds> <spec>` with no beta paths and either periodic (`-p`)
///   or a `unit_from1` catalog table index, emits `B 00<inner> <rounds> <spec>` directly.
/// - When `cert_line` is already a `BW` wrapper, flattens the prefix and shifts `pre`/`req`
///   paths under the new outer lambda(s) so `BW` never nests.
/// - For any other certificate (`BH`, `BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, `BI`, `BInd`, `BC`,
///   `BIx`, `BT2`, `BT`, `BE`, `BLI`, `BCTL`, `BRy`, `BN`, or `B` with paths / non-`unit_from1`
///   table), emits `BW 00<inner> - 0 <cert_line>`.
pub fn lift_dead_outer_cert(cert_line: &str, bits: usize) -> String {
    let trimmed = cert_line.trim();
    let tokens: Vec<&str> = trimmed.split_whitespace().collect();
    let Some(inner_blc) = extract_cert_blc(&tokens) else {
        return trimmed.to_owned();
    };
    let dead_lams = if bits > inner_blc.len() && (bits - inner_blc.len()).is_multiple_of(2) {
        (bits - inner_blc.len()) / 2
    } else {
        1
    };
    let prefix_bits = "00".repeat(dead_lams);
    let req_zeros = "0".repeat(dead_lams);

    if tokens[0] == "B" && tokens.len() == 4 {
        let spec = tokens[3];
        let direct =
            spec.starts_with('-') || spec.parse::<usize>().ok().is_some_and(table_is_unit_from1);
        if direct {
            return format!("B {prefix_bits}{inner_blc} {} {spec}", tokens[2]);
        }
    }

    if tokens[0] == "BW" && tokens.len() >= 5 {
        let pre = shift_pre_paths(tokens[2], &req_zeros);
        let req = shift_single_path(tokens[3], &req_zeros);
        let rest = tokens[4..].join(" ");
        return format!("BW {prefix_bits}{inner_blc} {pre} {req} {rest}");
    }

    format!("BW {prefix_bits}{inner_blc} - {req_zeros} {trimmed}")
}

fn lookup_catalog_table(orig_idx: usize) -> Option<&'static Table> {
    let curated = tables::catalog();
    if orig_idx < curated.len() {
        curated.get(orig_idx)
    } else {
        extended_tables().get(orig_idx - curated.len())
    }
}

/// Lift a single extra cert line (optionally preceded by a `T <rows>\n` line) to `target_bits`.
pub(crate) fn lift_extra_line(ec: &str, target_bits: usize) -> String {
    if let Some((t_line, body)) = ec.split_once('\n') {
        format!("{t_line}\n{}", lift_dead_outer_cert(body, target_bits))
    } else {
        lift_dead_outer_cert(ec, target_bits)
    }
}

/// Lift a `BlcCert` by `dead` dead outer lambdas (direct `B` for `unit_from1`/periodic no-paths,
/// `"T ...\nBW ..."` or `"BW ..."` into `extra_out` otherwise).
pub(crate) fn lift_blc_cert_by_lams(
    c: &BlcCert,
    dead: usize,
    certs_out: &mut Vec<BlcCert>,
    extra_out: &mut Vec<String>,
) {
    let prefix = "00".repeat(dead);
    let direct = c.paths.is_empty()
        && match c.kind {
            ProofKind::Periodic(_) => true,
            ProofKind::Table(idx) => table_is_unit_from1(idx),
        };
    if direct {
        certs_out.push(BlcCert {
            blc: format!("{prefix}{}", c.blc),
            rounds: c.rounds,
            kind: c.kind,
            paths: Vec::new(),
        });
        return;
    }
    let req_zeros = "0".repeat(dead);
    let mut b_line = match c.kind {
        ProofKind::Table(_) => format!("B {} {} 0", c.blc, c.rounds),
        ProofKind::Periodic(p) => format!("B {} {} -{p}", c.blc, c.rounds),
    };
    for p in &c.paths {
        b_line.push(' ');
        b_line.push_str(p);
    }
    let bw = format!("BW {prefix}{} - {req_zeros} {b_line}", c.blc);
    match c.kind {
        ProofKind::Table(orig) => {
            if let Some(tbl) = lookup_catalog_table(orig) {
                extra_out.push(format!("{}\n{bw}", format_lean_table(tbl)));
            }
        }
        ProofKind::Periodic(_) => extra_out.push(bw),
    }
}

/// Lift a synthesized safe-table cert by `dead` dead outer lambdas.
pub(crate) fn lift_synth_cert_by_lams(
    inner_blc: &str,
    paths: &[String],
    tbl: &Table,
    dead: usize,
    synth_out: &mut Vec<(String, Vec<String>, Table)>,
    extra_out: &mut Vec<String>,
) {
    let prefix = "00".repeat(dead);
    let is_u1 = tbl
        .by_fun
        .get(1)
        .is_some_and(|edges| edges.as_slice() == [(Some(0), 1)]);
    if paths.is_empty() && is_u1 {
        synth_out.push((format!("{prefix}{inner_blc}"), Vec::new(), tbl.clone()));
    } else {
        let req_zeros = "0".repeat(dead);
        let mut b_line = format!("B {inner_blc} 0 0");
        for p in paths {
            b_line.push(' ');
            b_line.push_str(p);
        }
        extra_out.push(format!(
            "{}\nBW {prefix}{inner_blc} - {req_zeros} {b_line}",
            format_lean_table(tbl)
        ));
    }
}
