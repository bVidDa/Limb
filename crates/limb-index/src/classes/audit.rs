//! Independent streaming auditor for `NL-classes-1` indices.
//!
//! Verifies SHA-256 manifest digests, independently decodes and reduces every LID in `[0, limit)`
//! via `Machine::unshared` (bypassing arithmetic shortcuts, call-by-need, and DAG sharing), and
//! replays every spanning-forest edge in `enlaces.txt` via `limb_prove::meet::follow`.

use super::builder::DEFAULT_LIMITS;
use super::forest::{dsu_root, resolve_late_with, Exceptions};
use super::format::{
    parse_links, preorder_rank, ClassesError, InverseTable, LateKey, LinkRow, Manifest, NEG,
};
use super::manifest::{bit, mark, validate_signs};
use super::sha256::{sha256_hex, Sha256};
use limb_codec::{decode, encode, Node, Rank, Status};
use limb_eval::{grammar, machine::Machine, Engine};
use limb_prove::meet::follow;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::io::Read;

const BLOCK: usize = 1 << 20;
const GRAIN: usize = 8192;

/// Summary counts produced by [`audit_positives`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PositiveAudit {
    pub positives: u32,
    pub roots: u32,
    pub exceptional_roots: usize,
    pub late: usize,
    pub index_sha256: String,
}

/// Summary counts produced by [`audit_links`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkAudit {
    pub neg_count: u32,
    pub neg_components: u32,
    pub links: usize,
}

/// Combined result of a full `NL-classes-1` audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditReport {
    pub positives: PositiveAudit,
    pub links: LinkAudit,
}

/// Verify manifest schema and all four artifact SHA-256 digests.
pub fn audit_manifest(
    manifest: &Manifest,
    index_sha256: &str,
    outputs_sha256: &str,
    links_sha256: &str,
    signs_sha256: &str,
) -> Result<(), ClassesError> {
    manifest.validate()?;
    for (artifact, expected, actual) in [
        ("clases.bin", &manifest.index_sha256, index_sha256),
        ("formas.bin", &manifest.outputs_sha256, outputs_sha256),
        ("enlaces.txt", &manifest.links_sha256, links_sha256),
        ("signos.bin", &manifest.signs_sha256, signs_sha256),
    ] {
        if expected != actual {
            return Err(ClassesError::DigestMismatch {
                artifact,
                expected: expected.clone(),
                actual: actual.to_owned(),
            });
        }
    }
    Ok(())
}

/// Convenience wrapper hashing raw artifact slices before calling [`audit_manifest`].
pub fn audit_manifest_bytes(
    manifest: &Manifest,
    clases: &[u8],
    formas: &[u8],
    enlaces: &[u8],
    signos: &[u8],
) -> Result<(), ClassesError> {
    audit_manifest(
        manifest,
        &sha256_hex(clases),
        &sha256_hex(formas),
        &sha256_hex(enlaces),
        &sha256_hex(signos),
    )
}

#[derive(Default)]
struct Worker {
    machine: Machine,
    tree: Vec<Node>,
    out: Vec<Node>,
}

#[derive(Default, Clone, Copy)]
struct Counts {
    positives: u32,
    roots: u32,
    exceptional_roots: usize,
    late: usize,
}

impl Counts {
    fn add(self, other: Self) -> Self {
        Self {
            positives: self.positives + other.positives,
            roots: self.roots + other.roots,
            exceptional_roots: self.exceptional_roots + other.exceptional_roots,
            late: self.late + other.late,
        }
    }
}

fn verify_chunk(
    signs: &[u8],
    forms: &InverseTable,
    late: &BTreeMap<u32, LateKey>,
    worker: &mut Worker,
    start: u32,
    data: &[u8],
) -> Result<Counts, ClassesError> {
    let mut counts = Counts::default();
    for (i, bytes) in data.as_chunks::<4>().0.iter().enumerate() {
        let n = start + i as u32;
        let word = u32::from_le_bytes(*bytes);
        let bad =
            || ClassesError::AuditFailed(format!("inconsistent row at LID {n} (word={word:#x})"));
        // Decode and reduce EVERY LID from scratch via unshared closure machine.
        decode(u64::from(n), 0, &mut worker.tree).ok_or_else(bad)?;
        let (status, _) = worker
            .machine
            .unshared(
                &worker.tree,
                0,
                DEFAULT_LIMITS.steps,
                DEFAULT_LIMITS.nodes,
                &mut worker.out,
            )
            .ok_or_else(bad)?;
        if bit(signs, n) {
            if status == Status::Normal || word < NEG {
                return Err(bad());
            }
            continue;
        }
        let materialized;
        let key = match status {
            Status::Cycle => return Err(bad()),
            Status::Normal => {
                materialized = LateKey::Explicit(encode(&worker.out, 0).ok_or_else(bad)?);
                &materialized
            }
            Status::Steps | Status::Nodes => {
                counts.late += 1;
                late.get(&n).ok_or_else(bad)?
            }
        };
        let (expected, exceptional) = match key {
            LateKey::Explicit(rank) => (
                forms.root(rank).ok_or_else(bad)?,
                *rank != Rank::Small(u64::from(n)),
            ),
            LateKey::Compact(root) if forms.is_compact(*root) => (*root, true),
            LateKey::Compact(_) => return Err(bad()),
        };
        if expected != word {
            return Err(bad());
        }
        counts.positives += 1;
        if n == word {
            counts.roots += 1;
            counts.exceptional_roots += usize::from(exceptional);
        }
    }
    Ok(counts)
}

/// Stream `clases.bin` in 4 MiB chunks and independently verify every positive entry.
pub fn audit_positives<R: Read>(
    limit: u32,
    signs: &[u8],
    forms_bytes: &[u8],
    late: &BTreeMap<u32, LateKey>,
    mut index_reader: R,
) -> Result<PositiveAudit, ClassesError> {
    validate_signs(limit, signs)?;
    let forms = InverseTable::parse(limit, forms_bytes)?;
    let end = limit as usize;
    let mut roots = vec![0u8; end.div_ceil(8)];
    let mut buffer = vec![0u8; 4 * BLOCK.min(end)];
    let mut hasher = Sha256::new();
    let mut total = Counts::default();

    for start in (0..end).step_by(BLOCK) {
        let len = BLOCK.min(end - start);
        let data = &mut buffer[..4 * len];
        index_reader.read_exact(data)?;
        hasher.update(data);
        for (i, bytes) in data.as_chunks::<4>().0.iter().enumerate() {
            let n = (start + i) as u32;
            let word = u32::from_le_bytes(*bytes);
            let r = word & !NEG;
            if r == n {
                mark(&mut roots, n);
            } else if r > n || !bit(&roots, r) || bit(signs, r) != bit(signs, n) {
                return Err(ClassesError::AuditFailed(format!(
                    "invalid representative {r} at LID {n}"
                )));
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        let part = data
            .par_chunks(4 * GRAIN)
            .enumerate()
            .map_init(Worker::default, |w, (i, chunk)| {
                verify_chunk(signs, &forms, late, w, (start + i * GRAIN) as u32, chunk)
            })
            .try_reduce(Counts::default, |a, b| Ok(a.add(b)))?;
        #[cfg(target_arch = "wasm32")]
        let part = {
            let mut w = Worker::default();
            let mut acc = Counts::default();
            for (i, chunk) in data.chunks(4 * GRAIN).enumerate() {
                let c = verify_chunk(
                    signs,
                    &forms,
                    late,
                    &mut w,
                    (start + i * GRAIN) as u32,
                    chunk,
                )?;
                acc = acc.add(c);
            }
            acc
        };
        total = total.add(part);
    }

    let mut trailing = [0u8; 1];
    if index_reader.read(&mut trailing)? != 0 {
        return Err(ClassesError::AuditFailed(
            "trailing bytes in clases.bin".into(),
        ));
    }
    if total.late != late.len() {
        return Err(ClassesError::AuditFailed(format!(
            "late count mismatch: audited {} != catalog {}",
            total.late,
            late.len()
        )));
    }
    if total.exceptional_roots != forms.exceptional_count() {
        return Err(ClassesError::AuditFailed(format!(
            "exceptional forms count mismatch: audited {} != table {}",
            total.exceptional_roots,
            forms.exceptional_count()
        )));
    }
    Ok(PositiveAudit {
        positives: total.positives,
        roots: total.roots,
        exceptional_roots: total.exceptional_roots,
        late: total.late,
        index_sha256: hasher.finalize_hex(),
    })
}

fn verify_link_edge(engine: &mut Engine, row: &LinkRow) -> Result<(), ClassesError> {
    let left_reduct = follow(engine, u64::from(row.left), &row.path).ok_or_else(|| {
        ClassesError::AuditFailed(format!(
            "failed to follow left route '{}' from LID {}",
            row.path, row.left
        ))
    })?;
    let right_reduct = follow(engine, u64::from(row.right), &row.other).ok_or_else(|| {
        ClassesError::AuditFailed(format!(
            "failed to follow right route '{}' from LID {}",
            row.other, row.right
        ))
    })?;
    if left_reduct != right_reduct {
        return Err(ClassesError::AuditFailed(format!(
            "link {} ~ {} does not meet at a common reduct",
            row.left, row.right
        )));
    }
    Ok(())
}

/// Replay every edge in `enlaces.txt`, check acyclic spanning forest, and verify `clases.bin`.
pub fn audit_links<R: Read>(
    limit: u32,
    signs: &[u8],
    links_text: &str,
    mut index_reader: R,
) -> Result<LinkAudit, ClassesError> {
    let negatives = Exceptions::from_signs(limit, signs)?;
    let rows = parse_links(limit, links_text)?;
    let count = negatives.ids.len() as u32;
    let mut parents: Vec<u32> = (0..count).collect();
    for row in &rows {
        let ia = negatives.pos(row.left).ok_or_else(|| {
            ClassesError::AuditFailed(format!("link endpoint {} is not negative", row.left))
        })?;
        let ib = negatives.pos(row.right).ok_or_else(|| {
            ClassesError::AuditFailed(format!("link endpoint {} is not negative", row.right))
        })?;
        let rx = dsu_root(&mut parents, ia);
        let ry = dsu_root(&mut parents, ib);
        if rx == ry {
            return Err(ClassesError::AuditFailed(format!(
                "cyclic or redundant link {} ~ {} in enlaces.txt",
                row.left, row.right
            )));
        }
        parents[rx.max(ry) as usize] = rx.min(ry);
    }

    #[cfg(not(target_arch = "wasm32"))]
    rows.par_iter()
        .try_for_each_init(Engine::default, verify_link_edge)?;
    #[cfg(target_arch = "wasm32")]
    {
        let mut engine = Engine::default();
        for row in &rows {
            verify_link_edge(&mut engine, row)?;
        }
    }

    let end = limit as usize;
    let mut buffer = vec![0u8; 4 * BLOCK.min(end)];
    for start in (0..end).step_by(BLOCK) {
        let len = BLOCK.min(end - start);
        let data = &mut buffer[..4 * len];
        index_reader.read_exact(data)?;
        for (i, bytes) in data.as_chunks::<4>().0.iter().enumerate() {
            let n = (start + i) as u32;
            let word = u32::from_le_bytes(*bytes);
            if let Some(idx) = negatives.pos(n) {
                let rep = negatives.ids[dsu_root(&mut parents, idx) as usize];
                if word != (NEG | rep) {
                    return Err(ClassesError::AuditFailed(format!(
                        "negative LID {n} expected word {:#x}, got {word:#x}",
                        NEG | rep
                    )));
                }
            } else if word >= NEG {
                return Err(ClassesError::AuditFailed(format!(
                    "positive LID {n} has NEG bit set in clases.bin"
                )));
            }
        }
    }
    let mut trailing = [0u8; 1];
    if index_reader.read(&mut trailing)? != 0 {
        return Err(ClassesError::AuditFailed(
            "trailing bytes in clases.bin".into(),
        ));
    }
    let links_u32 = u32::try_from(rows.len())
        .map_err(|_| ClassesError::AuditFailed("link count exceeds u32::MAX".into()))?;
    let neg_components = count
        .checked_sub(links_u32)
        .ok_or_else(|| ClassesError::AuditFailed("more links than negative LIDs".into()))?;
    Ok(LinkAudit {
        neg_count: count,
        neg_components,
        links: rows.len(),
    })
}

/// Independently resolve raw late-positive LIDs using left-to-right `preorder_rank` (`lid::encode`).
pub fn resolve_late_independent(
    limit: u32,
    lids: &[u32],
    budget: grammar::Budget,
    parallel: bool,
) -> Result<BTreeMap<u32, LateKey>, ClassesError> {
    resolve_late_with(
        limit,
        lids,
        DEFAULT_LIMITS.nodes,
        budget,
        parallel,
        preorder_rank,
    )
}

/// Run manifest, positive, and link audits over in-memory artifacts and cross-check all totals.
pub fn audit_bytes(
    manifest: &Manifest,
    clases: &[u8],
    formas: &[u8],
    enlaces: &str,
    signos: &[u8],
    late: &BTreeMap<u32, LateKey>,
) -> Result<AuditReport, ClassesError> {
    let positives = audit_positives(manifest.limit, signos, formas, late, clases)?;
    audit_manifest(
        manifest,
        &positives.index_sha256,
        &sha256_hex(formas),
        &sha256_hex(enlaces.as_bytes()),
        &sha256_hex(signos),
    )?;
    let links = audit_links(manifest.limit, signos, enlaces, clases)?;
    verify_totals(manifest, &positives, &links)?;
    Ok(AuditReport { positives, links })
}

pub(crate) fn verify_totals(
    manifest: &Manifest,
    positives: &PositiveAudit,
    links: &LinkAudit,
) -> Result<(), ClassesError> {
    if positives.roots != manifest.positive_classes {
        return Err(ClassesError::AuditFailed(format!(
            "positive_classes mismatch: audited {} != manifest {}",
            positives.roots, manifest.positive_classes
        )));
    }
    if links.neg_components != manifest.negative_components {
        return Err(ClassesError::AuditFailed(format!(
            "negative_components mismatch: audited {} != manifest {}",
            links.neg_components, manifest.negative_components
        )));
    }
    if links.links != manifest.links {
        return Err(ClassesError::AuditFailed(format!(
            "links mismatch: audited {} != manifest {}",
            links.links, manifest.links
        )));
    }
    if positives.positives.saturating_add(links.neg_count) != manifest.limit {
        return Err(ClassesError::AuditFailed(format!(
            "partition size mismatch: {} positives + {} negatives != limit {}",
            positives.positives, links.neg_count, manifest.limit
        )));
    }
    Ok(())
}
