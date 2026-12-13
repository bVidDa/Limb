//! Streaming builder for `NL-classes-1` equivalence-class indices.

use super::forest::{
    dsu_root, pack_path, resolve_late_with, route, unpack_path, Exceptions, Forest,
};
use super::format::{
    format_late, parse_late, parse_links, prefix_rank, ClassesError, FormsEncoder, LateKey,
    Manifest, FORMAT_ID, NEG,
};
use super::manifest::{bit, validate_signs};
use super::sha256::{sha256_hex, Sha256};
use limb_codec::{Limits, Rank, Status};
use limb_eval::{batch, grammar, Engine};
use limb_prove::meet::follow;
use num_bigint::BigUint;
use std::collections::{BTreeMap, HashMap};

/// Standard `NL-classes-1` evaluation budget for ordinary positives.
pub const DEFAULT_LIMITS: Limits = Limits {
    context: 0,
    steps: 256,
    nodes: 4096,
};

const BLOCK: usize = 1 << 20;

/// Input specification for late positive LIDs exceeding the 256/4096 sweep.
#[derive(Clone, Copy, Debug)]
pub enum LateInput<'a> {
    /// Pre-resolved canonical `tardios.txt` (`<lid> <hex_rank>` or `<lid> -<hex_root>`).
    Resolved(&'a str),
    /// Strictly ascending raw late-positive LIDs to resolve via compact grammars.
    Raw(&'a [u32]),
}

/// Configuration for building an `NL-classes-1` index in memory.
#[derive(Clone, Copy, Debug)]
pub struct BuildConfig<'a> {
    pub limit: u32,
    pub signs: &'a [u8],
    pub late: LateInput<'a>,
    pub extra_links: Option<&'a str>,
    pub limits: Limits,
    pub grammar_budget: grammar::Budget,
    pub parallel: bool,
}

impl<'a> BuildConfig<'a> {
    pub fn new(limit: u32, signs: &'a [u8], late: LateInput<'a>) -> Self {
        Self {
            limit,
            signs,
            late,
            extra_links: None,
            limits: DEFAULT_LIMITS,
            grammar_budget: grammar::Budget::default(),
            parallel: true,
        }
    }
}

/// Complete in-memory `NL-classes-1` build artifacts.
#[derive(Clone, Debug)]
pub struct BuildOutput {
    pub clases: Vec<u8>,
    pub formas: Vec<u8>,
    pub enlaces: String,
    pub tardios: String,
    pub manifest: Manifest,
}

/// Resolve raw strictly ascending late-positive LIDs via compact tree grammars and `prefix_rank`.
pub fn resolve_late_lids(
    limit: u32,
    lids: &[u32],
    limits: Limits,
    budget: grammar::Budget,
    parallel: bool,
) -> Result<(BTreeMap<u32, LateKey>, String), ClassesError> {
    let map = resolve_late_with(limit, lids, limits.nodes, budget, parallel, prefix_rank)?;
    let text = format_late(&map);
    Ok((map, text))
}

fn discover_negatives(
    config: &BuildConfig<'_>,
    index: &mut [u32],
) -> Result<(String, usize, u32), ClassesError> {
    let negatives = Exceptions::from_signs(config.limit, config.signs)?;
    let mut forest = Forest::new(&negatives);
    let mut engine = Engine::default();
    let mut small: HashMap<u64, (u32, u64)> = HashMap::new();
    let mut large: HashMap<BigUint, (u32, u64)> = HashMap::new();
    let mut long_paths: Vec<String> = Vec::new();

    for (i, &n) in (0u32..).zip(&negatives.ids) {
        let succ = engine
            .successors(&Rank::Small(u64::from(n)), 0)
            .ok_or_else(|| ClassesError::BuildFailed(format!("successors overflow at LID {n}")))?;
        for (p, dest) in succ {
            let (j, other) = match dest {
                Rank::Small(y) if y < u64::from(config.limit) => {
                    let y32 = y as u32;
                    let j = negatives.pos(y32).ok_or_else(|| {
                        ClassesError::BuildFailed(format!(
                            "negative LID {n} reduces in 1 step to positive LID {y32}"
                        ))
                    })?;
                    forest.join(i, j, route(&p), "-");
                    continue;
                }
                Rank::Small(y) => {
                    if let Some(&entry) = small.get(&y) {
                        entry
                    } else {
                        let packed = pack_path(&p, &mut long_paths)?;
                        small.insert(y, (i, packed));
                        (i, packed)
                    }
                }
                Rank::Big(y) => {
                    if let Some(&entry) = large.get(&y) {
                        entry
                    } else {
                        let packed = pack_path(&p, &mut long_paths)?;
                        large.insert(y, (i, packed));
                        (i, packed)
                    }
                }
            };
            if j != i {
                let q = unpack_path(other, &long_paths)?;
                forest.join(i, j, route(&p), &q);
            }
        }
    }
    // Drop meet maps before replaying extra links and running the positive sweep.
    drop((small, large, long_paths));

    if let Some(extra) = config.extra_links {
        let rows = parse_links(config.limit, extra)?;
        for row in rows {
            let ia = negatives.pos(row.left).ok_or_else(|| {
                ClassesError::BuildFailed(format!("extra link left {} is not negative", row.left))
            })?;
            let ib = negatives.pos(row.right).ok_or_else(|| {
                ClassesError::BuildFailed(format!("extra link right {} is not negative", row.right))
            })?;
            let r1 = follow(&mut engine, u64::from(row.left), &row.path).ok_or_else(|| {
                ClassesError::BuildFailed(format!(
                    "extra link left route failed for {} '{}'",
                    row.left, row.path
                ))
            })?;
            let r2 = follow(&mut engine, u64::from(row.right), &row.other).ok_or_else(|| {
                ClassesError::BuildFailed(format!(
                    "extra link right route failed for {} '{}'",
                    row.right, row.other
                ))
            })?;
            if r1 != r2 {
                return Err(ClassesError::BuildFailed(format!(
                    "extra link {} ~ {} does not meet at common reduct",
                    row.left, row.right
                )));
            }
            forest.join(ia, ib, &row.path, &row.other);
        }
    }

    for (i, &n) in (0u32..).zip(&negatives.ids) {
        let r = dsu_root(&mut forest.parents, i);
        index[n as usize] = NEG | negatives.ids[r as usize];
    }
    Ok((forest.out, forest.links, negatives.ids.len() as u32))
}

/// Build an `NL-classes-1` index in memory from `signos.bin` and late-positive inputs.
pub fn build(config: &BuildConfig<'_>) -> Result<BuildOutput, ClassesError> {
    if config.limits.context != 0 {
        return Err(ClassesError::BuildFailed(
            "NL-classes-1 requires closed terms (context == 0)".into(),
        ));
    }
    validate_signs(config.limit, config.signs)?;

    let (mut late, tardios) = match config.late {
        LateInput::Resolved(text) => {
            let map = parse_late(config.limit, text)?;
            let canonical = format_late(&map);
            (map, canonical)
        }
        LateInput::Raw(lids) => resolve_late_lids(
            config.limit,
            lids,
            config.limits,
            config.grammar_budget,
            config.parallel,
        )?,
    };

    for (&n, key) in &late {
        if bit(config.signs, n) {
            return Err(ClassesError::BuildFailed(format!(
                "late positive LID {n} is marked negative in signos.bin"
            )));
        }
        if let LateKey::Compact(r) = *key {
            if r > n || bit(config.signs, r) {
                return Err(ClassesError::BuildFailed(format!(
                    "invalid compact root {r} for late LID {n}"
                )));
            }
            if r < n && late.get(&r) != Some(&LateKey::Compact(r)) {
                return Err(ClassesError::BuildFailed(format!(
                    "compact root {r} for late LID {n} is not declared as compact root"
                )));
            }
        }
    }

    let limit_usize = config.limit as usize;
    let mut index: Vec<u32> = (0..config.limit).collect();
    let (enlaces, links_count, neg_count) = discover_negatives(config, &mut index)?;

    let mut forms = FormsEncoder::new(config.limit);
    let mut outside: HashMap<Rank, u32> = HashMap::new();
    for start in (0..limit_usize).step_by(BLOCK) {
        let len = BLOCK.min(limit_usize - start);
        let parts = batch::interval_parts(start as u64, len, config.limits).ok_or_else(|| {
            ClassesError::BuildFailed(format!("batch evaluation failed at start={start}"))
        })?;
        for (i, row) in (start..).zip(parts.into_iter().flatten()) {
            let n = i as u32;
            if bit(config.signs, n) {
                if row.status == Status::Normal {
                    return Err(ClassesError::BuildFailed(format!(
                        "LID {n} marked negative in signos.bin normalized within sweep"
                    )));
                }
                continue;
            }
            let key = if row.status == Status::Normal {
                row.rank.ok_or_else(|| {
                    ClassesError::BuildFailed(format!("missing normal rank at LID {n}"))
                })?
            } else if row.status == Status::Cycle {
                return Err(ClassesError::BuildFailed(format!(
                    "LID {n} marked positive in signos.bin hit a cycle"
                )));
            } else {
                match late.remove(&n).ok_or_else(|| {
                    ClassesError::BuildFailed(format!(
                        "unjustified late positive LID {n} missing from tardios"
                    ))
                })? {
                    LateKey::Explicit(rank) => rank,
                    LateKey::Compact(r) => {
                        if r == n {
                            forms.push_compact(n)?;
                        }
                        index[i] = r;
                        continue;
                    }
                }
            };
            let r = match &key {
                Rank::Small(y) if *y < u64::from(config.limit) => {
                    let y_usize = *y as usize;
                    if bit(config.signs, *y as u32) {
                        return Err(ClassesError::BuildFailed(format!(
                            "positive LID {n} normalized to negative LID {y}"
                        )));
                    }
                    index[y_usize] = index[y_usize].min(n);
                    index[y_usize]
                }
                x => *outside.entry(x.clone()).or_insert(n),
            };
            if r == n {
                forms.push_rank(n, &key)?;
            }
            index[i] = r;
        }
    }
    if let Some((&unused, _)) = late.iter().next() {
        return Err(ClassesError::BuildFailed(format!(
            "unused late entry for LID {unused}"
        )));
    }

    let mut clases = Vec::with_capacity(limit_usize * 4);
    let mut index_hasher = Sha256::new();
    let mut positive_classes = 0u32;
    let mut negative_components = 0u32;
    for (i, &word) in index.iter().enumerate() {
        let r = (word & !NEG) as usize;
        let is_neg = word >= NEG;
        if r > i || index[r] != word || bit(config.signs, i as u32) != is_neg {
            return Err(ClassesError::BuildFailed(format!(
                "index invariant failed at LID {i} (word={word})"
            )));
        }
        if r == i {
            if is_neg {
                negative_components += 1;
            } else {
                positive_classes += 1;
            }
        }
        let bytes = word.to_le_bytes();
        index_hasher.update(&bytes);
        clases.extend_from_slice(&bytes);
    }
    if usize::try_from(neg_count.saturating_sub(negative_components)).ok() != Some(links_count) {
        return Err(ClassesError::BuildFailed(format!(
            "forest cardinality mismatch: neg_count={neg_count}, neg_components={negative_components}, links={links_count}"
        )));
    }

    let formas = forms.finish()?;
    let manifest = Manifest {
        format: FORMAT_ID.to_owned(),
        limit: config.limit,
        positive_classes,
        negative_components,
        links: links_count,
        index_sha256: index_hasher.finalize_hex(),
        outputs_sha256: sha256_hex(&formas),
        links_sha256: sha256_hex(enlaces.as_bytes()),
        signs_sha256: sha256_hex(config.signs),
    };
    manifest.validate()?;

    Ok(BuildOutput {
        clases,
        formas,
        enlaces,
        tardios,
        manifest,
    })
}
