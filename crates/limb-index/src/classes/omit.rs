//! Open-aware equivalence forest (`OMIT = 1 << 31`) and 1-step resolved crossing.
//!
//! Tracks non-positive LIDs (`sign == 1 || known == 0`) under Contract E (`signos` + `known`
//! LSB-first bitmaps) without prematurely assigning signs to open components. Any open LID
//! meeting a known negative or positive LID via a verified beta route records a 4-field witness.

use super::forest::{dsu_root, pack_path, route, unpack_path, Exceptions, Forest};
use super::format::{parse_links, ClassesError};
use super::manifest::{bit, validate_signs};
use limb_codec::Rank;
use limb_eval::Engine;
use limb_prove::meet::follow;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// High-bit marker indicating that a component index entry has no positive normal-form key.
pub const OMIT: u32 = 1 << 31;

/// Resolution status of a connected component in [`OpenForest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComponentStatus {
    Negative,
    Positive(u32),
    Open,
}

/// Output summary produced by [`OpenForest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenForestOutput {
    pub components: Vec<u32>,
    pub links: String,
    pub resolved_open: Vec<(u32, bool, String)>,
    pub open_components: usize,
    pub negative_components: usize,
}

/// Open-aware equivalence forest over `[0, limit)`.
pub struct OpenForest {
    omitted: Exceptions,
    parents: Vec<u32>,
    comp_status: Vec<ComponentStatus>,
    output: OpenForestOutput,
}

struct OpenState<'a> {
    forest: Forest<'a>,
    comp_status: Vec<ComponentStatus>,
    adj: Vec<Vec<(u32, String)>>,
    pos_witness: Vec<Option<String>>,
}

impl<'a> OpenState<'a> {
    fn new(omitted: &'a Exceptions, signos: &[u8]) -> Self {
        let n = omitted.ids.len();
        let comp_status = omitted
            .ids
            .iter()
            .map(|&id| {
                if bit(signos, id) {
                    ComponentStatus::Negative
                } else {
                    ComponentStatus::Open
                }
            })
            .collect();
        Self {
            forest: Forest::new(omitted),
            comp_status,
            adj: vec![Vec::new(); n],
            pos_witness: vec![None; n],
        }
    }

    fn join(&mut self, a: u32, b: u32, p: &str, q: &str) -> Result<(), ClassesError> {
        let x = dsu_root(&mut self.forest.parents, a);
        let y = dsu_root(&mut self.forest.parents, b);
        if x != y {
            let merged = merge_status(self.comp_status[x as usize], self.comp_status[y as usize])?;
            let (keep, drop_r) = (x.min(y), x.max(y));
            self.forest.parents[drop_r as usize] = keep;
            self.comp_status[keep as usize] = merged;
            let (la, lb) = (
                self.forest.ids.ids[a as usize],
                self.forest.ids.ids[b as usize],
            );
            let line = format!("{la} {lb} {p} {q}");
            self.forest.out.push_str(&line);
            self.forest.out.push('\n');
            self.forest.links += 1;
            self.adj[a as usize].push((b, line.clone()));
            self.adj[b as usize].push((a, line));
        }
        Ok(())
    }

    fn attach_positive(&mut self, a: u32, pos: u32, line: String) -> Result<(), ClassesError> {
        let r = dsu_root(&mut self.forest.parents, a);
        let next = merge_status(self.comp_status[r as usize], ComponentStatus::Positive(pos))?;
        self.comp_status[r as usize] = next;
        if self.pos_witness[a as usize].is_none() {
            self.pos_witness[a as usize] = Some(line);
        }
        Ok(())
    }

    fn discover_and_replay(
        &mut self,
        limit: u32,
        extra_links: Option<&str>,
    ) -> Result<(), ClassesError> {
        let mut engine = Engine::default();
        let mut small: HashMap<u64, (u32, u64)> = HashMap::new();
        let mut large: HashMap<BigUint, (u32, u64)> = HashMap::new();
        let mut long_paths: Vec<String> = Vec::new();
        let ids = self.forest.ids;

        for (i, &n) in (0u32..).zip(&ids.ids) {
            let succ = engine
                .successors(&Rank::Small(u64::from(n)), 0)
                .ok_or_else(|| ClassesError::BuildFailed(format!("overflow at LID {n}")))?;
            for (p, dest) in succ {
                let (j, other) = match dest {
                    Rank::Small(y) if y < u64::from(limit) => {
                        let y32 = y as u32;
                        if let Some(j) = ids.pos(y32) {
                            self.join(i, j, route(&p), "-")?;
                        } else {
                            self.attach_positive(i, y32, format!("{n} {y32} {} -", route(&p)))?;
                        }
                        continue;
                    }
                    Rank::Small(y) => meet_entry(&mut small, y, i, &p, &mut long_paths)?,
                    Rank::Big(y) => meet_entry(&mut large, y, i, &p, &mut long_paths)?,
                };
                if j != i {
                    let q = unpack_path(other, &long_paths)?;
                    self.join(i, j, route(&p), &q)?;
                }
            }
        }
        drop((small, large, long_paths));

        if let Some(extra) = extra_links {
            for row in parse_links(limit, extra)? {
                let r1 = follow_end(&mut engine, row.left, &row.path)?;
                let r2 = follow_end(&mut engine, row.right, &row.other)?;
                if r1 != r2 {
                    let (a, b) = (row.left, row.right);
                    return Err(ClassesError::BuildFailed(format!(
                        "extra link {a} ~ {b} mismatch"
                    )));
                }
                let line = format!("{} {} {} {}", row.left, row.right, row.path, row.other);
                match (ids.pos(row.left), ids.pos(row.right)) {
                    (Some(ia), Some(ib)) => self.join(ia, ib, &row.path, &row.other)?,
                    (Some(ia), None) => self.attach_positive(ia, row.right, line)?,
                    (None, Some(ib)) => self.attach_positive(ib, row.left, line)?,
                    (None, None) => {}
                }
            }
        }
        Ok(())
    }
}

fn validate_contract_e(limit: u32, signos: &[u8], known: &[u8]) -> Result<(), ClassesError> {
    validate_signs(limit, signos)?;
    let exp = limit.div_ceil(8) as usize;
    if known.len() != exp || (!limit.is_multiple_of(8) && (known[exp - 1] >> (limit % 8)) != 0) {
        return Err(ClassesError::InvalidFormat("invalid known bitmap".into()));
    }
    for (idx, (&s, &k)) in signos.iter().zip(known).enumerate() {
        let bad = s & !k;
        if bad != 0 {
            let lid = (idx as u32) * 8 + bad.trailing_zeros();
            return Err(ClassesError::InvalidFormat(format!(
                "Contract E violation at LID {lid}"
            )));
        }
    }
    Ok(())
}

fn merge_status(a: ComponentStatus, b: ComponentStatus) -> Result<ComponentStatus, ClassesError> {
    use ComponentStatus::{Negative, Open, Positive};
    match (a, b) {
        (Open, x) | (x, Open) => Ok(x),
        (Negative, Negative) => Ok(Negative),
        (Positive(x), Positive(y)) => Ok(Positive(x.min(y))),
        (Negative, Positive(p)) | (Positive(p), Negative) => Err(ClassesError::BuildFailed(
            format!("negative meets positive LID {p}"),
        )),
    }
}

fn meet_entry<K: Eq + Hash>(
    map: &mut HashMap<K, (u32, u64)>,
    key: K,
    i: u32,
    p: &str,
    long_paths: &mut Vec<String>,
) -> Result<(u32, u64), ClassesError> {
    if let Some(&entry) = map.get(&key) {
        return Ok(entry);
    }
    let packed = pack_path(p, long_paths)?;
    map.insert(key, (i, packed));
    Ok((i, packed))
}

fn follow_end(e: &mut Engine, lid: u32, path: &str) -> Result<Rank, ClassesError> {
    follow(e, u64::from(lid), path)
        .ok_or_else(|| ClassesError::BuildFailed(format!("extra link failed: {lid} '{path}'")))
}

impl OpenForest {
    /// Build an open-aware forest from Contract E bitmaps (`signos` + `known`) and optional extra links.
    pub fn new(
        limit: u32,
        signos: &[u8],
        known: &[u8],
        extra_links: Option<&str>,
    ) -> Result<Self, ClassesError> {
        validate_contract_e(limit, signos, known)?;
        let byte_len = limit.div_ceil(8) as usize;
        let mut mask: Vec<u8> = signos.iter().zip(known).map(|(&s, &k)| s | !k).collect();
        if !limit.is_multiple_of(8) {
            mask[byte_len - 1] &= (1u8 << (limit % 8)) - 1;
        }
        let omitted = Exceptions::from_signs(limit, &mask)?;
        let count = omitted.ids.len();
        let mut st = OpenState::new(&omitted, signos);
        st.discover_and_replay(limit, extra_links)?;
        let OpenState {
            forest,
            comp_status,
            adj,
            pos_witness,
        } = st;
        let (mut parents, links) = (forest.parents, forest.out);
        for i in 0..count {
            parents[i] = dsu_root(&mut parents, i as u32);
        }

        // BFS from known negatives and direct positive witnesses for topological closures.
        let mut visited = vec![false; count];
        let mut queue = VecDeque::new();
        let mut resolved_open = Vec::new();
        for (i, &n) in (0u32..).zip(&omitted.ids) {
            if bit(signos, n) {
                visited[i as usize] = true;
                queue.push_back((i, true));
            } else if let Some(line) = &pos_witness[i as usize] {
                visited[i as usize] = true;
                resolved_open.push((n, false, line.clone()));
                queue.push_back((i, false));
            }
        }
        while let Some((u, is_neg)) = queue.pop_front() {
            for (v, line) in &adj[u as usize] {
                if !visited[*v as usize] {
                    visited[*v as usize] = true;
                    resolved_open.push((omitted.ids[*v as usize], is_neg, line.clone()));
                    queue.push_back((*v, is_neg));
                }
            }
        }

        let mut components: Vec<u32> = (0..limit).collect();
        let (mut open_components, mut negative_components) = (0, 0);
        for (i, &n) in (0u32..).zip(&omitted.ids) {
            let r = parents[i as usize];
            let r_lid = omitted.ids[r as usize];
            match comp_status[r as usize] {
                ComponentStatus::Negative => {
                    components[n as usize] = OMIT | r_lid;
                    negative_components += usize::from(r == i);
                }
                ComponentStatus::Open => {
                    components[n as usize] = OMIT | r_lid;
                    open_components += usize::from(r == i);
                }
                ComponentStatus::Positive(pos) => components[n as usize] = pos,
            }
        }
        Ok(Self {
            omitted,
            parents,
            comp_status,
            output: OpenForestOutput {
                components,
                links,
                resolved_open,
                open_components,
                negative_components,
            },
        })
    }

    /// Build an open-aware forest from `signos` and an explicit list of open LIDs.
    pub fn from_open_lids(
        limit: u32,
        signos: &[u8],
        open_lids: &[u32],
        extra_links: Option<&str>,
    ) -> Result<Self, ClassesError> {
        validate_signs(limit, signos)?;
        let bytes = limit.div_ceil(8) as usize;
        let mut known = vec![0xFFu8; bytes];
        if !limit.is_multiple_of(8) {
            known[bytes - 1] = (1u8 << (limit % 8)) - 1;
        }
        for &lid in open_lids {
            if lid >= limit {
                return Err(ClassesError::OutOfBounds { lid, limit });
            }
            known[lid as usize / 8] &= !(1u8 << (lid % 8));
        }
        Self::new(limit, signos, &known, extra_links)
    }

    pub fn build(
        limit: u32,
        signos: &[u8],
        known: &[u8],
        extra_links: Option<&str>,
    ) -> Result<OpenForestOutput, ClassesError> {
        Ok(Self::new(limit, signos, known, extra_links)?.into_output())
    }

    pub fn status(&self, lid: u32) -> Result<ComponentStatus, ClassesError> {
        let limit = self.output.components.len() as u32;
        if lid >= limit {
            return Err(ClassesError::OutOfBounds { lid, limit });
        }
        Ok(match self.omitted.pos(lid) {
            Some(i) => self.comp_status[self.parents[i as usize] as usize],
            None => ComponentStatus::Positive(lid),
        })
    }

    pub fn output(&self) -> &OpenForestOutput {
        &self.output
    }

    pub fn into_output(self) -> OpenForestOutput {
        self.output
    }
}

/// Check 1-step successors of open `pending` LIDs hitting any known positive or negative LID `< limit`.
pub fn cross_against_resolved(
    limit: u32,
    pending: &[u32],
    signos: &[u8],
    known: &[u8],
) -> Result<Vec<(u32, u32, bool, String)>, ClassesError> {
    validate_contract_e(limit, signos, known)?;
    let mut engine = Engine::default();
    let mut seen_open = HashSet::with_capacity(pending.len());
    let mut hits = Vec::new();
    for &n in pending {
        if n >= limit {
            return Err(ClassesError::OutOfBounds { lid: n, limit });
        }
        if bit(known, n) || !seen_open.insert(n) {
            continue;
        }
        let succ = engine
            .successors(&Rank::Small(u64::from(n)), 0)
            .ok_or_else(|| ClassesError::BuildFailed(format!("overflow at LID {n}")))?;
        let mut first: Option<(u32, bool, String)> = None;
        for (p, dest) in succ {
            let Rank::Small(y) = dest else { continue };
            let y32 = y as u32;
            if y >= u64::from(limit) || !bit(known, y32) {
                continue;
            }
            let is_neg = bit(signos, y32);
            match &first {
                Some((_, prev_neg, _)) if *prev_neg != is_neg => {
                    return Err(ClassesError::BuildFailed(format!(
                        "LID {n} hits opposite sign at {y32}"
                    )));
                }
                Some(_) => {}
                None => first = Some((y32, is_neg, format!("{n} {y32} {} -", route(&p)))),
            }
        }
        if let Some((res, is_neg, line)) = first {
            hits.push((n, res, is_neg, line));
        }
    }
    Ok(hits)
}
