//! Text codecs (`tardios.txt`, `enlaces.txt`) and independent rank encoders (`prefix_rank`, `preorder_rank`).

use super::manifest::{ClassesError, NEG};
use limb_codec::{encode, encode_dag, DagTerm, Node, Rank};
use num_bigint::BigUint;
use std::collections::BTreeMap;

/// Resolved normal-form key for a late positive LID exceeding the standard 256/4096 sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LateKey {
    Explicit(Rank),
    Compact(u32),
}

pub fn parse_late(limit: u32, text: &str) -> Result<BTreeMap<u32, LateKey>, ClassesError> {
    if limit == 0 || limit >= NEG {
        return Err(ClassesError::InvalidFormat(format!(
            "invalid limit {limit}"
        )));
    }
    let mut keys = BTreeMap::new();
    let mut lower = 0u32;
    for line in text.lines() {
        let (a, b) = line
            .split_once(' ')
            .ok_or_else(|| ClassesError::InvalidFormat("incomplete tardios.txt line".into()))?;
        let n = a
            .parse::<u32>()
            .map_err(|_| ClassesError::InvalidFormat(format!("invalid late LID '{a}'")))?;
        if n < lower || n >= limit {
            return Err(ClassesError::InvalidFormat(format!(
                "duplicate, unordered, or out-of-range late LID {n}"
            )));
        }
        lower = n + 1;
        let key = if let Some(root) = b.strip_prefix('-') {
            if root.is_empty() || !root.bytes().all(|c| c.is_ascii_hexdigit()) {
                return Err(ClassesError::InvalidFormat(format!(
                    "invalid compact root '{b}'"
                )));
            }
            let r = u32::from_str_radix(root, 16)
                .map_err(|_| ClassesError::InvalidFormat(format!("compact root overflow '{b}'")))?;
            if r > n {
                return Err(ClassesError::InvalidFormat(format!(
                    "compact root {r} exceeds late LID {n}"
                )));
            }
            LateKey::Compact(r)
        } else {
            if b.is_empty() || !b.bytes().all(|c| c.is_ascii_hexdigit()) {
                return Err(ClassesError::InvalidFormat(format!(
                    "invalid late hex rank '{b}'"
                )));
            }
            let big = BigUint::parse_bytes(b.as_bytes(), 16)
                .ok_or_else(|| ClassesError::InvalidFormat(format!("invalid late hex '{b}'")))?;
            LateKey::Explicit(Rank::from(big))
        };
        keys.insert(n, key);
    }
    Ok(keys)
}

pub fn format_late(late: &BTreeMap<u32, LateKey>) -> String {
    let mut out = String::new();
    for (&n, key) in late {
        match key {
            LateKey::Explicit(Rank::Small(x)) => out.push_str(&format!("{n} {x:x}\n")),
            LateKey::Explicit(Rank::Big(b)) => out.push_str(&format!("{n} {b:x}\n")),
            LateKey::Compact(r) => out.push_str(&format!("{n} -{r:x}\n")),
        }
    }
    out
}

/// Single spanning-forest edge in `enlaces.txt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkRow {
    pub left: u32,
    pub right: u32,
    pub path: String,
    pub other: String,
}

pub fn validate_route(route: &str) -> bool {
    if route == "-" {
        return true;
    }
    !route.is_empty()
        && route.split(',').all(|part| {
            part == "r" || (!part.is_empty() && part.bytes().all(|b| b == b'0' || b == b'1'))
        })
}

pub fn parse_links(limit: u32, text: &str) -> Result<Vec<LinkRow>, ClassesError> {
    if limit == 0 || limit >= NEG {
        return Err(ClassesError::InvalidFormat(format!(
            "invalid limit {limit}"
        )));
    }
    if !text.is_empty() && !text.ends_with('\n') {
        return Err(ClassesError::InvalidFormat(
            "enlaces.txt must end with '\\n'".into(),
        ));
    }
    let mut rows = Vec::new();
    for line in text.lines() {
        let mut it = line.split(' ');
        let (Some(a), Some(b), Some(p), Some(q), None) =
            (it.next(), it.next(), it.next(), it.next(), it.next())
        else {
            return Err(ClassesError::InvalidFormat(
                "expected 4 space-separated fields in enlaces.txt".into(),
            ));
        };
        let left = a
            .parse::<u32>()
            .map_err(|_| ClassesError::InvalidFormat(format!("invalid link left '{a}'")))?;
        let right = b
            .parse::<u32>()
            .map_err(|_| ClassesError::InvalidFormat(format!("invalid link right '{b}'")))?;
        if left >= limit || right >= limit {
            return Err(ClassesError::InvalidFormat(
                "link endpoint out of range".into(),
            ));
        }
        if !validate_route(p) || !validate_route(q) {
            return Err(ClassesError::InvalidFormat(
                "invalid beta route syntax in enlaces.txt".into(),
            ));
        }
        rows.push(LinkRow {
            left,
            right,
            path: p.to_owned(),
            other: q.to_owned(),
        });
    }
    Ok(rows)
}

/// Right-to-left `DagTerm` rank encoder (used by builder to reconstruct late explicit LIDs).
pub fn prefix_rank(tape: &[u64]) -> Option<Rank> {
    let mut stack = Vec::new();
    let mut ts = Vec::with_capacity(tape.len());
    for &v in tape.iter().rev() {
        let term = match v {
            0 => DagTerm::Lam(stack.pop()?),
            1 => DagTerm::App(stack.pop()?, stack.pop()?),
            _ => DagTerm::Var(u32::try_from(v - 2).ok()?),
        };
        stack.push(u32::try_from(ts.len()).ok()?);
        ts.push(term);
    }
    if stack.len() != 1 {
        return None;
    }
    encode_dag(&ts, stack[0], 0)
}

/// Independent left-to-right `Node` rank encoder (used by auditor via `limb_codec::encode`).
pub fn preorder_rank(tape: &[u64]) -> Option<Rank> {
    let mut nodes = Vec::new();
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut depth = 0u64;
    let mut streak = 0u64;
    let mut done = false;
    for &tok in tape {
        if done {
            return None;
        }
        match tok {
            0 => {
                depth = depth.checked_add(1)?;
                streak = streak.checked_add(1)?;
            }
            1 => {
                let idx = nodes.len();
                nodes.push(Node::app(streak, 0));
                pending.push((idx, depth));
                streak = 0;
            }
            v => {
                let index = v - 2;
                if index >= depth {
                    return None;
                }
                nodes.push(Node::var(streak, depth - 1 - index));
                streak = 0;
                if let Some((app_idx, app_depth)) = pending.pop() {
                    nodes[app_idx].right = nodes.len();
                    depth = app_depth;
                } else {
                    done = true;
                }
            }
        }
    }
    if !done || !pending.is_empty() || streak != 0 {
        return None;
    }
    encode(&nodes, 0)
}
