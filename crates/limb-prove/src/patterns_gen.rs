//! Anti-unification (`generalizar502`), loop-closure projection, and reachable-rule
//! certificate serialization for [`crate::patterns::Arena`].

use crate::patterns::{
    Arena, Generalize, PatternCert, PatternKind, Rw, HOLE, MAX_GEN_CACHE, MAX_NODES, MAX_RULES,
    NO_CHILD,
};
use std::collections::{HashMap, HashSet};

impl Arena {
    pub(crate) fn meet(&mut self, x: i32, y: i32) -> i32 {
        if x == y {
            return x;
        }
        if self.neu(x) && self.neu(y) && (x == 0 || y == 0) {
            return 0;
        }
        if x <= 0 || y <= 0 {
            return HOLE;
        }
        if let Some(&v) = self.meet_c.get(&(x, y)) {
            return v;
        }
        let ((a, b), (c, d)) = (self.nodes[x as usize], self.nodes[y as usize]);
        let v = match (b == NO_CHILD, d == NO_CHILD) {
            (true, true) => {
                let m = self.meet(a, c);
                self.mk(m, NO_CHILD)
            }
            (false, false) => {
                let (m1, m2) = (self.meet(a, c), self.meet(b, d));
                self.mk(m1, m2)
            }
            _ => HOLE,
        };
        self.meet_c.insert((x, y), v);
        v
    }

    pub(crate) fn forget(&mut self, x: i32, y: i32) -> Option<usize> {
        if let Some(&v) = self.forget_c.get(&(x, y)) {
            return v;
        }
        let res = match (x, y) {
            (x, y) if x == y => Some(self.ident(x)),
            (_, HOLE) => Some(self.add_id(8, x)),
            (_, 0) if self.neu(x) => Some(self.add_id(6, x)),
            (x, y) if x > 0 && y > 0 => {
                let ((a, b), (c, d)) = (self.nodes[x as usize], self.nodes[y as usize]);
                let u = self.forget(a, c)?;
                match (b == NO_CHILD, d == NO_CHILD) {
                    (true, true) => Some(self.add(2, u, 0)),
                    (false, false) => {
                        let v = self.forget(b, d)?;
                        Some(self.add(3, u, v))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        self.forget_c.insert((x, y), res);
        res
    }

    pub(crate) fn sig(&mut self, x: i32, d: u8) -> u64 {
        if x <= 0 || d == 0 {
            return u64::from(x > 0);
        }
        if let Some(&h) = self.sig_c.get(&(x, d)) {
            return h;
        }
        let (a, b) = self.nodes[x as usize];
        let (ha, hb) = (
            self.sig(a, d - 1),
            if b == NO_CHILD {
                u64::MAX
            } else {
                self.sig(b, d - 1)
            },
        );
        let h = ha.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17)
            ^ hb.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        self.sig_c.insert((x, d), h);
        h
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tryloop(
        &mut self,
        lid: u64,
        root: i32,
        wh: bool,
        x: i32,
        y: i32,
        path: &[usize],
        h: usize,
    ) -> Option<PatternCert> {
        let ops = &path[h..];
        let prog = if wh {
            ops.contains(&0)
        } else {
            ops.iter().any(|&i| matches!(i, 1..=3))
        };
        let mut t = prog.then(|| self.meet(x, y))?;
        for _ in 0..6 {
            let (mut z, mut instr) = ((t > 0).then_some(t)?, Vec::with_capacity(ops.len()));
            for &j in ops {
                if j >= 5 {
                    let (nz, ri) = self.project(z, j - 5, 0)?;
                    z = nz;
                    instr.push(5 + ri);
                    continue;
                }
                let &(a, b) = (z > 0).then(|| &self.nodes[z as usize])?;
                z = match j {
                    0 => self.contract(z)?,
                    1 if b == NO_CHILD => self.rw(a, 0, Rw::Expose),
                    4 if b != NO_CHILD => a,
                    2 if b != NO_CHILD && self.neu(a) => a,
                    3 if b != NO_CHILD && self.neu(a) => b,
                    _ => return None,
                };
                instr.push(j);
            }
            let s = self.meet(t, z);
            if s == t {
                let (fx, fz) = (self.forget(x, t)?, self.forget(z, t)?);
                let mut full = path[..h].to_vec();
                full.push(fx + 5);
                let start = full.len();
                full.extend(instr);
                full.push(fz + 5);
                let kind = if wh {
                    PatternKind::Head
                } else {
                    PatternKind::Recurrence
                };
                return self.serialize(lid, root, kind, start, &full);
            }
            t = s;
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn explore_gen(
        &mut self,
        lid: u64,
        root: i32,
        wh: bool,
        x: i32,
        path: &[usize],
        gen: Generalize,
        active: &HashMap<(bool, i32), usize>,
        done: &HashSet<i32>,
    ) -> Option<PatternCert> {
        let (depth, win, dist) = match gen {
            Generalize::Standard => (3, 4, 100),
            Generalize::Wide => (1, 12, 256),
            Generalize::Off => return None,
        };
        if x <= 0
            || self.proj_c.len() + self.meet_c.len() > MAX_GEN_CACHE
            || self.nodes.len() >= (MAX_NODES * 3) / 4
            || self.rules.len() >= (MAX_RULES * 3) / 4
        {
            return None;
        }
        let key = (wh, self.sig(x, depth));
        let cands: Vec<_> = self
            .prior
            .get(&key)
            .map(|v| v[v.len().saturating_sub(win)..].to_vec())
            .unwrap_or_default();
        for &(h, y) in cands.iter().rev() {
            let live = active.contains_key(&(wh, y))
                && !if wh {
                    self.wh.contains_key(&y)
                } else {
                    done.contains(&y)
                };
            if h < path.len() && path.len() - h <= dist && live {
                if let Some(c) = self.tryloop(lid, root, wh, y, x, path, h) {
                    return Some(c);
                }
            }
        }
        self.prior.entry(key).or_default().push((path.len(), x));
        None
    }

    fn emit_rule(
        &self,
        root: usize,
        ids: &mut HashMap<usize, usize>,
        out: &mut Vec<(u8, usize, usize)>,
    ) -> Option<usize> {
        let mut stack = vec![(root, false)];
        while let Some((i, exp)) = stack.pop() {
            if ids.contains_key(&i) {
                continue;
            }
            let (src, dst) = self.rule_io[i];
            if self.size(src) > self.size_limit || self.size(dst) > self.size_limit {
                return None;
            }
            let (op, a, b) = self.rules[i];
            if exp {
                let na = if matches!(op, 2..=6 | 8) { ids[&a] } else { a };
                let nb = if matches!(op, 3 | 4) { ids[&b] } else { b };
                ids.insert(i, out.len());
                out.push((op, na, nb));
            } else {
                stack.push((i, true));
                if matches!(op, 3 | 4) && !ids.contains_key(&b) {
                    stack.push((b, false));
                }
                if matches!(op, 2..=6 | 8) && !ids.contains_key(&a) {
                    stack.push((a, false));
                }
            }
        }
        Some(ids[&root])
    }

    pub(crate) fn serialize(
        &self,
        lid: u64,
        root: i32,
        kind: PatternKind,
        start: usize,
        path: &[usize],
    ) -> Option<PatternCert> {
        if self.aborted || self.size(root) > self.size_limit {
            return None;
        }
        let cyc = &path[start..];
        let prog = if kind == PatternKind::Head {
            cyc.contains(&0)
        } else {
            cyc.iter().any(|&k| matches!(k, 1..=3))
        };
        if !prog {
            return None;
        }
        let cut = path[..start].iter().position(|&k| k == 4).unwrap_or(start);
        let (mut ids, mut rules) = (HashMap::new(), Vec::new());
        let mut enc = |xs: &[usize]| -> Option<Vec<usize>> {
            xs.iter()
                .map(|&k| {
                    if k < 5 {
                        Some(k)
                    } else {
                        Some(self.emit_rule(k - 5, &mut ids, &mut rules)? + 5)
                    }
                })
                .collect()
        };
        Some(PatternCert {
            lid,
            kind,
            before: enc(&path[..cut])?,
            stem: enc(&path[cut..start])?,
            cycle: enc(cyc)?,
            rules,
        })
    }
}
