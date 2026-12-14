//! Compact pure-Rust CDCL SAT solver (2-watched literals, 1-UIP learning, binary max-heap
//! VSIDS decisions, and Luby restarts). `wasm32-unknown-unknown` compatible.

#[inline]
fn lv(val: &[i8], l: u32) -> i8 {
    let v = val[(l >> 1) as usize];
    if (l & 1) == 0 {
        v
    } else {
        -v
    }
}

/// 1-indexed Luby restart multiplier sequence: `1, 1, 2, 1, 1, 2, 4, 1, ...`.
#[inline]
fn luby(mut x: usize) -> usize {
    let mut k = 1usize;
    loop {
        let p = (1usize << k) - 1;
        if x == p {
            return 1usize << (k - 1);
        }
        if x < p {
            x -= (1usize << (k - 1)) - 1;
            k = 1;
        } else {
            k += 1;
        }
    }
}

pub(crate) struct Sat {
    clauses: Vec<Vec<u32>>,
    watches: Vec<Vec<u32>>,
    val: Vec<i8>,
    phase: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<u32>,
    lim: Vec<usize>,
    qhead: usize,
    act: Vec<u64>,
    inc: u64,
    heap: Vec<usize>,
    pos: Vec<usize>,
    unsat: bool,
}

impl Sat {
    pub(crate) fn new(n: usize, prefer_false: usize) -> Self {
        let mut phase = vec![1i8; n];
        phase[..prefer_false.min(n)].fill(-1);
        Self {
            clauses: Vec::new(),
            watches: vec![Vec::new(); n * 2],
            val: vec![0; n],
            phase,
            level: vec![0; n],
            reason: vec![u32::MAX; n],
            trail: Vec::with_capacity(n),
            lim: Vec::new(),
            qhead: 0,
            act: vec![0; n],
            inc: 1 << 16,
            heap: (0..n).collect(),
            pos: (0..n).collect(),
            unsat: false,
        }
    }

    #[inline]
    fn heap_swap(&mut self, i: usize, j: usize) {
        self.heap.swap(i, j);
        let vi = self.heap[i];
        let vj = self.heap[j];
        self.pos[vi] = i;
        self.pos[vj] = j;
    }

    fn sift_up(&mut self, mut i: usize) {
        while i > 0 {
            let p = (i - 1) >> 1;
            if self.act[self.heap[i]] > self.act[self.heap[p]] {
                self.heap_swap(i, p);
                i = p;
            } else {
                break;
            }
        }
    }

    fn sift_down(&mut self, mut i: usize) {
        let len = self.heap.len();
        loop {
            let l = (i << 1) + 1;
            if l >= len {
                break;
            }
            let r = l + 1;
            let best = if r < len && self.act[self.heap[r]] > self.act[self.heap[l]] {
                r
            } else {
                l
            };
            if self.act[self.heap[best]] > self.act[self.heap[i]] {
                self.heap_swap(i, best);
                i = best;
            } else {
                break;
            }
        }
    }

    #[inline]
    fn heap_insert(&mut self, v: usize) {
        if self.pos[v] == usize::MAX {
            let idx = self.heap.len();
            self.heap.push(v);
            self.pos[v] = idx;
            self.sift_up(idx);
        }
    }

    fn heap_pop(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().unwrap();
        self.pos[top] = usize::MAX;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0);
        }
        Some(top)
    }

    #[inline]
    fn bump_act(&mut self, v: usize) {
        self.act[v] = self.act[v].saturating_add(self.inc);
        if self.act[v] > (1u64 << 56) {
            self.act.iter_mut().for_each(|a| *a >>= 28);
            self.inc = (self.inc >> 28).max(1);
        }
        let idx = self.pos[v];
        if idx != usize::MAX {
            self.sift_up(idx);
        }
    }

    fn enq(&mut self, l: u32, r: u32) -> bool {
        let c = lv(&self.val, l);
        if c != 0 {
            return c > 0;
        }
        let v = (l >> 1) as usize;
        self.val[v] = if (l & 1) == 0 { 1 } else { -1 };
        self.level[v] = self.lim.len() as u32;
        self.reason[v] = r;
        self.trail.push(l);
        true
    }

    fn backtrack_to(&mut self, bt: usize) {
        let cut = self.lim[bt];
        for i in cut..self.trail.len() {
            let v = (self.trail[i] >> 1) as usize;
            self.phase[v] = self.val[v];
            self.val[v] = 0;
            self.reason[v] = u32::MAX;
            self.heap_insert(v);
        }
        self.trail.truncate(cut);
        self.lim.truncate(bt);
        self.qhead = cut;
    }

    pub(crate) fn add(&mut self, mut c: Vec<u32>) {
        if self.unsat {
            return;
        }
        c.sort_unstable();
        c.dedup();
        if c.windows(2).any(|w| w[0] == (w[1] ^ 1)) || c.iter().any(|&l| lv(&self.val, l) == 1) {
            return;
        }
        c.retain(|&l| lv(&self.val, l) != -1);
        match c.len() {
            0 => self.unsat = true,
            1 => self.unsat |= !self.enq(c[0], u32::MAX),
            _ => {
                let ci = self.clauses.len() as u32;
                self.watches[c[0] as usize].push(ci);
                self.watches[c[1] as usize].push(ci);
                self.clauses.push(c);
            }
        }
    }

    fn propagate(&mut self) -> Option<u32> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead] ^ 1;
            self.qhead += 1;
            let mut ws = std::mem::take(&mut self.watches[p as usize]);
            let (mut keep, mut confl, mut i) = (0, None, 0);
            while i < ws.len() {
                let ci = ws[i];
                i += 1;
                let c = &mut self.clauses[ci as usize];
                if c[0] == p {
                    c.swap(0, 1);
                }
                let f = c[0];
                if lv(&self.val, f) == 1 {
                    ws[keep] = ci;
                    keep += 1;
                    continue;
                }
                if let Some(k) = (2..c.len()).find(|&k| lv(&self.val, c[k]) != -1) {
                    c.swap(1, k);
                    self.watches[c[1] as usize].push(ci);
                    continue;
                }
                ws[keep] = ci;
                keep += 1;
                if lv(&self.val, f) == -1 {
                    confl = Some(ci);
                    ws.copy_within(i.., keep);
                    keep += ws.len() - i;
                    break;
                }
                self.enq(f, ci);
            }
            ws.truncate(keep);
            self.watches[p as usize] = ws;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }

    fn pick_branch_var(&mut self) -> Option<usize> {
        while let Some(v) = self.heap_pop() {
            if self.val[v] == 0 {
                return Some(v);
            }
        }
        None
    }

    pub(crate) fn solve(&mut self, budget: usize) -> Option<Vec<bool>> {
        if self.unsat {
            return None;
        }
        let mut seen = vec![false; self.val.len()];
        let (mut confls, mut restart_idx, mut restart_confls) = (0usize, 1usize, 0usize);
        let mut restart_limit = 100 * luby(restart_idx);
        loop {
            if let Some(mut confl) = self.propagate() {
                confls += 1;
                restart_confls += 1;
                if self.lim.is_empty() || confls > budget {
                    return None;
                }
                let cur = self.lim.len() as u32;
                let (mut learnt, mut cnt, mut bt, mut idx, mut skip) =
                    (vec![0u32], 0usize, 0u32, self.trail.len(), 0usize);
                loop {
                    for k in skip..self.clauses[confl as usize].len() {
                        let q = self.clauses[confl as usize][k];
                        let v = (q >> 1) as usize;
                        if !seen[v] && self.level[v] > 0 {
                            seen[v] = true;
                            self.bump_act(v);
                            if self.level[v] == cur {
                                cnt += 1;
                            } else {
                                learnt.push(q);
                                bt = bt.max(self.level[v]);
                            }
                        }
                    }
                    let pl = loop {
                        idx -= 1;
                        let l = self.trail[idx];
                        if seen[(l >> 1) as usize] {
                            break l;
                        }
                    };
                    let pv = (pl >> 1) as usize;
                    seen[pv] = false;
                    cnt -= 1;
                    if cnt == 0 {
                        learnt[0] = pl ^ 1;
                        break;
                    }
                    confl = self.reason[pv];
                    skip = 1;
                }
                learnt[1..]
                    .iter()
                    .for_each(|&l| seen[(l >> 1) as usize] = false);
                self.inc = self.inc.saturating_add((self.inc >> 4).max(1));
                self.backtrack_to(bt as usize);
                if learnt.len() == 1 {
                    self.enq(learnt[0], u32::MAX);
                } else {
                    if let Some(p) = learnt[1..]
                        .iter()
                        .position(|&l| self.level[(l >> 1) as usize] == bt)
                    {
                        learnt.swap(1, p + 1);
                    }
                    let (ci, first) = (self.clauses.len() as u32, learnt[0]);
                    self.watches[learnt[0] as usize].push(ci);
                    self.watches[learnt[1] as usize].push(ci);
                    self.clauses.push(learnt);
                    self.enq(first, ci);
                }
            } else {
                if restart_confls >= restart_limit && !self.lim.is_empty() {
                    self.backtrack_to(0);
                    restart_confls = 0;
                    restart_idx += 1;
                    restart_limit = 100 * luby(restart_idx);
                    continue;
                }
                let Some(v) = self.pick_branch_var() else {
                    return Some(self.val.iter().map(|&x| x > 0).collect());
                };
                self.lim.push(self.trail.len());
                self.enq(((v as u32) << 1) | u32::from(self.phase[v] < 0), u32::MAX);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn luby_sequence_matches_standard() {
        let got: Vec<usize> = (1..=15).map(luby).collect();
        assert_eq!(got, vec![1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }

    #[test]
    fn solves_sat_and_rejects_pigeonhole_unsat() {
        // Simple 3-SAT satisfiable instance.
        let mut s = Sat::new(3, 0);
        s.add(vec![0, 2]); // x0 v x1
        s.add(vec![1, 4]); // !x0 v x2
        s.add(vec![3, 5]); // !x1 v !x2
        let m = s.solve(100).expect("must be SAT");
        assert!(m[0] || m[1]);
        assert!(!m[0] || m[2]);
        assert!(!m[1] || !m[2]);

        // PHP(4, 3): 4 pigeons in 3 holes -> UNSAT (triggers conflicts & heap/Luby paths).
        let (pigeons, holes) = (4usize, 3usize);
        let mut u = Sat::new(pigeons * holes, pigeons * holes);
        let var = |p: usize, h: usize| -> u32 { ((p * holes + h) as u32) << 1 };
        for p in 0..pigeons {
            u.add((0..holes).map(|h| var(p, h)).collect());
        }
        for h in 0..holes {
            for p1 in 0..pigeons {
                for p2 in (p1 + 1)..pigeons {
                    u.add(vec![var(p1, h) | 1, var(p2, h) | 1]);
                }
            }
        }
        assert!(u.solve(2_000).is_none(), "PHP(4,3) must be UNSAT");
    }
}
