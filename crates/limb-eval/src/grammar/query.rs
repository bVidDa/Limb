//! Structural queries (`subtree`, `binder_count`, `variable_count`) directly over compact grammars.

use super::visit::{Cursor, Memory};
use super::{metrics, Id, Normal, Rule};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

const MAX_ROWS: usize = 262_144;
const MAX_CELLS: usize = 524_288;
const MAX_WORDS: usize = 2_097_152;

fn spend(fuel: &mut usize, n: usize) -> Option<()> {
    *fuel = fuel.checked_sub(n)?;
    Some(())
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Free(Id),
    Slot(Id),
}

type Row = Vec<(Key, BigUint)>;
type Acc = BTreeMap<Key, BigUint>;

struct Counter {
    fuel: usize,
    cells: usize,
    words: usize,
    modulus: Option<u64>,
}

impl Counter {
    fn add(&mut self, out: &mut Acc, key: Key, a: &BigUint, k: &BigUint) -> Option<()> {
        spend(&mut self.fuel, 1)?;
        if a.is_zero() || k.is_zero() {
            return Some(());
        }
        let x = a.bits().div_ceil(64) as usize;
        let y = k.bits().div_ceil(64) as usize;
        spend(&mut self.fuel, x.checked_mul(y)?.div_ceil(8))?;
        let dst = out.entry(key).or_default();
        let old = dst.bits().div_ceil(64) as usize;
        spend(&mut self.fuel, old)?;
        if self.modulus.is_none() && x + y > self.words + old + 1 {
            return None;
        }
        if k.is_one() {
            *dst += a;
        } else {
            *dst += a * k;
        }
        if let Some(m) = self.modulus {
            *dst %= m;
        }
        self.words = (self.words + old).checked_sub(dst.bits().div_ceil(64) as usize)?;
        Some(())
    }

    fn extend(&mut self, out: &mut Acc, row: &Row, k: &BigUint) -> Option<()> {
        for (key, n) in row {
            self.add(out, *key, n, k)?;
        }
        Some(())
    }

    fn count(mut self, rules: &[Rule], index: u64) -> Option<BigUint> {
        if rules.len() > MAX_ROWS || self.modulus == Some(0) {
            return None;
        }
        spend(&mut self.fuel, rules.len())?;
        let Ok(index) = Id::try_from(index) else {
            return Some(BigUint::ZERO);
        };
        let one = BigUint::from(1u8);
        let mut rows: Vec<Row> = Vec::with_capacity(rules.len());
        for r in rules {
            let at = |i: Id| &rows[i as usize];
            let mut out = Acc::new();
            match r {
                Rule::Var(i) => self.add(&mut out, Key::Free(*i), &one, &one)?,
                Rule::Param(i) => self.add(&mut out, Key::Slot(*i), &one, &one)?,
                Rule::Lam(b) => {
                    for (key, n) in at(*b) {
                        let key = match key {
                            Key::Free(0) => continue,
                            Key::Free(i) => Key::Free(i - 1),
                            Key::Slot(_) => *key,
                        };
                        self.add(&mut out, key, n, &one)?;
                    }
                }
                Rule::App(f, a) | Rule::Rep(_, f, a) => {
                    if let Rule::Rep(k, _, _) = r {
                        self.extend(&mut out, at(*f), &BigUint::from(*k))?;
                    } else {
                        self.extend(&mut out, at(*f), &one)?;
                    }
                    self.extend(&mut out, at(*a), &one)?;
                }
                Rule::Call(b, args) => {
                    for (key, n) in at(*b) {
                        spend(&mut self.fuel, 1)?;
                        let Key::Slot(i) = key else { return None };
                        self.extend(&mut out, at(*args.get(*i as usize)?), n)?;
                    }
                }
            }
            spend(&mut self.cells, out.len())?;
            rows.push(out.into_iter().filter(|(_, n)| !n.is_zero()).collect());
        }
        Some(
            rows.pop()?
                .into_iter()
                .find(|(k, _)| *k == Key::Free(index))
                .map(|(_, n)| n)
                .unwrap_or_default(),
        )
    }
}

fn close(
    rules: &mut Vec<Rule>,
    arity: &[usize],
    args: &[Id],
    x: Cursor,
    fuel: &mut usize,
    cells: &mut usize,
) -> Option<Id> {
    let n = arity[x.id as usize];
    let mut id = x.id;
    if x.repeat > 0 {
        let Rule::Rep(_, f, a) = rules[id as usize] else {
            return None;
        };
        id = Id::try_from(rules.len()).ok()?;
        rules.push(Rule::Rep(x.repeat, f, a));
    }
    if n == 0 {
        return Some(id);
    }
    spend(cells, n)?;
    spend(fuel, n)?;
    let actual = args.get(x.env..x.env.checked_add(n)?)?;
    let result = Id::try_from(rules.len()).ok()?;
    rules.push(Rule::Call(id, actual.into()));
    Some(result)
}

impl Normal {
    fn locate(&self, path: &str, fuel: &mut usize) -> Option<(Memory, Cursor)> {
        let mut mem = Memory::default();
        let mut x = self.root();
        for bit in path.bytes() {
            let (_, left, right) = mem.expose(&self.rules, x, fuel)?;
            x = match bit {
                b'0' => left?,
                b'1' => right?,
                _ => return None,
            };
        }
        Some((mem, x))
    }

    /// Measure `(nodes, binders, height)` of the subtree at unitary `path`.
    pub fn subtree(&self, path: &str, max_work: usize) -> Option<(BigUint, BigUint, BigUint)> {
        if max_work == 0 {
            return None;
        }
        if path.is_empty() {
            return Some((
                self.nodes.clone(),
                self.binders.clone(),
                self.height.clone(),
            ));
        }
        let mut fuel = max_work.min(MAX_CELLS);
        let (mem, x) = self.locate(path, &mut fuel)?;
        fuel += max_work.saturating_sub(MAX_CELLS);
        let bits = self
            .nodes
            .bits()
            .max(self.binders.bits())
            .max(self.height.bits())
            .max(65536);
        if mem.args.is_empty() && x.repeat == 0 {
            return metrics::measure(&self.rules[..=x.id as usize], bits, &mut fuel);
        }
        if self.rules.len() + mem.args.len() + 2 > MAX_ROWS {
            return None;
        }
        let mut cells = MAX_CELLS;
        spend(&mut fuel, self.rules.len() + mem.args.len())?;
        let mut arity: Vec<usize> = Vec::with_capacity(self.rules.len());
        for rule in &self.rules {
            let at = |i: Id| arity[i as usize];
            let n = match rule {
                Rule::Var(_) => 0,
                Rule::Param(i) => *i as usize + 1,
                Rule::Lam(b) => at(*b),
                Rule::App(f, a) | Rule::Rep(_, f, a) => at(*f).max(at(*a)),
                Rule::Call(_, args) => {
                    spend(&mut fuel, args.len())?;
                    spend(&mut cells, args.len())?;
                    args.iter().copied().map(at).max().unwrap_or(0)
                }
            };
            arity.push(n);
        }
        let mut rules = self.rules.clone();
        let mut args = Vec::with_capacity(mem.args.len());
        for arg in mem.args {
            args.push(close(
                &mut rules, &arity, &args, arg, &mut fuel, &mut cells,
            )?);
        }
        let id = close(&mut rules, &arity, &args, x, &mut fuel, &mut cells)?;
        metrics::measure(&rules[..=id as usize], bits, &mut fuel)
    }

    fn occurrences(
        &self,
        id: Id,
        index: u64,
        modulus: Option<u64>,
        fuel: usize,
    ) -> Option<BigUint> {
        Counter {
            fuel,
            cells: MAX_CELLS,
            words: MAX_WORDS,
            modulus,
        }
        .count(&self.rules[..=id as usize], index)
    }

    /// Count occurrences of the binder located at unitary `path` (optionally modulo `modulus`).
    pub fn binder_count(
        &self,
        path: &str,
        modulus: Option<u64>,
        max_work: usize,
    ) -> Option<BigUint> {
        let mut fuel = max_work.min(MAX_CELLS);
        let (mut mem, x) = self.locate(path, &mut fuel)?;
        let (0, Some(body), _) = mem.expose(&self.rules, x, &mut fuel)? else {
            return None;
        };
        self.occurrences(
            body.id,
            0,
            modulus,
            fuel + max_work.saturating_sub(MAX_CELLS),
        )
    }

    /// Count occurrences of De Bruijn level `level` (free context levels `0..context`, then root λs).
    pub fn variable_count(
        &self,
        level: u64,
        modulus: Option<u64>,
        max_work: usize,
    ) -> Option<BigUint> {
        let mut fuel = max_work.min(MAX_CELLS);
        let mut x = self.root();
        if level < self.context {
            return self.occurrences(x.id, self.context - 1 - level, modulus, max_work);
        }
        let mut mem = Memory::default();
        for _ in 0..=level - self.context {
            let (0, Some(body), _) = mem.expose(&self.rules, x, &mut fuel)? else {
                return None;
            };
            x = body;
        }
        self.occurrences(x.id, 0, modulus, fuel + max_work.saturating_sub(MAX_CELLS))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{grammar::Budget, Engine, Rank};
    use Rule::*;

    const WORK: usize = 320_000;

    fn form(rules: Vec<Rule>, context: u64) -> Normal {
        let mut fuel = WORK;
        let (nodes, binders, height) = metrics::measure(&rules, 65536, &mut fuel).unwrap();
        Normal {
            rules,
            nodes,
            binders,
            height,
            steps: None,
            work: 0,
            method: "test",
            context,
        }
    }

    fn count(n: u128) -> Option<BigUint> {
        Some(n.into())
    }

    #[test]
    fn captured_argument_is_not_captured_by_inner_lambda() {
        let g = form(
            vec![
                Param(0),
                Var(0),
                App(0, 1),
                Lam(2),
                App(0, 3),
                Call(4, Box::new([4])),
                Call(5, Box::new([1])),
                Lam(6),
            ],
            0,
        );
        assert_eq!(g.variable_count(0, None, WORK), count(4));
        assert_eq!(g.binder_count("", None, WORK), count(4));
        assert_eq!(g.binder_count("01", None, WORK), count(1));
        assert_eq!(g.binder_count("001", None, WORK), count(1));
        assert_eq!(g.variable_count(1, None, WORK), None);
        assert_eq!(g.binder_count("0", None, WORK), None);
        for p in ["00", "0100"] {
            assert_eq!(
                g.subtree(p, WORK),
                Some((5u32.into(), 1u32.into(), 4u32.into()))
            );
        }
        check_prefix(&g);
    }

    #[test]
    fn arithmetic_inside_repetitions() {
        let k = 1u128 << 100;
        let g = form(
            vec![
                Param(0),
                Param(1),
                Rep(k, 0, 1),
                Call(2, Box::new([2, 0])),
                Var(0),
                Var(1),
                Call(3, Box::new([5, 4])),
                Lam(6),
                Lam(7),
            ],
            0,
        );
        let x = (BigUint::from(1u8) << 200usize) + 1u8;
        assert_eq!(g.variable_count(0, None, WORK), Some(x.clone()));
        assert_eq!(g.variable_count(1, None, WORK), count(k));
        for m in [1, 2, 3, 97, u64::MAX] {
            assert_eq!(g.binder_count("", Some(m), WORK), Some(&x % m));
        }
        assert_eq!(
            g.subtree("001", WORK),
            Some(((&x << 1usize) - 3u8, BigUint::ZERO, (2 * k).into()))
        );
        assert_eq!(
            g.subtree("0001", WORK),
            Some(((2 * k - 1).into(), BigUint::ZERO, k.into()))
        );
        assert_eq!(g.binder_count("", Some(0), WORK), None);
        assert_eq!(g.binder_count("x", None, WORK), None);
        assert_eq!(g.variable_count(u64::MAX, None, WORK), None);
        assert_eq!(g.subtree("1", WORK), None);
        assert_eq!(g.subtree("001", 1), None);
        assert_eq!(g.subtree("", 0), None);
        assert_eq!(g.variable_count(0, None, 1), None);
    }

    fn check_prefix(g: &Normal) {
        fn walk(
            g: &Normal,
            path: &mut String,
            it: &mut impl Iterator<Item = u64>,
            levels: &mut Vec<u64>,
        ) -> (u64, u64, u64) {
            let t = it.next().unwrap();
            let (n, b, h) = match t {
                0 => {
                    levels.push(0);
                    path.push('0');
                    let (n, b, h) = walk(g, path, it, levels);
                    path.pop();
                    assert_eq!(
                        g.binder_count(path, None, WORK),
                        Some(levels.pop().unwrap().into())
                    );
                    (n, b + 1, h + 1)
                }
                1 => {
                    path.push('0');
                    let (n, b, h) = walk(g, path, it, levels);
                    path.pop();
                    path.push('1');
                    let (l, r, d) = walk(g, path, it, levels);
                    path.pop();
                    (n + l + 1, b + r, h.max(d) + 1)
                }
                _ => {
                    let i = levels.len() - 1 - (t - 2) as usize;
                    levels[i] += 1;
                    (1, 0, 1)
                }
            };
            assert_eq!(g.subtree(path, WORK), Some((n.into(), b.into(), h.into())));
            (n, b, h)
        }
        let mut levels = vec![0; g.context as usize];
        let mut it = g.prefix(4096, WORK).unwrap().into_iter();
        walk(g, &mut String::new(), &mut it, &mut levels);
        assert_eq!(it.next(), None);
        for (i, &n) in levels.iter().enumerate() {
            assert_eq!(g.variable_count(i as u64, None, WORK), Some(n.into()));
        }
    }

    #[test]
    fn all_paths_and_free_references() {
        let mut e = Engine::default();
        for context in [0, 1, 3] {
            for n in 0..120 {
                let t = e
                    .normalize_compact(&Rank::Small(n), context, Budget::default())
                    .unwrap();
                check_prefix(&t);
            }
        }
    }

    #[test]
    fn giant_forms() {
        let mut e = Engine::default();
        for n in [
            23_587_641, 70_129_833, 86_451_657, 86_459_433, 86_513_865, 86_949_321, 90_432_969,
            90_930_633, 92_174_841, 92_392_569, 97_260_561, 97_260_945, 50_118_297, 50_149_401,
            51_673_497, 23_248_329,
        ] {
            let g = e
                .normalize_compact(&Rank::Small(n), 0, Budget::default())
                .unwrap();
            let x = g.variable_count(0, None, WORK).unwrap();
            assert_eq!(g.binder_count("", Some(1024), WORK), Some(&x % 1024u64));
            let (nodes, b, h) = g.subtree("0", WORK).unwrap();
            assert_eq!(nodes, g.nodes);
            assert_eq!(b + 1u8, g.binders);
            assert_eq!(h + 1u8, g.height);
        }
    }
}
