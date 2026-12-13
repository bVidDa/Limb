//! Exact unfolded tree measurements `(nodes, binders, height)` computed directly over grammar rules.

use super::{Fuel, Id, Normal, Rule};
use num_bigint::BigUint;
use smallvec::SmallVec;
use std::rc::Rc;

const MAX_ROWS: usize = 262_144;
const MAX_PARAMS: usize = 4096;
const MAX_CELLS: usize = 524_288;
const MAX_WORDS: usize = 2_097_152;

struct Budget<'a, 'b> {
    fuel: &'a mut Fuel<'b>,
    bits: u64,
    cells: usize,
    words: usize,
}

impl Budget<'_, '_> {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.fuel.spend(n)
    }

    fn cells(&mut self, n: usize) -> Option<()> {
        self.cells = self.cells.checked_sub(n)?;
        self.spend(n)
    }

    fn store(&mut self, n: BigUint) -> Option<Num> {
        if n.bits() > self.bits {
            return None;
        }
        let words = n.bits().div_ceil(64) as usize;
        self.words = self.words.checked_sub(8 + 2 * words)?;
        Some(Num::Large(Rc::new(n)))
    }

    fn number(&mut self, n: u128) -> Option<Num> {
        if (u128::BITS - n.leading_zeros()) as u64 > self.bits {
            return None;
        }
        match u64::try_from(n) {
            Ok(x) => Some(Num::Small(x)),
            Err(_) => self.store(n.into()),
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Num {
    Small(u64),
    Large(Rc<BigUint>),
}
use Num::*;

const ZERO: Num = Small(0);
const ONE: Num = Small(1);

impl Num {
    fn into_big(self) -> BigUint {
        match self {
            Small(x) => x.into(),
            Large(x) => Rc::unwrap_or_clone(x),
        }
    }

    fn add(&self, x: &Self, b: &mut Budget<'_, '_>) -> Option<Self> {
        match (self, x) {
            (Small(0), y) | (y, Small(0)) => Some(y.clone()),
            (Small(a), Small(c)) => b.number(*a as u128 + *c as u128),
            (Large(a), Small(c)) | (Small(c), Large(a)) => {
                b.spend(a.bits().div_ceil(64) as usize)?;
                b.store(a.as_ref() + *c)
            }
            (Large(a), Large(c)) => {
                b.spend(a.bits().max(c.bits()).div_ceil(64) as usize)?;
                b.store(a.as_ref() + c.as_ref())
            }
        }
    }

    fn mul(&self, x: &Self, b: &mut Budget<'_, '_>) -> Option<Self> {
        match (self, x) {
            (Small(0), _) | (_, Small(0)) => Some(ZERO),
            (Small(1), y) | (y, Small(1)) => Some(y.clone()),
            (Small(a), Small(c)) => b.number(*a as u128 * *c as u128),
            (Large(a), Small(c)) | (Small(c), Large(a)) => {
                b.spend(a.bits().div_ceil(64) as usize)?;
                b.store(a.as_ref() * *c)
            }
            (Large(a), Large(c)) => {
                if a.bits() + c.bits() - 1 > b.bits {
                    return None;
                }
                let pairs = a.bits().div_ceil(64) * c.bits().div_ceil(64);
                b.spend(usize::try_from(pairs.div_ceil(8)).ok()?)?;
                b.store(a.as_ref() * c.as_ref())
            }
        }
    }
}

#[derive(Clone)]
struct Slot {
    copies: Num,
    depth: Num,
}

struct Row {
    nodes: Num,
    binders: Num,
    height: Num,
    params: SmallVec<[Slot; 1]>,
}

impl Row {
    fn new(nodes: Num, binders: Num, height: Num) -> Self {
        Self {
            nodes,
            binders,
            height,
            params: SmallVec::new(),
        }
    }

    fn grow(&mut self, n: usize, b: &mut Budget<'_, '_>) -> Option<()> {
        if n > MAX_PARAMS {
            return None;
        }
        if n > self.params.len() {
            b.cells(n - self.params.len())?;
            self.params.resize(
                n,
                Slot {
                    copies: ZERO,
                    depth: ZERO,
                },
            );
        }
        Some(())
    }

    fn insert(
        &mut self,
        src: &Self,
        copies: &Num,
        depth: &Num,
        b: &mut Budget<'_, '_>,
    ) -> Option<()> {
        self.nodes = self.nodes.add(&copies.mul(&src.nodes, b)?, b)?;
        self.binders = self.binders.add(&copies.mul(&src.binders, b)?, b)?;
        if src.height != ZERO {
            let h = depth.add(&src.height, b)?;
            if h > self.height {
                self.height = h;
            }
        }
        self.grow(src.params.len(), b)?;
        b.spend(src.params.len())?;
        for (dst, slot) in self.params.iter_mut().zip(&src.params) {
            if slot.copies != ZERO {
                dst.copies = dst.copies.add(&copies.mul(&slot.copies, b)?, b)?;
                let d = depth.add(&slot.depth, b)?;
                if d > dst.depth {
                    dst.depth = d;
                }
            }
        }
        Some(())
    }
}

fn evaluate(rule: &Rule, rows: &[Row], b: &mut Budget<'_, '_>) -> Option<Row> {
    let get = |id: Id| rows.get(id as usize);
    let mut row;
    match rule {
        Rule::Var(_) => row = Row::new(ONE, ZERO, ONE),
        Rule::Param(i) => {
            row = Row::new(ZERO, ZERO, ZERO);
            row.grow((*i as usize).checked_add(1)?, b)?;
            row.params[*i as usize].copies = ONE;
        }
        Rule::Lam(body) => {
            row = Row::new(ZERO, ONE, ZERO);
            row.insert(get(*body)?, &ONE, &ONE, b)?;
        }
        Rule::App(f, x) | Rule::Rep(_, f, x) => {
            let count = match rule {
                Rule::Rep(0, _, _) => return None,
                Rule::Rep(k, _, _) => b.number(*k)?,
                _ => ONE,
            };
            row = Row::new(count.clone(), ZERO, ZERO);
            row.insert(get(*f)?, &count, &count, b)?;
            row.insert(get(*x)?, &ONE, &count, b)?;
        }
        Rule::Call(body, args) => {
            let base = get(*body)?;
            row = Row::new(
                base.nodes.clone(),
                base.binders.clone(),
                base.height.clone(),
            );
            b.spend(base.params.len())?;
            for (j, slot) in base.params.iter().enumerate() {
                if slot.copies != ZERO {
                    row.insert(get(*args.get(j)?)?, &slot.copies, &slot.depth, b)?;
                }
            }
        }
    }
    Some(row)
}

pub(super) fn measure(
    rules: &[Rule],
    max_bits: u64,
    remaining: &mut usize,
) -> Option<(BigUint, BigUint, BigUint)> {
    let mut fuel = Fuel::new(*remaining);
    let result = measure_with(rules, max_bits, &mut fuel);
    *remaining = fuel.remaining;
    result
}

pub(super) fn measure_with(
    rules: &[Rule],
    max_bits: u64,
    fuel: &mut Fuel,
) -> Option<(BigUint, BigUint, BigUint)> {
    if rules.len() > MAX_ROWS || max_bits == 0 {
        return None;
    }
    let mut b = Budget {
        fuel,
        bits: max_bits,
        cells: MAX_CELLS,
        words: MAX_WORDS,
    };
    b.spend(rules.len())?;
    let mut rows = Vec::with_capacity(rules.len());
    for r in rules {
        rows.push(evaluate(r, &rows, &mut b)?);
    }
    let root = rows.pop()?;
    if !root.params.is_empty() {
        return None;
    }
    drop(rows);
    Some((
        root.nodes.into_big(),
        root.binders.into_big(),
        root.height.into_big(),
    ))
}

#[derive(Clone)]
struct BlcSlot {
    copies: Num,
    lam_depth_sum: Num,
}

struct BlcRow {
    bits: Num,
    free: SmallVec<[(u32, Num); 2]>,
    total_free: Num,
    params: SmallVec<[BlcSlot; 1]>,
}

impl BlcRow {
    fn new(bits: Num) -> Self {
        Self {
            bits,
            free: SmallVec::new(),
            total_free: ZERO,
            params: SmallVec::new(),
        }
    }

    fn grow_params(&mut self, n: usize, b: &mut Budget<'_, '_>) -> Option<()> {
        if n > MAX_PARAMS {
            return None;
        }
        if n > self.params.len() {
            b.cells(n - self.params.len())?;
            self.params.resize(
                n,
                BlcSlot {
                    copies: ZERO,
                    lam_depth_sum: ZERO,
                },
            );
        }
        Some(())
    }

    fn add_free(&mut self, idx: u32, count: &Num, b: &mut Budget<'_, '_>) -> Option<()> {
        if *count == ZERO {
            return Some(());
        }
        self.total_free = self.total_free.add(count, b)?;
        match self.free.binary_search_by_key(&idx, |&(k, _)| k) {
            Ok(pos) => {
                self.free[pos].1 = self.free[pos].1.add(count, b)?;
            }
            Err(pos) => {
                b.cells(1)?;
                self.free.insert(pos, (idx, count.clone()));
            }
        }
        Some(())
    }

    fn insert(
        &mut self,
        src: &Self,
        copies: &Num,
        lam_depth_sum: &Num,
        b: &mut Budget<'_, '_>,
    ) -> Option<()> {
        let base = copies.mul(&src.bits, b)?;
        let lift = lam_depth_sum.mul(&src.total_free, b)?;
        self.bits = self.bits.add(&base, b)?.add(&lift, b)?;
        b.spend(src.free.len())?;
        for (idx, cnt) in &src.free {
            let scaled = copies.mul(cnt, b)?;
            self.add_free(*idx, &scaled, b)?;
        }
        self.grow_params(src.params.len(), b)?;
        b.spend(src.params.len())?;
        for (dst, slot) in self.params.iter_mut().zip(&src.params) {
            if slot.copies != ZERO {
                let c = copies.mul(&slot.copies, b)?;
                let d1 = copies.mul(&slot.lam_depth_sum, b)?;
                let d2 = lam_depth_sum.mul(&slot.copies, b)?;
                dst.copies = dst.copies.add(&c, b)?;
                dst.lam_depth_sum = dst.lam_depth_sum.add(&d1, b)?.add(&d2, b)?;
            }
        }
        Some(())
    }
}

fn eval_blc(rule: &Rule, rows: &[BlcRow], b: &mut Budget<'_, '_>) -> Option<BlcRow> {
    let get = |id: Id| rows.get(id as usize);
    let mut row;
    match rule {
        Rule::Var(v) => {
            row = BlcRow::new(b.number(u128::from(*v) + 2)?);
            row.add_free(*v, &ONE, b)?;
        }
        Rule::Param(i) => {
            row = BlcRow::new(ZERO);
            row.grow_params((*i as usize).checked_add(1)?, b)?;
            row.params[*i as usize].copies = ONE;
        }
        Rule::Lam(body) => {
            let src = get(*body)?;
            row = BlcRow::new(Small(2).add(&src.bits, b)?);
            b.spend(src.free.len())?;
            for (idx, cnt) in &src.free {
                if *idx > 0 {
                    row.add_free(*idx - 1, cnt, b)?;
                }
            }
            row.grow_params(src.params.len(), b)?;
            b.spend(src.params.len())?;
            for (dst, slot) in row.params.iter_mut().zip(&src.params) {
                if slot.copies != ZERO {
                    dst.copies = slot.copies.clone();
                    dst.lam_depth_sum = slot.lam_depth_sum.add(&slot.copies, b)?;
                }
            }
        }
        Rule::App(f, x) | Rule::Rep(_, f, x) => {
            let count = match rule {
                Rule::Rep(0, _, _) => return None,
                Rule::Rep(k, _, _) => b.number(*k)?,
                _ => ONE,
            };
            row = BlcRow::new(Small(2).mul(&count, b)?);
            row.insert(get(*f)?, &count, &ZERO, b)?;
            row.insert(get(*x)?, &ONE, &ZERO, b)?;
        }
        Rule::Call(body, args) => {
            let base = get(*body)?;
            if !base.free.is_empty() {
                return None;
            }
            row = BlcRow::new(base.bits.clone());
            b.spend(base.params.len())?;
            for (j, slot) in base.params.iter().enumerate() {
                if slot.copies != ZERO {
                    row.insert(get(*args.get(j)?)?, &slot.copies, &slot.lam_depth_sum, b)?;
                }
            }
        }
    }
    Some(row)
}

pub(super) fn blc_bits_with(rules: &[Rule], max_bits: u64, fuel: &mut Fuel) -> Option<BigUint> {
    if rules.len() > MAX_ROWS || max_bits == 0 {
        return None;
    }
    let mut b = Budget {
        fuel,
        bits: max_bits,
        cells: MAX_CELLS,
        words: MAX_WORDS,
    };
    b.spend(rules.len())?;
    let mut rows = Vec::with_capacity(rules.len());
    for r in rules {
        rows.push(eval_blc(r, &rows, &mut b)?);
    }
    let root = rows.pop()?;
    if !root.params.is_empty() {
        return None;
    }
    Some(root.bits.into_big())
}

impl Normal {
    /// Exact unfolded Binary Lambda Calculus (BLC) bit-length computed directly over grammar rules
    /// without unfolding the normal form.
    pub fn blc_bits(&self) -> Option<BigUint> {
        let max_bits = self
            .nodes
            .bits()
            .saturating_add(self.height.bits())
            .saturating_add(64)
            .max(65_536);
        let mut fuel = Fuel::new(4_000_000);
        blc_bits_with(&self.rules, max_bits, &mut fuel)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Rule::*;

    fn run(rules: &[Rule], bits: u64) -> Option<(BigUint, BigUint, BigUint)> {
        let mut fuel = 1_000_000;
        measure(rules, bits, &mut fuel)
    }

    #[test]
    fn composed_slots_count_every_copy() {
        let rules = [
            Param(0),
            Lam(0),
            App(0, 1),
            Call(2, Box::new([2])),
            Var(0),
            Call(3, Box::new([4])),
            Lam(5),
        ];
        assert_eq!(
            run(&rules, 3),
            Some((7u32.into(), 4u32.into(), 6u32.into()))
        );
        assert!(run(&rules, 2).is_none());
        let mut fuel = rules.len();
        assert!(measure(&rules, 64, &mut fuel).is_none());
    }

    #[test]
    fn repeated_substitution_beyond_u128() {
        let k = 1u128 << 100;
        let rules = [
            Param(0),
            Rep(k, 0, 0),
            Var(0),
            Rep(k, 2, 2),
            Call(1, Box::new([3])),
            Lam(4),
        ];
        let n = (BigUint::from(1u8) << 201usize) + BigUint::from(4 * k + 1);
        assert_eq!(run(&rules, 202), Some((n, 1u8.into(), (2 * k + 2).into())));
        assert!(run(&rules, 201).is_none());
    }

    #[test]
    fn invalid_and_open_macros() {
        assert!(run(&[], 64).is_none());
        assert!(run(&[Param(0)], 64).is_none());
        assert!(run(&[Param(u32::MAX)], 64).is_none());
        assert!(run(&[Lam(0)], 64).is_none());
        assert!(run(&[Var(0), Rep(0, 0, 0)], 64).is_none());
        assert!(run(&[Param(1), Call(0, Box::new([]))], 64).is_none());
    }

    #[test]
    fn blc_bits_matches_unfolded_and_nested_calls() {
        use crate::{grammar::Budget as GrammarBudget, Engine, Limits, Status};
        use limb_codec::{blc, lid};

        // Nested call capturing free Var(0) under multiple lambda depths:
        // r7 = λx. (x (λa. x a)) (λb. (x (λa. x a)) b) -> exact BLC length = 38 bits.
        let rules = [
            Param(0),
            Var(0),
            App(0, 1),
            Lam(2),
            App(0, 3),
            Call(4, Box::new([4])),
            Call(5, Box::new([1])),
            Lam(6),
        ];
        let mut fuel = Fuel::new(100_000);
        assert_eq!(blc_bits_with(&rules, 64, &mut fuel), Some(38u32.into()));

        // Differential check against exact unfolded BLC string length on 0..512.
        let mut engine = Engine::default();
        let mut tree = Vec::new();
        let mut out = Vec::new();
        let limits = Limits {
            context: 0,
            steps: 2048,
            nodes: 8192,
        };
        for n in 0..512u64 {
            lid::decode(n, 0, &mut tree).unwrap();
            let (status, _) = engine.normalize_tree(&tree, limits, &mut out).unwrap();
            if status != Status::Normal {
                continue;
            }
            let expected = blc::format_blc(&out).unwrap().len();
            let normal = engine
                .normalize_compact_tree(&tree, 0, GrammarBudget::default())
                .unwrap();
            assert_eq!(
                normal.blc_bits(),
                Some(BigUint::from(expected)),
                "BLC bits mismatch at LID {n}"
            );
        }
    }
}
