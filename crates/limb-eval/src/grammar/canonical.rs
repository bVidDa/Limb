//! Canonical hash-consed instantiation for proving exact equality between compact grammars.

use super::{Id, Normal, Rule};
use std::collections::{hash_map::Entry, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Var(u32),
    Lam(Id),
    Rep(u128, Id, Id),
}

#[derive(Default)]
struct Arena {
    left: usize,
    ids: HashMap<Node, Id>,
    nodes: Vec<(Node, u32)>,
    lifted: HashMap<(Id, u32), Id>,
    pending: Vec<(Id, u32, bool)>,
}

impl Arena {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.left = self.left.checked_sub(n)?;
        Some(())
    }

    fn width(&self, id: Id) -> u32 {
        self.nodes[id as usize].1
    }

    fn intern(&mut self, mut node: Node) -> Option<Id> {
        let w = match node {
            Node::Var(i) => i.checked_add(1)?,
            Node::Lam(x) => self.width(x).saturating_sub(1),
            Node::Rep(k, f, x) => {
                if k == 0 {
                    return Some(x);
                }
                if let Node::Rep(m, g, y) = self.nodes[x as usize].0 {
                    if f == g {
                        node = Node::Rep(k.checked_add(m)?, f, y);
                    }
                }
                self.width(f).max(self.width(x))
            }
        };
        match self.ids.entry(node) {
            Entry::Occupied(e) => Some(*e.get()),
            Entry::Vacant(e) => {
                let id = Id::try_from(self.nodes.len()).ok()?;
                self.nodes.push((node, w));
                e.insert(id);
                Some(id)
            }
        }
    }

    fn ready(&self, id: Id, cut: u32) -> Option<Id> {
        if self.width(id) <= cut {
            Some(id)
        } else {
            self.lifted.get(&(id, cut)).copied()
        }
    }

    fn lift(&mut self, root: Id) -> Option<Id> {
        if let Some(id) = self.ready(root, 0) {
            return Some(id);
        }
        self.pending.push((root, 0, false));
        while let Some((id, cut, finish)) = self.pending.pop() {
            if self.ready(id, cut).is_some() {
                continue;
            }
            if !finish {
                self.spend(1)?;
            }
            let node = match self.nodes[id as usize].0 {
                Node::Var(i) => Node::Var(i.checked_add(1)?),
                Node::Lam(b) => {
                    let d = cut.checked_add(1)?;
                    if !finish {
                        self.pending.push((id, cut, true));
                        self.pending.push((b, d, false));
                        continue;
                    }
                    Node::Lam(self.ready(b, d)?)
                }
                Node::Rep(k, f, x) => {
                    if !finish {
                        self.pending.push((id, cut, true));
                        self.pending.push((f, cut, false));
                        self.pending.push((x, cut, false));
                        continue;
                    }
                    Node::Rep(k, self.ready(f, cut)?, self.ready(x, cut)?)
                }
            };
            let u = self.intern(node)?;
            self.lifted.insert((id, cut), u);
        }
        self.ready(root, 0)
    }

    fn instantiate(&mut self, rules: &[Rule]) -> Option<Id> {
        type Env = Rc<[Id]>;
        enum Task {
            Eval(Id, Env),
            Save(Id, Env),
            Bind(Id, usize),
            Lam,
            Rep(u128),
        }
        use Task::*;

        self.spend(rules.len())?;
        let mut dependent = Vec::with_capacity(rules.len());
        for r in rules {
            let dep = |i: Id| dependent[i as usize];
            let flag = match r {
                Rule::Var(_) => false,
                Rule::Param(_) => true,
                Rule::Lam(b) => dep(*b),
                Rule::App(f, x) | Rule::Rep(_, f, x) => dep(*f) || dep(*x),
                Rule::Call(_, args) => {
                    self.spend(args.len())?;
                    args.iter().any(|&a| dep(a))
                }
            };
            dependent.push(flag);
        }
        let empty: Env = Rc::from([]);
        let mut todo = vec![Eval(
            Id::try_from(rules.len().checked_sub(1)?).ok()?,
            empty.clone(),
        )];
        let mut vals = Vec::new();
        let mut memo = HashMap::new();
        while let Some(t) = todo.pop() {
            match t {
                Eval(i, mut env) => {
                    if !dependent[i as usize] {
                        env = empty.clone();
                    }
                    self.spend(1 + env.len())?;
                    let rule = &rules[i as usize];
                    match rule {
                        Rule::Var(v) => {
                            vals.push(self.intern(Node::Var(*v))?);
                            continue;
                        }
                        Rule::Param(p) => {
                            vals.push(*env.get(*p as usize)?);
                            continue;
                        }
                        _ => (),
                    }
                    if let Some(&v) = memo.get(&(i, env.clone())) {
                        vals.push(v);
                        continue;
                    }
                    todo.push(Save(i, env.clone()));
                    match rule {
                        Rule::Lam(b) => {
                            if !env.is_empty() {
                                env = env
                                    .iter()
                                    .map(|&id| self.lift(id))
                                    .collect::<Option<Env>>()?;
                            }
                            todo.push(Lam);
                            todo.push(Eval(*b, env));
                        }
                        Rule::App(f, x) | Rule::Rep(_, f, x) => {
                            let k = if let Rule::Rep(k, ..) = rule { *k } else { 1 };
                            todo.push(Rep(k));
                            todo.push(Eval(*x, env.clone()));
                            todo.push(Eval(*f, env));
                        }
                        Rule::Call(b, args) => {
                            self.spend(args.len())?;
                            todo.push(Bind(*b, args.len()));
                            todo.extend(args.iter().rev().map(|&i| Eval(i, env.clone())));
                        }
                        Rule::Param(_) | Rule::Var(_) => unreachable!(),
                    }
                }
                Save(i, env) => {
                    memo.insert((i, env), *vals.last()?);
                }
                Bind(b, n) => {
                    let start = vals.len().checked_sub(n)?;
                    let args = Rc::from(&vals[start..]);
                    vals.truncate(start);
                    todo.push(Eval(b, args));
                }
                Lam => {
                    let b = vals.pop()?;
                    vals.push(self.intern(Node::Lam(b))?);
                }
                Rep(k) => {
                    let x = vals.pop()?;
                    let f = vals.pop()?;
                    vals.push(self.intern(Node::Rep(k, f, x))?);
                }
            }
        }
        vals.pop()
    }
}

pub(super) fn roots(forms: &[&Normal], work: usize) -> Option<Vec<Id>> {
    let mut arena = Arena {
        left: work.min(1_000_000),
        ..Arena::default()
    };
    forms.iter().map(|f| arena.instantiate(f.rules())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use Rule::*;

    fn form(rules: Vec<Rule>) -> Normal {
        Normal {
            rules,
            nodes: 0u8.into(),
            binders: 0u8.into(),
            height: 0u8.into(),
            steps: None,
            work: 0,
            method: "test",
            context: 0,
        }
    }

    #[test]
    fn shift_free_references_only() {
        let macro_form = form(vec![
            Param(0),
            Lam(0),
            Var(0),
            Var(1),
            App(3, 2),
            Lam(4),
            App(2, 5),
            Call(1, Box::new([6])),
            Lam(7),
        ]);
        let plain = |i| {
            form(vec![
                Var(0),
                Var(1),
                Var(i),
                App(2, 0),
                Lam(3),
                App(1, 4),
                Lam(5),
                Lam(6),
            ])
        };
        let ids = roots(&[&macro_form, &plain(2), &plain(1)], 200).unwrap();
        assert_eq!(ids[0], ids[1]);
        assert_ne!(ids[1], ids[2]);
    }

    #[test]
    fn merge_runs_and_detect_overflow() {
        let run = |n| form(vec![Var(1), Var(0), Rep(n, 0, 1), Lam(2), Lam(3)]);
        let split = |n| {
            form(vec![
                Var(1),
                Var(0),
                Rep(n, 0, 1),
                App(0, 2),
                Lam(3),
                Lam(4),
            ])
        };
        let n = 1u128 << 110;
        let ids = roots(&[&run(n + 1), &split(n), &run(n)], 100).unwrap();
        assert_eq!(ids[0], ids[1]);
        assert_ne!(ids[1], ids[2]);
        assert!(roots(&[&split(u128::MAX)], 100).is_none());
        assert!(roots(&[&run(n)], 1).is_none());
    }

    #[test]
    fn deep_dag_stays_iterative() {
        let mut rules = vec![Var(0)];
        rules.extend((0..30_000).map(Lam));
        let f = form(rules);
        let ids = roots(&[&f, &f], 200_000).unwrap();
        assert_eq!(ids[0], ids[1]);
    }
}
