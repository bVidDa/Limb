use super::{Id, Normal, Rule};

#[derive(Clone, Copy)]
pub(super) struct Cursor {
    pub(super) id: Id,
    pub(super) env: usize,
    levels: usize,
    depth: u64,
    pub(super) repeat: u128,
}

#[derive(Default)]
pub(super) struct Memory {
    levels: Vec<(u64, usize)>,
    pub(super) args: Vec<Cursor>,
}

impl Memory {
    pub(super) fn expose(
        &mut self,
        rules: &[Rule],
        mut x: Cursor,
        fuel: &mut usize,
    ) -> Option<(u64, Option<Cursor>, Option<Cursor>)> {
        loop {
            *fuel = fuel.checked_sub(1)?;
            match &rules[x.id as usize] {
                Rule::Param(i) => {
                    let arg = self.args[x.env + *i as usize];
                    x = Cursor {
                        depth: x.depth,
                        ..arg
                    };
                }
                Rule::Call(body, args) => {
                    *fuel = fuel.checked_sub(args.len())?;
                    let base = self.args.len();
                    for &id in args {
                        let arg = match rules[id as usize] {
                            Rule::Param(i) => self.args[x.env + i as usize],
                            _ => Cursor { id, ..x },
                        };
                        self.args.push(arg);
                    }
                    x = Cursor {
                        id: *body,
                        env: base,
                        levels: 0,
                        ..x
                    };
                }
                Rule::Var(i) => {
                    let mut n = *i;
                    let mut link = x.levels;
                    while link != 0 {
                        *fuel = fuel.checked_sub(1)?;
                        let (level, next) = self.levels[link - 1];
                        if n == 0 {
                            return Some((x.depth - level + 1, None, None));
                        }
                        link = next;
                        n -= 1;
                    }
                    return Some((x.depth + u64::from(n) + 2, None, None));
                }
                Rule::Lam(b) => {
                    self.levels.push((x.depth, x.levels));
                    return Some((
                        0,
                        Some(Cursor {
                            id: *b,
                            levels: self.levels.len(),
                            depth: x.depth + 1,
                            ..x
                        }),
                        None,
                    ));
                }
                Rule::App(f, a) | Rule::Rep(_, f, a) => {
                    let k = if x.repeat != 0 {
                        x.repeat
                    } else if let Rule::Rep(k, ..) = rules[x.id as usize] {
                        k
                    } else {
                        1
                    };
                    let left = Cursor {
                        id: *f,
                        repeat: 0,
                        ..x
                    };
                    let right = Cursor {
                        id: if k == 1 { *a } else { x.id },
                        repeat: k - 1,
                        ..x
                    };
                    return Some((1, Some(left), Some(right)));
                }
            }
        }
    }
}

impl Normal {
    pub(super) fn root(&self) -> Cursor {
        Cursor {
            id: (self.rules.len() - 1) as Id,
            env: 0,
            levels: 0,
            depth: 0,
            repeat: 0,
        }
    }

    /// Unitary preorder tape: `0` = λ, `1` = App, `i + 2` = Var(i).
    pub fn prefix(&self, length: usize, mut fuel: usize) -> Option<Vec<u64>> {
        let mut mem = Memory::default();
        let mut out = Vec::new();
        let mut stack = vec![self.root()];
        while out.len() < length {
            let Some(cur) = stack.pop() else {
                break;
            };
            let (token, left, right) = mem.expose(&self.rules, cur, &mut fuel)?;
            out.push(token);
            if let Some(r) = right {
                stack.push(r);
            }
            if let Some(l) = left {
                stack.push(l);
            }
        }
        Some(out)
    }

    /// Query a single token along a unitary path (`'0'` descends under λ or into fun, `'1'` into arg).
    pub fn token(&self, path: &str, mut fuel: usize) -> Option<u64> {
        let mut mem = Memory::default();
        let mut cur = self.root();
        for bit in path.bytes() {
            let (_, left, right) = mem.expose(&self.rules, cur, &mut fuel)?;
            cur = match bit {
                b'0' => left?,
                b'1' => right?,
                _ => return None,
            };
        }
        Some(mem.expose(&self.rules, cur, &mut fuel)?.0)
    }
}
