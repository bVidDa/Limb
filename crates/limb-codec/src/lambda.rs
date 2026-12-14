//! Classic λ-calculus and Tromp `.lam` / De Bruijn parser, preorder `Node` lowering,
//! pretty-printers (`format_lam`, `format_db`), and exact size metrics.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible, zero OS/FS dependencies.

use crate::{prelude::PRELUDE_LAM, Node, APP};
use smallvec::SmallVec;
use std::collections::HashSet;
use std::fmt;

/// Maximum nesting depth permitted during parsing and AST lowering.
pub const MAX_DEPTH: usize = 10_000;

/// Structured parse or lowering error with 1-based `(line, col)` location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LamError {
    pub message: String,
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for LamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.col, self.message)
    }
}

impl std::error::Error for LamError {}

fn err(msg: impl Into<String>, line: usize, col: usize) -> LamError {
    LamError {
        message: msg.into(),
        line,
        col,
    }
}

/// Parse a closed classic λ-calculus / Tromp `.lam` / De Bruijn term into a preorder `Node` tape.
pub fn parse_lam(src: &str) -> Result<Vec<Node>, LamError> {
    let mut p = Parser {
        toks: tokenize(src)?,
        pos: 0,
        arena: Vec::new(),
        depth: 0,
    };
    let root = p.parse_program()?;
    lower(&p.arena, root)
}

/// Parse `src` with the 30-definition pure-β functional prelude ([`PRELUDE_LAM`]) available in scope.
///
/// Parses `src` first so all syntax and unbound-variable diagnostics retain exact 1-based user
/// `(line, col)` locations, then prepends only transitively referenced prelude bindings (zero
/// overhead on already-closed user terms).
pub fn parse_lam_with_prelude(src: &str) -> Result<Vec<Node>, LamError> {
    let mut p = Parser {
        toks: tokenize(src)?,
        pos: 0,
        arena: Vec::new(),
        depth: 0,
    };
    let user_root = p.parse_program()?;
    let mut needed = HashSet::new();
    collect_free_vars(&p.arena, user_root, &[], &mut needed)?;
    if needed.is_empty() {
        return lower(&p.arena, user_root);
    }

    p.toks = tokenize(PRELUDE_LAM)?;
    p.pos = 0;
    p.depth = 0;
    let prelude_bindings = p.parse_bindings(false)?;
    let mut keep = vec![false; prelude_bindings.len()];
    for (idx, &(is_rec, name, ref params, rhs, _, _)) in prelude_bindings.iter().enumerate().rev() {
        if needed.contains(name) {
            keep[idx] = true;
            let mut bound: Vec<Option<&str>> = params.iter().map(|&par| Some(par)).collect();
            if is_rec {
                bound.push(Some(name));
            }
            collect_free_vars(&p.arena, rhs, &bound, &mut needed)?;
        }
    }
    let selected: Vec<BindRow<'_>> = prelude_bindings
        .into_iter()
        .zip(keep)
        .filter_map(|(row, used)| used.then_some(row))
        .collect();
    let root = if selected.is_empty() {
        user_root
    } else {
        p.wrap(selected, user_root)
    };
    lower(&p.arena, root)
}

fn collect_free_vars<'a>(
    arena: &[Expr<'a>],
    root: usize,
    initial_bound: &[Option<&'a str>],
    out: &mut HashSet<&'a str>,
) -> Result<(), LamError> {
    enum Task {
        Visit(usize),
        Pop(usize),
    }
    let mut env: Vec<Option<&'a str>> = initial_bound.to_vec();
    let mut stack = vec![Task::Visit(root)];
    while let Some(task) = stack.pop() {
        match task {
            Task::Pop(n) => env.truncate(env.len() - n),
            Task::Visit(mut id) => {
                let mut pushed = 0usize;
                while let ExprKind::Lam(name, body) = arena[id].0 {
                    env.push(name);
                    pushed += 1;
                    if env.len() > MAX_DEPTH {
                        let Expr(_, l, c) = arena[id];
                        return Err(err("maximum binder depth exceeded", l, c));
                    }
                    id = body;
                }
                if pushed > 0 {
                    stack.push(Task::Pop(pushed));
                }
                let Expr(ref kind, l, c) = arena[id];
                match *kind {
                    ExprKind::Lam(_, _) => unreachable!(),
                    ExprKind::App(f, a) => {
                        stack.push(Task::Visit(a));
                        stack.push(Task::Visit(f));
                    }
                    ExprKind::Var(name) => {
                        if name != "fix" && name != "\0fix" && !env.contains(&Some(name)) {
                            out.insert(name);
                        }
                    }
                    ExprKind::DeBruijn(idx) => {
                        if idx == 0 || idx > env.len() as u64 {
                            return Err(err(format!("De Bruijn index {idx} out of scope"), l, c));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tok<'a> {
    Lam,
    Dot,
    LParen,
    RParen,
    Eq,
    Semi,
    Let,
    Rec,
    In,
    Ident(&'a str),
    Num(u64),
    Eof,
}

#[derive(Clone, Copy)]
struct Token<'a>(Tok<'a>, usize, usize);

fn tokenize(src: &str) -> Result<Vec<Token<'_>>, LamError> {
    let (mut out, mut line, mut col) = (Vec::new(), 1usize, 1usize);
    let mut it = src.char_indices().peekable();
    while let Some(&(idx, c)) = it.peek() {
        if c.is_whitespace() {
            it.next();
            if c == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        } else if c == '#' || c == '-' {
            let start = col;
            it.next();
            col += 1;
            if c == '-' && it.peek().map(|&(_, ch)| ch) != Some('-') {
                return Err(err("unexpected '-' (use '--' for comments)", line, start));
            }
            while it.peek().is_some_and(|&(_, ch)| ch != '\n') {
                it.next();
                col += 1;
            }
        } else if c.is_ascii_digit() {
            let mut end = idx;
            while let Some(&(j, _)) = it.peek().filter(|(_, d)| d.is_ascii_digit()) {
                it.next();
                col += 1;
                end = j + 1;
            }
            let v = src[idx..end]
                .parse::<u64>()
                .map_err(|_| err("De Bruijn overflow", line, col))?;
            out.push(Token(Tok::Num(v), line, col - (end - idx)));
        } else if (c.is_alphabetic() && c != 'λ') || c == '_' {
            let (tl, tc, mut end) = (line, col, idx);
            while let Some(&(j, ch)) = it
                .peek()
                .filter(|(_, ch)| (ch.is_alphanumeric() && *ch != 'λ') || *ch == '_' || *ch == '\'')
            {
                it.next();
                col += 1;
                end = j + ch.len_utf8();
            }
            let tok = match &src[idx..end] {
                "let" => Tok::Let,
                "rec" => Tok::Rec,
                "in" => Tok::In,
                s => Tok::Ident(s),
            };
            out.push(Token(tok, tl, tc));
        } else {
            let kind = match c {
                '\\' | 'λ' => Tok::Lam,
                '.' => Tok::Dot,
                '(' => Tok::LParen,
                ')' => Tok::RParen,
                '=' => Tok::Eq,
                ';' => Tok::Semi,
                other => return Err(err(format!("unexpected character '{other}'"), line, col)),
            };
            out.push(Token(kind, line, col));
            it.next();
            col += 1;
        }
    }
    out.push(Token(Tok::Eof, line, col));
    Ok(out)
}

enum ExprKind<'a> {
    Var(&'a str),
    DeBruijn(u64),
    Lam(Option<&'a str>, usize),
    App(usize, usize),
}

struct Expr<'a>(ExprKind<'a>, usize, usize);

type BindRow<'a> = (bool, &'a str, Vec<&'a str>, usize, usize, usize);

struct Parser<'a> {
    toks: Vec<Token<'a>>,
    pos: usize,
    arena: Vec<Expr<'a>>,
    depth: usize,
}

impl<'a> Parser<'a> {
    #[inline]
    fn peek(&self) -> Token<'a> {
        self.toks[self.pos]
    }

    fn bump(&mut self) -> Token<'a> {
        let t = self.toks[self.pos];
        self.pos = (self.pos + 1).min(self.toks.len() - 1);
        t
    }

    fn alloc(&mut self, kind: ExprKind<'a>, line: usize, col: usize) -> usize {
        self.arena.push(Expr(kind, line, col));
        self.arena.len() - 1
    }

    /// `stop`: `None` = unbounded, `Some(0)` = stop at next binding in `let`, `Some(c)` = indent <= c.
    fn at_stop(&self, stop: Option<usize>) -> bool {
        let Token(k, line, col) = self.peek();
        if matches!(k, Tok::Eof | Tok::RParen | Tok::Semi | Tok::In) {
            return true;
        }
        let prev = self.pos.checked_sub(1).map_or(0, |i| self.toks[i].1);
        line > prev && stop.is_some_and(|s| if s == 0 { self.is_binding() } else { col <= s })
    }

    fn is_binding(&self) -> bool {
        let (mut p, line) = (self.pos, self.toks[self.pos].1);
        if self.toks[p].0 == Tok::Rec {
            p += 1;
        }
        let start = p;
        while self
            .toks
            .get(p)
            .is_some_and(|t| t.1 == line && matches!(t.0, Tok::Ident(_)))
        {
            p += 1;
        }
        p > start
            && self
                .toks
                .get(p)
                .is_some_and(|t| t.1 == line && t.0 == Tok::Eq)
    }

    fn parse_bindings(&mut self, in_let: bool) -> Result<Vec<BindRow<'a>>, LamError> {
        let mut list = Vec::new();
        while (!in_let || self.peek().0 != Tok::In) && self.is_binding() {
            let stop = Some(if in_let { 0 } else { self.peek().2 });
            let is_rec = self.peek().0 == Tok::Rec && (self.bump().0 == Tok::Rec);
            let Token(Tok::Ident(name), line, col) = self.bump() else {
                unreachable!()
            };
            let mut params = Vec::new();
            while let Tok::Ident(p) = self.peek().0 {
                self.bump();
                params.push(p);
            }
            self.bump(); // '=' guaranteed by is_binding
            let rhs = self.parse_expr(stop)?;
            if self.peek().0 == Tok::Semi {
                self.bump();
            }
            list.push((is_rec, name, params, rhs, line, col));
        }
        Ok(list)
    }

    fn wrap(&mut self, bindings: Vec<BindRow<'a>>, mut body: usize) -> usize {
        for (is_rec, name, params, mut rhs, l, c) in bindings.into_iter().rev() {
            for p in params.into_iter().rev() {
                rhs = self.alloc(ExprKind::Lam(Some(p), rhs), l, c);
            }
            if is_rec {
                let f = self.alloc(ExprKind::Lam(Some(name), rhs), l, c);
                let y = self.alloc(ExprKind::Var("\0fix"), l, c);
                rhs = self.alloc(ExprKind::App(y, f), l, c);
            }
            let lam = self.alloc(ExprKind::Lam(Some(name), body), l, c);
            body = self.alloc(ExprKind::App(lam, rhs), l, c);
        }
        body
    }

    fn parse_program(&mut self) -> Result<usize, LamError> {
        let bindings = self.parse_bindings(false)?;
        let Token(k, l, c) = self.peek();
        if k == Tok::Eof {
            return Err(err(
                if bindings.is_empty() {
                    "empty input"
                } else {
                    "expected main expression"
                },
                l,
                c,
            ));
        }
        let main = self.parse_expr(None)?;
        let Token(ek, el, ec) = self.peek();
        if ek != Tok::Eof {
            return Err(err(format!("unexpected token {ek:?}"), el, ec));
        }
        Ok(self.wrap(bindings, main))
    }

    fn parse_expr(&mut self, stop: Option<usize>) -> Result<usize, LamError> {
        let Token(k, l, c) = self.peek();
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(err("maximum nesting depth exceeded", l, c));
        }
        let res = match k {
            Tok::Let => {
                self.bump();
                let b = self.parse_bindings(true)?;
                let Token(nk, nl, nc) = self.peek();
                if b.is_empty() {
                    Err(err("expected binding after 'let'", l, c))
                } else if nk != Tok::In {
                    Err(err("expected 'in' after let bindings", nl, nc))
                } else {
                    self.bump();
                    self.parse_expr(stop).map(|body| self.wrap(b, body))
                }
            }
            Tok::Lam => self.parse_lam(stop),
            _ => self.parse_app(stop),
        };
        self.depth -= 1;
        res
    }

    fn parse_lam(&mut self, stop: Option<usize>) -> Result<usize, LamError> {
        let mut binders = Vec::new();
        while self.peek().0 == Tok::Lam {
            let Token(_, l, c) = self.bump();
            if self.depth + binders.len() + 1 > MAX_DEPTH {
                return Err(err("maximum nesting depth exceeded", l, c));
            }
            if self.peek().0 == Tok::Dot {
                self.bump();
                binders.push((None, l, c));
            } else if matches!(self.peek().0, Tok::Ident(_)) {
                let mut look = self.pos;
                while matches!(self.toks[look].0, Tok::Ident(_)) {
                    look += 1;
                }
                let n = if self.toks[look].0 == Tok::Dot {
                    look - self.pos
                } else {
                    1
                };
                for _ in 0..n {
                    let Token(Tok::Ident(s), bl, bc) = self.bump() else {
                        unreachable!()
                    };
                    binders.push((Some(s), bl, bc));
                }
                if self.peek().0 == Tok::Dot {
                    self.bump();
                }
            } else {
                binders.push((None, l, c));
            }
        }
        let mut acc = self.parse_expr(stop)?;
        for (name, l, c) in binders.into_iter().rev() {
            acc = self.alloc(ExprKind::Lam(name, acc), l, c);
        }
        Ok(acc)
    }

    fn parse_app(&mut self, stop: Option<usize>) -> Result<usize, LamError> {
        let mut lhs = self.parse_atom()?;
        while !self.at_stop(stop) {
            let Token(k, l, c) = self.peek();
            match k {
                Tok::Lam | Tok::Let => {
                    let rhs = self.parse_expr(stop)?;
                    lhs = self.alloc(ExprKind::App(lhs, rhs), l, c);
                    break;
                }
                Tok::LParen | Tok::Ident(_) | Tok::Num(_) => {
                    let rhs = self.parse_atom()?;
                    lhs = self.alloc(ExprKind::App(lhs, rhs), l, c);
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_atom(&mut self) -> Result<usize, LamError> {
        let Token(k, l, c) = self.peek();
        match k {
            Tok::Ident(n) => {
                self.bump();
                Ok(self.alloc(ExprKind::Var(n), l, c))
            }
            Tok::Num(i) if i > 0 => {
                self.bump();
                Ok(self.alloc(ExprKind::DeBruijn(i), l, c))
            }
            Tok::Num(_) => Err(err("De Bruijn index must be >= 1", l, c)),
            Tok::LParen => {
                self.bump();
                let inner = self.parse_expr(None)?;
                let Token(rk, rl, rc) = self.peek();
                if rk != Tok::RParen {
                    return Err(err("expected ')'", rl, rc));
                }
                self.bump();
                Ok(inner)
            }
            _ => Err(err(format!("expected term, found {k:?}"), l, c)),
        }
    }
}

fn lower(arena: &[Expr<'_>], root: usize) -> Result<Vec<Node>, LamError> {
    enum Task {
        Visit(usize, u64),
        PatchRight(usize),
        PopEnv(usize),
    }
    let (mut out, mut env): (Vec<Node>, Vec<Option<&str>>) = (Vec::new(), Vec::new());
    let mut stack = vec![Task::Visit(root, 0)];
    while let Some(task) = stack.pop() {
        match task {
            Task::PopEnv(n) => env.truncate(env.len() - n),
            Task::PatchRight(i) => out[i].right = out.len(),
            Task::Visit(mut id, depth) => {
                let mut k = 0u64;
                while let ExprKind::Lam(name, body) = arena[id].0 {
                    env.push(name);
                    k += 1;
                    if env.len() > MAX_DEPTH {
                        let Expr(_, el, ec) = arena[id];
                        return Err(err("maximum binder depth exceeded", el, ec));
                    }
                    id = body;
                }
                if k > 0 {
                    stack.push(Task::PopEnv(k as usize));
                }
                let Expr(ref kind, l, c) = arena[id];
                let inner = depth
                    .checked_add(k)
                    .ok_or_else(|| err("binder depth overflow", l, c))?;
                match *kind {
                    ExprKind::Lam(_, _) => unreachable!(),
                    ExprKind::App(f, a) => {
                        let i = out.len();
                        out.push(Node::app(k, 0));
                        stack.extend([
                            Task::Visit(a, inner),
                            Task::PatchRight(i),
                            Task::Visit(f, inner),
                        ]);
                    }
                    ExprKind::Var(name) => match env.iter().rposition(|&b| b == Some(name)) {
                        Some(lvl) => out.push(Node::var(k, lvl as u64)),
                        None if name == "fix" || name == "\0fix" => {
                            let x = inner
                                .checked_add(1)
                                .ok_or_else(|| err("binder depth overflow", l, c))?;
                            let r = out.len();
                            out.push(Node::app(k + 1, 0));
                            for side in 0..2 {
                                let s = out.len();
                                if side == 1 {
                                    out[r].right = s;
                                }
                                let n = [
                                    Node::app(1, s + 2),
                                    Node::var(0, inner),
                                    Node::app(0, s + 4),
                                    Node::var(0, x),
                                    Node::var(0, x),
                                ];
                                out.extend(n);
                            }
                        }
                        None => return Err(err(format!("unbound variable '{name}'"), l, c)),
                    },
                    ExprKind::DeBruijn(idx) if idx > 0 && idx <= inner => {
                        out.push(Node::var(k, inner - idx));
                    }
                    ExprKind::DeBruijn(idx) => {
                        return Err(err(format!("De Bruijn index {idx} out of scope"), l, c));
                    }
                }
            }
        }
    }
    Ok(out)
}

fn push_var(level: u64, out: &mut String) {
    if level < 26 {
        out.push((b'a' + level as u8) as char);
    } else {
        out.push_str(&format!("x{}", level - 26));
    }
}

fn format_tree(tree: &[Node], db: bool) -> Option<String> {
    if tree.is_empty() {
        return None;
    }
    let (mut out, mut stack) = (
        String::new(),
        vec![(Some((0usize, 0u64, false, false)), "")],
    );
    while let Some((node_frame, text)) = stack.pop() {
        let Some((idx, depth, left, right)) = node_frame else {
            out.push_str(text);
            continue;
        };
        let &n = tree.get(idx)?;
        if (n.k > 0 && (left || right)) || (n.k == 0 && n.is_app() && right) {
            out.push('(');
            stack.push((None, ")"));
        }
        if n.k > 0 && db {
            (0..n.k).for_each(|_| out.push_str("\\."));
            out.push(' ');
        } else if n.k > 0 {
            out.push('\\');
            for off in 0..n.k {
                if off > 0 {
                    out.push(' ');
                }
                push_var(depth.saturating_add(off), &mut out);
            }
            out.push_str(". ");
        }
        let inner = depth.saturating_add(n.k);
        if n.is_app() {
            if n.right <= idx || n.right >= tree.len() {
                return None;
            }
            stack.extend([
                (Some((n.right, inner, false, true)), ""),
                (None, " "),
                (Some((idx + 1, inner, true, false)), ""),
            ]);
        } else if db {
            out.push_str(&inner.checked_sub(n.v)?.to_string());
        } else {
            push_var(n.v, &mut out);
        }
    }
    Some(out)
}

/// Format a closed preorder `Node` tape as a readable named λ-term with minimal parentheses.
pub fn format_lam(tree: &[Node]) -> String {
    format_tree(tree, false).unwrap_or_default()
}

/// Format a closed preorder `Node` tape in 1-based Tromp De Bruijn notation (`\. 1`, `\.\. 2`).
pub fn format_db(tree: &[Node]) -> String {
    format_tree(tree, true).unwrap_or_default()
}

/// Exact Binary Lambda Calculus (BLC) bit length of a closed preorder `Node` tape.
pub fn blc_bit_len(tree: &[Node]) -> usize {
    let (mut bits, mut depths) = (0usize, SmallVec::<[u64; 32]>::new());
    depths.push(0);
    for n in tree {
        let Some(d0) = depths.pop() else { return 0 };
        let d = d0.saturating_add(n.k);
        bits = bits.saturating_add((n.k as usize).saturating_mul(2));
        if n.v == APP {
            bits = bits.saturating_add(2);
            depths.extend([d, d]);
        } else {
            bits = bits.saturating_add((d.saturating_sub(n.v) as usize).saturating_add(1));
        }
    }
    bits
}

/// Uncompressed AST node count (each λ, application, and variable counts as 1).
pub fn ast_nodes(tree: &[Node]) -> usize {
    tree.iter().fold(0usize, |acc, n| {
        acc.saturating_add(n.k as usize).saturating_add(1)
    })
}
