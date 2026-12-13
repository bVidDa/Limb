"""Optional SAT-based safe marking table synthesizer for `limb`.

Clean standalone port of the auxiliary-mark SAT synthesizer (`tablas100`).
Synthesizes `Trap.Safe` marking tables certifying non-termination, independently
checkable by `lean/Verify.lean`. Zero hard dependency on `python-sat` at import
time: `pysat.solvers.Solver` is imported lazily inside `discover_table`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import count
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Iterable, Sequence, Union

try:
    from limb.oracle import App, Lam, Term, Var, decode_nat
except ImportError:  # pragma: no cover - direct invocation without PYTHONPATH=python
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
    from limb.oracle import App, Lam, Term, Var, decode_nat

MODES = ("spine", "sparse", "general", "absorb", "absorb1", "free", "free1")
Row = tuple[int, int, int]
UnaryTerm = Union[int, tuple["UnaryTerm"], tuple["UnaryTerm", "UnaryTerm"]]


def to_unary(term: Term | UnaryTerm) -> UnaryTerm:
    """Convert a `limb.oracle.Term` (or unary tuple term) into compact tuple form."""
    if isinstance(term, Var):
        return term.idx
    if isinstance(term, Lam):
        return (to_unary(term.body),)
    if isinstance(term, App):
        return (to_unary(term.fun), to_unary(term.arg))
    if (isinstance(term, int) and not isinstance(term, bool)) or (
        isinstance(term, tuple) and len(term) in (1, 2)
    ):
        return term
    raise TypeError(f"Unsupported term representation: {type(term).__name__}")


def lift(term: UnaryTerm, delta: int, cutoff: int = 0) -> UnaryTerm:
    """Shift free De Bruijn indices `>= cutoff` by `delta`."""
    if not delta:
        return term
    if isinstance(term, int):
        return term + delta if term >= cutoff else term
    if len(term) == 1:
        return (lift(term[0], delta, cutoff + 1),)
    return (lift(term[0], delta, cutoff), lift(term[1], delta, cutoff))


def subst(term: UnaryTerm, arg: UnaryTerm, index: int = 0) -> UnaryTerm:
    """Capture-avoiding De Bruijn substitution of `arg` for `index`."""
    if isinstance(term, int):
        return lift(arg, index) if term == index else term - (term > index)
    if len(term) == 1:
        return (subst(term[0], arg, index + 1),)
    return (subst(term[0], arg, index), subst(term[1], arg, index))


def is_redex(term: UnaryTerm) -> bool:
    """Return True iff `term` is a root beta-redex `(λ M) N`."""
    return isinstance(term, tuple) and len(term) == 2 and isinstance(term[0], tuple) and len(term[0]) == 1


def complete_dev(term: UnaryTerm) -> UnaryTerm:
    """Single complete development contracting only redexes present in `term`."""
    if not isinstance(term, tuple):
        return term
    if is_redex(term):
        return subst(complete_dev(term[0][0]), complete_dev(term[1]))
    if len(term) == 1:
        return (complete_dev(term[0]),)
    return (complete_dev(term[0]), complete_dev(term[1]))


def head_step(term: UnaryTerm) -> tuple[UnaryTerm, str] | None:
    """Contract one head redex under λ or in function position; return `(reduct, path)`."""
    trail: list[tuple[UnaryTerm, ...]] = []
    cur: UnaryTerm = term
    while isinstance(cur, tuple) and not is_redex(cur):
        trail.append(cur[1:])
        cur = cur[0]
    if not is_redex(cur):
        return None
    assert isinstance(cur, tuple) and len(cur) == 2 and isinstance(cur[0], tuple)
    reduct: UnaryTerm = subst(cur[0][0], cur[1])
    for tail in reversed(trail):
        reduct = (reduct, *tail)  # type: ignore[assignment]
    return reduct, "r" + "0" * len(trail)


def is_safe_table(rows: Sequence[Sequence[int]]) -> bool:
    """Validate `Trap.Safe`: `(1, 0, 1)` present, and every `f == 0` row has `b == 0 or a == 1`."""
    normalized: list[Row] = []
    for row in rows:
        if len(row) != 3:
            return False
        f, a, b = row
        if any(type(x) is not int for x in (f, a, b)) or f < 0 or a < -1 or b < 0:
            return False
        normalized.append((f, a, b))
    return (1, 0, 1) in normalized and all(f != 0 or b == 0 or a == 1 for f, a, b in normalized)


def expand_rules(extra: Iterable[Sequence[int]]) -> list[Row]:
    """Expand extra `(f, a, b)` rows (`f >= 1`, `a >= -1`, `b >= 0`) into a full safe table."""
    parsed: list[Row] = []
    for row in extra:
        if len(row) != 3:
            raise ValueError(f"Invalid table row length: {row!r}")
        f, a, b = row
        if any(type(x) is not int for x in (f, a, b)) or f < 1 or a < -1 or b < 0:
            raise ValueError(f"Invalid extra table row: {row!r}")
        parsed.append((f, a, b))
    max_mark = max([1, *(x for row in parsed for x in row)])
    return [(1, 0, 1), (0, -1, 0), *((0, 1, b) for b in range(1, max_mark + 1)), *parsed]


def format_lean_table(rows: Sequence[Sequence[int]]) -> str:
    """Emit the exact `T <f> <a> <b> ...` line accepted by `lean/Verify.lean`."""
    if not is_safe_table(rows):
        raise ValueError("Refusing to format unsafe marking table")
    return "T " + " ".join(f"{f} {a} {b}" for f, a, b in rows)


def verify_table(rows: Sequence[Row], term: Term | UnaryTerm) -> bool:
    """Verify `Trap.Safe` and check whether `term` derives mark 1 under `rows`."""
    if not is_safe_table(rows):
        raise ValueError("Unsafe marking table")
    u = to_unary(term)
    by_res: dict[int, list[tuple[int, int]]] = {}
    by_fun: dict[int, list[tuple[int, int]]] = {}
    for f, a, b in rows:
        by_res.setdefault(b, []).append((f, a))
        by_fun.setdefault(f, []).append((a, b))

    @lru_cache(1024)
    def has_mark(t: UnaryTerm, env: tuple[int, ...], m: int) -> bool:
        if isinstance(t, int):
            return (env[t] if t < len(env) else 0) == m
        if len(t) == 1:
            return m != 0 and all(has_mark(t[0], (a,) + env, b) for a, b in by_fun.get(m, ()))
        return any(
            has_mark(t[0], env, f) and (a == -1 or has_mark(t[1], env, a))
            for f, a in by_res.get(m, ())
        )

    return has_mark(u, (), 1)


def build_cnf(
    term: Term | UnaryTerm,
    marks: int,
    mode: str = "spine",
    max_clauses: int = 90_000,
) -> tuple[list[tuple[int, ...]], dict[Row, int]] | None:
    """Build goal-directed CNF clauses encoding mark-1 derivability for `term`.

    Literal `1` represents truth; `0` represents falsity (never emitted as a literal).
    Returns `(clauses, row_vars)` or `None` if trivially UNSAT or `max_clauses` exceeded.
    """
    if mode not in MODES or marks < 3 or max_clauses < 1:
        raise ValueError(f"Invalid SAT config: mode={mode!r}, marks={marks}, max_clauses={max_clauses}")
    u = to_unary(term)
    free_mode = mode in ("free", "free1")
    aux_marks = range(1 if free_mode else 2, marks)
    absorb = mode in ("absorb", "absorb1")
    inputs: Sequence[int] = (
        (-1, *aux_marks) if mode == "sparse"
        else (-1, *range(1, marks)) if absorb or free_mode
        else tuple(range(-1, marks))
    )
    outputs = range(int(mode == "sparse" or absorb or free_mode), marks)
    fresh = count(2).__next__
    row_vars: dict[Row, int] = {(f, a, b): fresh() for f in aux_marks for a in inputs for b in outputs}
    clauses: list[tuple[int, ...]] = [(1,)]
    var_marks = {a: tuple(int(a == b) for b in range(marks)) for a in range(-1, marks)}

    @lru_cache(None)
    def free_mask(node: UnaryTerm) -> int:
        if isinstance(node, int):
            return 1 << node
        return free_mask(node[0]) >> 1 if len(node) == 1 else free_mask(node[0]) | free_mask(node[1])

    @lru_cache(None)
    def conj(x: int, y: int) -> int:
        if not x or not y:
            return 0
        if x == 1:
            return y
        if y == 1 or x == y:
            return x
        z = fresh()
        clauses.extend(((-z, x), (-z, y)))
        return z

    def disj(xs: list[int]) -> int:
        if not xs:
            return 0
        if len(xs) == 1:
            return xs[0]
        if 1 in xs:
            return 1
        z = fresh()
        clauses.append((-z, *xs))
        return z

    def query(node: UnaryTerm, env: tuple[int, ...]) -> tuple[int, ...]:
        if isinstance(node, int):
            return var_marks[env[node] if node < len(env) else 0]
        mask = free_mask(node)
        short = tuple(
            (env[i] if i < len(env) else 0) if (mask >> i) & 1 else -1
            for i in range(mask.bit_length())
        )
        return derive(node, short)

    @lru_cache(None)
    def derive(node: UnaryTerm, env: tuple[int, ...]) -> tuple[int, ...]:
        if len(clauses) > max_clauses:
            raise OverflowError("CNF clause limit exceeded")
        assert isinstance(node, tuple)
        if len(node) == 1:
            body = node[0]
            m1 = query(body, (-1 if absorb else 0,) + env)[1]
            if free_mode:
                zs = (0, *(fresh() for _ in aux_marks))
                clauses.append((-zs[1], m1) if m1 else (-zs[1],))
            else:
                zs = (0, m1, *(fresh() for _ in aux_marks))
            for a in inputs:
                args = query(body, (a,) + env)
                for b in outputs:
                    y = args[b]
                    if y != 1:
                        for f in aux_marks:
                            x = row_vars[f, a, b]
                            clauses.append((-zs[f], -x, y) if y else (-zs[f], -x))
            return zs
        left, right = query(node[0], env), query(node[1], env)
        options: list[list[int]] = [[] for _ in range(marks)]
        if left[0]:
            options[0].append(left[0])
            if right[1]:
                z = conj(left[0], right[1])
                for b in range(1, marks):
                    options[b].append(z)
        if left[1] and absorb:
            options[1].append(left[1])
        elif left[1] and right[0]:
            options[1].append(conj(left[1], right[0]))
        for f in aux_marks:
            if not left[f]:
                continue
            for a in inputs:
                y = 1 if a == -1 else right[a]
                if not y:
                    continue
                x = conj(left[f], y)
                for b in outputs:
                    options[b].append(conj(x, row_vars[f, a, b]))
        return tuple(map(disj, options))

    def goals() -> tuple[int, ...]:
        if mode in ("general", "absorb1", "free1"):
            return (query(u, ())[1],)
        cur: UnaryTerm = u
        env: tuple[int, ...] = ()
        while isinstance(cur, tuple) and len(cur) == 1:
            cur, env = cur[0], env + (0,)
        stack: list[UnaryTerm] = []
        while isinstance(cur, tuple) and len(cur) == 2:
            stack.append(cur[1])
            cur = cur[0]
        if isinstance(cur, int) or not stack:
            return (0,)
        arg, body = stack.pop(), cur[0]
        for x in reversed(stack):
            body = (body, lift(x, 1))
        return query(arg, env)[2], query(body, (2,) + env)[1]

    try:
        for goal in goals():
            if not goal:
                return None
            clauses.append((goal,))
    except OverflowError:
        return None
    finally:
        derive.cache_clear()
        free_mask.cache_clear()
        conj.cache_clear()
    return clauses, row_vars


def discover_table(
    term: Term | UnaryTerm,
    marks: int,
    mode: str = "spine",
    conflicts: int = 500,
    solver: str = "cadical195",
    max_clauses: int = 90_000,
) -> list[Row] | None:
    """Synthesize a minimal verified `Trap.Safe` marking table via CaDiCaL (`python-sat`)."""
    if mode not in MODES or marks < 3 or conflicts < 1 or max_clauses < 1:
        raise ValueError("Invalid synthesis parameters")
    try:
        from pysat.solvers import Solver
    except ImportError as exc:
        raise RuntimeError("python-sat is required for SAT synthesis: pip install python-sat") from exc

    u = to_unary(term)
    built = build_cnf(u, marks, mode=mode, max_clauses=max_clauses)
    if built is None:
        return None
    clauses, row_vars = built
    with Solver(name=solver, bootstrap_with=clauses) as sat:
        sat.conf_budget(conflicts)
        if not sat.solve_limited():
            return None
        active = set(sat.get_model() or ())
    extra = [row for row, var in row_vars.items() if var in active]

    def check_extra(candidate: list[Row]) -> bool:
        return verify_table(expand_rules(candidate), u)

    if mode in ("absorb", "absorb1"):
        extra.append((1, -1, 1))
    if mode not in ("general", "absorb1", "free1"):
        for b in range(marks):
            candidate = [*extra, (marks, 2, b)]
            if check_extra(candidate):
                extra = candidate
                break
    if not check_extra(extra):
        if mode in ("free", "absorb"):
            return None
        raise AssertionError((u, extra))
    for row in extra[::-1]:
        shorter = [r for r in extra if r != row]
        if check_extra(shorter):
            extra = shorter
    full_rows = expand_rules(extra)
    if not is_safe_table(full_rows):
        raise AssertionError("Synthesized table failed Trap.Safe check")
    return full_rows


def verify_with_lean(
    verify_bin: Path, lid: int, rounds: int, rows: Sequence[Row], paths: Sequence[str]
) -> None:
    """Kernel-check a single `(lid, rounds, rows, paths)` witness with `limb_verify`."""
    payload = f"{format_lean_table(rows)}\n" + " ".join(["C", str(lid), str(rounds), "0", *paths]) + "\n"
    proc = subprocess.run(
        [str(verify_bin), "-", str(lid + 1), "1"], input=payload, text=True, capture_output=True, check=False
    )
    if proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip() or f"exit {proc.returncode}"
        raise RuntimeError(f"Lean verification failed for LID {lid}: {detail}")


def _worker(args: tuple[int, int, int, str, int, str, int, int]) -> tuple[int, list[Row] | None, list[str]]:
    lid, rounds, marks, mode, conflicts, solver, max_clauses, head_steps = args
    u = to_unary(decode_nat(lid))
    for _ in range(rounds):
        u = complete_dev(u)
    route: list[str] = []
    for _ in range(head_steps):
        stepped = head_step(u)
        if stepped is None:
            return lid, None, []
        u, path = stepped
        route.append(path)
        if len(repr(u)) > 400:
            return lid, None, []
    return lid, discover_table(u, marks, mode, conflicts, solver, max_clauses), route


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="Candidate file (one LID per line)")
    parser.add_argument("output", type=Path, help="Output JSONL or Lean certificate path")
    parser.add_argument("--format", choices=("jsonl", "lean"), default="jsonl")
    parser.add_argument("--marks", type=int, default=5)
    parser.add_argument("--mode", choices=MODES, default="spine")
    parser.add_argument("--rounds", type=int, default=0, choices=range(3))
    parser.add_argument("--head-steps", type=int, default=0, choices=range(25))
    parser.add_argument("--conflicts", type=int, default=500)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--max-clauses", type=int, default=90_000)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--verify", type=Path, default=None, help="Path to `limb_verify` for live checks")
    args = parser.parse_args(argv)
    start = time.monotonic()
    lids = [
        int(line.split()[0])
        for line in args.input.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]
    if args.format == "lean":
        lids = sorted(set(lids))
    jobs = [
        (n, args.rounds, args.marks, args.mode, args.conflicts, args.solver, args.max_clauses, args.head_steps)
        for n in lids
    ]
    found, table_ids = 0, {}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool, args.output.open("w", encoding="ascii", newline="\n") as out:
        for i, (lid, rows, route) in enumerate(pool.map(_worker, jobs, chunksize=4), 1):
            if rows:
                if args.verify is not None:
                    verify_with_lean(args.verify, lid, args.rounds, rows, route)
                found += 1
                if args.format == "jsonl":
                    print(json.dumps([lid, args.rounds, rows, *route], separators=(",", ":")), file=out, flush=True)
                else:
                    key = tuple(rows)
                    if key not in table_ids:
                        table_ids[key] = len(table_ids)
                        print(format_lean_table(rows), file=out, flush=True)
                    print(" ".join(["C", str(lid), str(args.rounds), str(table_ids[key]), *route]), file=out, flush=True)
            if i % 500 == 0 or i == len(lids):
                print(i, found, round(time.monotonic() - start, 2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
