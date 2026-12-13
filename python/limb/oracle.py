"""Independent literal reference oracle for the `nuevo-lambda` format and normal-order beta.

Keep this module minimal (< 250 LOC), dependency-free, and strictly literal to
docs/FORMAT.md and docs/SEMANTICS.md so Rust engines can be differentially tested against it.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Union

FORMAT_ID = "nuevo-lambda"
GAMMA = 8


@dataclass(frozen=True, slots=True)
class Var:
    """0-based De Bruijn index."""

    idx: int


@dataclass(frozen=True, slots=True)
class Lam:
    body: Term


@dataclass(frozen=True, slots=True)
class App:
    fun: Term
    arg: Term


Term = Union[Var, Lam, App]


def zigzag_encode(z: int) -> int:
    return 2 * z if z >= 0 else -2 * z - 1


def zigzag_decode(n: int) -> int:
    if n < 0:
        raise ValueError("natural rank must be non-negative")
    return n // 2 if (n & 1) == 0 else -(n + 1) // 2


def _wrap_lams(k: int, term: Term) -> Term:
    for _ in range(k):
        term = Lam(term)
    return term


def decode_nat(n: int, depth: int = 0) -> Term:
    if n < 0 or depth < 0:
        raise ValueError("rank and depth must be non-negative")
    # Build via explicit continuation stack of (depth, pending_nodes)
    holes: list[int] = [depth]
    events: list[tuple[int, int | None]] = []  # (k, var_idx_or_None_for_App)
    while holes:
        d = holes.pop()
        more = bool(holes)
        k = 0
        emitted = False
        while k < GAMMA:
            if more:
                q, r = divmod(n, d + 2)
                n = q
                if r < d:
                    events.append((k, d - 1 - r))
                    emitted = True
                    break
                if r == d:
                    d += 1
                    k += 1
                else:
                    events.append((k, None))
                    holes.append(d)
                    holes.append(d)
                    emitted = True
                    break
            else:
                if n < d:
                    events.append((k, d - 1 - n))
                    n = 0
                    emitted = True
                    break
                q, r = divmod(n - d, 2)
                n = q
                if r == 0:
                    d += 1
                    k += 1
                else:
                    events.append((k, None))
                    holes.append(d)
                    holes.append(d)
                    emitted = True
                    break
        if not emitted:
            p = n + 1
            z = (p & -p).bit_length() - 1
            t = (p >> (z + 1)) & ((1 << z) - 1)
            s = ((1 << z) - 1) + t
            h = p >> (2 * z + 1)
            k += s
            d += s
            if more:
                q, r = divmod(h, d + 1)
                n = q
                if r < d:
                    events.append((k, d - 1 - r))
                else:
                    events.append((k, None))
                    holes.append(d)
                    holes.append(d)
            else:
                if h < d:
                    events.append((k, d - 1 - h))
                    n = 0
                else:
                    events.append((k, None))
                    holes.append(d)
                    holes.append(d)
                    n = h - d
    if n != 0:
        raise AssertionError(f"non-zero trailing state: {n}")

    # Reconstruct Term from preorder events
    pos = 0

    def build() -> Term:
        nonlocal pos
        k, var_idx = events[pos]
        pos += 1
        if var_idx is None:
            left = build()
            right = build()
            return _wrap_lams(k, App(left, right))
        return _wrap_lams(k, Var(var_idx))

    term = build()
    assert pos == len(events)
    return term


def encode_nat(term: Term, depth: int = 0) -> int:
    # Preorder collect (k, var_level_or_None, d0, more)
    steps: list[tuple[int, int | None, int, bool]] = []
    stack: list[tuple[Term, int]] = [(term, depth)]
    while stack:
        cur, d0 = stack.pop()
        more = bool(stack)
        k = 0
        while isinstance(cur, Lam):
            cur = cur.body
            k += 1
        d = d0 + k
        if isinstance(cur, Var):
            if not (0 <= cur.idx < d):
                raise ValueError(f"free variable idx={cur.idx} at depth={d}")
            level = d - 1 - cur.idx
            steps.append((k, level, d0, more))
        elif isinstance(cur, App):
            steps.append((k, None, d0, more))
            stack.append((cur.arg, d))
            stack.append((cur.fun, d))
        else:
            raise TypeError(f"unexpected term: {cur!r}")

    acc = 0
    for k, level, d0, more in reversed(steps):
        d_final = d0 + k
        if k >= GAMMA:
            s = k - GAMMA
            if more:
                h = acc * (d_final + 1) + (d_final if level is None else level)
            else:
                h = (d_final + acc) if level is None else level
            z = (s + 1).bit_length() - 1
            t = s - ((1 << z) - 1)
            p = (h << (2 * z + 1)) | (t << (z + 1)) | (1 << z)
            acc = p - 1
            lam_steps = GAMMA
        else:
            if more:
                acc = acc * (d_final + 2) + (d_final + 1 if level is None else level)
            else:
                acc = (d_final + 2 * acc + 1) if level is None else level
            lam_steps = k
        for d in range(d0 + lam_steps - 1, d0 - 1, -1):
            acc = acc * (d + 2) + d if more else acc * 2 + d
    return acc


def decode(z: int, depth: int = 0) -> Term:
    return decode_nat(zigzag_encode(z), depth)


def encode(term: Term, depth: int = 0) -> int:
    return zigzag_decode(encode_nat(term, depth))


def parse_blc(bits: str) -> Term:
    pos = 0
    n = len(bits)

    def go(depth: int) -> Term:
        nonlocal pos
        if pos >= n:
            raise ValueError("unexpected end of BLC input")
        if bits[pos] == "0":
            if pos + 1 >= n:
                raise ValueError("truncated BLC tag")
            nxt = bits[pos + 1]
            pos += 2
            if nxt == "0":
                return Lam(go(depth + 1))
            if nxt == "1":
                return App(go(depth), go(depth))
            raise ValueError(f"invalid BLC char: {nxt!r}")
        if bits[pos] == "1":
            ones = 0
            while pos < n and bits[pos] == "1":
                ones += 1
                pos += 1
            if pos >= n or bits[pos] != "0":
                raise ValueError("unterminated BLC variable")
            pos += 1
            if ones > depth:
                raise ValueError(f"free BLC variable {ones} at depth {depth}")
            return Var(ones - 1)
        raise ValueError(f"invalid BLC char: {bits[pos]!r}")

    term = go(0)
    if pos != n:
        raise ValueError(f"trailing BLC bits at {pos}")
    return term


def format_blc(term: Term) -> str:
    out: list[str] = []
    stack: list[Term] = [term]
    while stack:
        cur = stack.pop()
        if isinstance(cur, Lam):
            out.append("00")
            stack.append(cur.body)
        elif isinstance(cur, App):
            out.append("01")
            stack.append(cur.arg)
            stack.append(cur.fun)
        else:
            out.append("1" * (cur.idx + 1) + "0")
    return "".join(out)


def _shift(term: Term, delta: int, cutoff: int = 0) -> Term:
    if isinstance(term, Var):
        return Var(term.idx + delta) if term.idx >= cutoff else term
    if isinstance(term, Lam):
        return Lam(_shift(term.body, delta, cutoff + 1))
    return App(_shift(term.fun, delta, cutoff), _shift(term.arg, delta, cutoff))


def _subst(term: Term, target: int, value: Term) -> Term:
    if isinstance(term, Var):
        if term.idx == target:
            return value
        return Var(term.idx - 1) if term.idx > target else term
    if isinstance(term, Lam):
        return Lam(_subst(term.body, target + 1, _shift(value, 1)))
    return App(_subst(term.fun, target, value), _subst(term.arg, target, value))


def step(term: Term) -> Term | None:
    """Single leftmost-outermost (normal-order) beta step, or None if normal."""
    if isinstance(term, Var):
        return None
    if isinstance(term, Lam):
        nxt = step(term.body)
        return None if nxt is None else Lam(nxt)
    if isinstance(term.fun, Lam):
        return _subst(term.fun.body, 0, term.arg)
    nxt = step(term.fun)
    if nxt is not None:
        return App(nxt, term.arg)
    nxt = step(term.arg)
    return None if nxt is None else App(term.fun, nxt)


def normalize(term: Term, max_steps: int = 1024) -> tuple[Term, int, bool]:
    """Return (term, steps, is_normal)."""
    cur = term
    for s in range(max_steps):
        nxt = step(cur)
        if nxt is None:
            return cur, s, True
        cur = nxt
    return cur, max_steps, step(cur) is None


def successors(term: Term) -> list[Term]:
    """All 1-step beta contracta in preorder."""
    if isinstance(term, Var):
        return []
    if isinstance(term, Lam):
        return [Lam(b) for b in successors(term.body)]
    out: list[Term] = []
    if isinstance(term.fun, Lam):
        out.append(_subst(term.fun.body, 0, term.arg))
    out.extend(App(f, term.arg) for f in successors(term.fun))
    out.extend(App(term.fun, a) for a in successors(term.arg))
    return out


def _self_test() -> None:
    # Golden vectors from docs/FORMAT.md
    i_term = Lam(Var(0))
    assert decode_nat(0) == i_term
    assert encode_nat(i_term) == 0
    assert decode(-1) == App(i_term, i_term)
    assert decode_nat(1794) == _wrap_lams(9, Var(8))
    assert encode_nat(decode_nat(1794)) == 1794
    # Omega = 441: 1-step self-loop
    omega = decode_nat(441)
    assert step(omega) == omega
    # K_I Omega = 21185 -> normalizes to 0 (I) in 1 step
    norm, steps, ok = normalize(decode_nat(21185), 16)
    assert ok and steps == 1 and encode_nat(norm) == 0
    # Exhaustive roundtrip for 0..2048 + BLC roundtrip
    for n in range(2048):
        t = decode_nat(n)
        assert encode_nat(t) == n, f"LID roundtrip failed at {n}"
        assert parse_blc(format_blc(t)) == t, f"BLC roundtrip failed at {n}"
    print("oracle self-test passed (golden vectors + 2048 LID/BLC roundtrips)")


if __name__ == "__main__":
    _self_test()
