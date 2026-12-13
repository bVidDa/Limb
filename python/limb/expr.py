"""Pure-Python algebraic DSL for composing closed lambda LIDs without beta reduction.

Syntax:
    [name[(p1, p2, ...)] = expr;]* expr [;]

All definitions bind closed terms; parameters are lexically scoped without capture.
Runs completely in pure Python (handles arbitrarily large binder counts such as
`k = 10**40` and works even when the native extension `limb._native` is unavailable).
"""

from __future__ import annotations

from collections.abc import Mapping
from functools import lru_cache
import re
from typing import NamedTuple

from . import oracle

__all__ = ["ExpressionError", "Result", "compile_expr", "evaluate_expr"]

_THRESHOLD = 8
_MAX_BITS = 65_536
_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
_TOKEN = re.compile(r"#[^\n]*|0[xX][0-9a-fA-F]+|[0-9]+|[A-Za-z_][A-Za-z_0-9]*|\S")


class ExpressionError(ValueError):
    """Syntax or name-resolution error carrying 1-based line and column positions."""

    def __init__(self, token: re.Match[str], message: str) -> None:
        source, pos = token.string, token.start()
        self.line = source.count("\n", 0, pos) + 1
        self.column = pos - source.rfind("\n", 0, pos)
        super().__init__(f"{self.line}:{self.column} {message}")


class Result(NamedTuple):
    """Bounded normal-order evaluation result."""

    status: str
    rank: int | None
    steps: int


def _require_nat(value: object, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an int, not {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name} must be non-negative")
    return value


def _check_bits(n: int, bits: int) -> int:
    if n.bit_length() > bits:
        raise OverflowError(f"LID exceeds max_bits limit of {bits} bits")
    return n


def _trailing_zeros(positive: int) -> int:
    return (positive & -positive).bit_length() - 1


def _gamma_prefix(positive: int) -> tuple[int, int]:
    zeros = _trailing_zeros(positive)
    flag = 1 << zeros
    suffix = (positive >> (zeros + 1)) & (flag - 1)
    return flag + suffix - 1, 2 * zeros + 1


def _gamma_encoding(block: int) -> tuple[int, int]:
    zeros = block.bit_length() - 1
    flag = 1 << zeros
    return flag - 1 + ((block - flag) << (zeros + 1)), 2 * zeros + 1


def _binder_prefix(depth: int, count: int) -> tuple[int, int]:
    offset, scale = 0, 1
    for current in range(depth, depth + count):
        offset += scale * current
        scale *= current + 2
    return offset, scale


_GAMMA_PREFIXES = tuple(
    _gamma_prefix(low) if low & 15 else None for low in range(128)
)
_GAMMA_ENCODINGS = ((0, 0),) + tuple(_gamma_encoding(b) for b in range(1, 17))
_BINDER_PREFIXES = tuple(
    tuple(_binder_prefix(d, c) for c in range(_THRESHOLD + 1)) for d in range(16)
)


def _read_node(cursor: int, depth: int, more: bool) -> tuple[int, int, int | None]:
    """Decode one compressed preorder node; `None` level denotes an application."""
    binders = 0
    if more:
        while binders < _THRESHOLD:
            cursor, choice = divmod(cursor, depth + 2)
            if choice != depth:
                return cursor, binders, None if choice > depth else choice
            binders += 1
            depth += 1
    else:
        while binders < _THRESHOLD:
            if cursor < depth:
                return 0, binders, cursor
            remainder = cursor - depth
            cursor = remainder >> 1
            if remainder & 1:
                return cursor, binders, None
            binders += 1
            depth += 1

    positive = cursor + 1
    prefix = _GAMMA_PREFIXES[positive & 127]
    extra, width = prefix if prefix is not None else _gamma_prefix(positive)
    binders += extra
    depth += extra
    head = positive >> width
    if more:
        tail, choice = divmod(head, depth + 1)
        return tail, binders, None if choice == depth else choice
    if head < depth:
        return 0, binders, head
    return head - depth, binders, None


def _node_affine(
    depth: int, binders: int, level: int | None, last: bool
) -> tuple[int, int]:
    """Invert one compressed node into `(digit, radix)` for `digit + radix * tail`."""
    inner = depth + binders
    packed = binders >= _THRESHOLD
    radix = inner + 2
    if level is None:
        digit = inner + 1
        if last:
            radix = 2
    else:
        if not 0 <= level < inner:
            raise ValueError("variable level out of lexical scope")
        digit = level
        if last:
            radix = 0

    if packed:
        if level is None:
            digit -= 1
        if radix:
            radix -= 1
        block = binders - _THRESHOLD + 1
        prefix, width = (
            _GAMMA_ENCODINGS[block] if block < 17 else _gamma_encoding(block)
        )
        digit = prefix + (digit << width)
        radix <<= width
        binders = _THRESHOLD

    if binders:
        if last:
            digit = ((digit + depth + binders - 2) << binders) - depth + 2
            radix <<= binders
        else:
            prefix, scale = (
                _BINDER_PREFIXES[depth][binders]
                if depth < 16
                else _binder_prefix(depth, binders)
            )
            digit = prefix + scale * digit
            radix *= scale
    return digit, radix


def _copy_closed(rank: int, depth: int, merge: int, last: bool) -> tuple[int, int]:
    """Return the affine signature `(offset, scale)` of a closed term inserted at `depth`."""
    offset, scale = 0, 1
    d = 0
    stack: list[int] = []
    cursor = rank
    while True:
        cursor, k, level = _read_node(cursor, d, bool(stack))
        at_end = not stack
        shifted = None if level is None else level + depth
        digit, radix = _node_affine(
            d + depth - merge, k + merge, shifted, last and at_end
        )
        offset += scale * digit
        scale *= radix
        merge = 0
        if level is None:
            d += k
            stack.append(d)
        elif stack:
            d = stack.pop()
        else:
            return offset, scale


def _literal(text: str, bits: int) -> int:
    if text.startswith(("0x", "0X")):
        return _check_bits(int(text, 16), bits)
    # Chunked 18-digit parsing avoids CPython's 4300-digit int conversion limit.
    n = 0
    for i in range(0, len(text), 18):
        block = text[i : i + 18]
        n = _check_bits(n * (10 ** len(block)) + int(block), bits)
    return n


def _header(
    tokens: list[re.Match[str]], names: dict[str, int]
) -> tuple[str, dict[str, int]]:
    name = tokens[0]
    if not _NAME.fullmatch(name[0]) or name[0] in names:
        raise ExpressionError(name, "invalid or duplicate definition name")
    params: dict[str, int] = {}
    if len(tokens) != 1:
        if len(tokens) < 4 or tokens[1][0] != "(" or tokens[-1][0] != ")":
            raise ExpressionError(name, "expected name or name(p1, ...)")
        for i, tok in enumerate(tokens[2:-1]):
            if i % 2:
                if tok[0] != ",":
                    raise ExpressionError(tok, "expected ',' between parameters")
            elif not _NAME.fullmatch(tok[0]) or tok[0] in params:
                raise ExpressionError(tok, "invalid or duplicate parameter name")
            else:
                params[tok[0]] = len(params)
        if tokens[-2][0] == ",":
            raise ExpressionError(tokens[-2], "trailing comma in parameter list")
    return name[0], params


def _parse(
    tokens: list[re.Match[str]],
    names: dict[str, int],
    params: dict[str, int],
    bits: int,
) -> object:
    stack: list[tuple[object, re.Match[str]]] = []
    value: object = None
    for tok in tokens:
        s = tok[0]
        if s == "(":
            stack.append((value, tok))
            value = None
        elif s in (",", ")"):
            if value is None or not stack:
                raise ExpressionError(tok, "empty argument or unmatched delimiter")
            fn, opening = stack.pop()
            if fn is not None:
                value = (fn, value)
            if s == ",":
                if fn is None:
                    raise ExpressionError(tok, "comma outside function call")
                stack.append((value, opening))
                value = None
        elif value is not None:
            raise ExpressionError(tok, "expected '(', ',', ')', or end of expression")
        elif s[0].isdigit() and s.isascii():
            value = _literal(s, bits)
        elif s in params:
            value = s
        elif s in names:
            value = names[s]
        elif _NAME.fullmatch(s):
            raise ExpressionError(tok, f"undefined identifier: {s}")
        else:
            raise ExpressionError(tok, f"unexpected token: {s}")
    if stack:
        raise ExpressionError(stack[-1][1], "unclosed '('")
    return value


def _encode(body: object, params: dict[str, int], bits: int, copy) -> int:
    depth = len(params)
    pending: list[object] = [body]
    value, weight = 0, 1
    root = True
    while pending:
        node = pending.pop()
        last = not pending
        d, k = (0, depth) if root else (depth, 0)
        root = False
        if type(node) is tuple:
            digit, radix = _node_affine(d, k, None, last)
            pending.extend((node[1], node[0]))
        elif type(node) is str:
            digit, radix = _node_affine(d, k, params[node], last)
        elif last and depth == 0:
            digit, radix = node, 0
        else:
            digit, radix = copy(node, depth, k, last)
        if digit:
            value = _check_bits(value + weight * digit, bits)
        if weight.bit_length() <= bits:
            weight *= radix
    return value


def compile_expr(
    source: str,
    bindings: Mapping[str, int] | None = None,
    *,
    max_bits: int = _MAX_BITS,
) -> int:
    """Compile optional definitions and a final expression into a closed natural LID."""
    if not isinstance(source, str):
        raise TypeError("source must be a str")
    _require_nat(max_bits, "max_bits")
    names: dict[str, int] = {}
    if bindings is not None:
        if not isinstance(bindings, Mapping):
            raise TypeError("bindings must be a mapping of identifier names to LIDs")
        for name, rank in bindings.items():
            if type(name) is not str or not _NAME.fullmatch(name):
                raise ValueError(f"invalid binding name: {name!r}")
            names[name] = _check_bits(_require_nat(rank, name), max_bits)

    @lru_cache(maxsize=128)
    def copy(rank: int, depth: int, merge: int, last: bool) -> tuple[int, int]:
        return _copy_closed(rank, depth, merge, last)

    tokens: list[re.Match[str]] = []
    result: int | None = None
    for tok in _TOKEN.finditer(source):
        if tok[0].startswith("#"):
            continue
        if result is not None:
            raise ExpressionError(tok, "only one final expression is allowed")
        if tok[0] != ";":
            tokens.append(tok)
            continue
        if not tokens:
            raise ExpressionError(tok, "empty statement")
        eq = next((i for i, t in enumerate(tokens) if t[0] == "="), None)
        if eq is None:
            result = _encode(_parse(tokens, names, {}, max_bits), {}, max_bits, copy)
        else:
            if eq == 0 or eq == len(tokens) - 1:
                raise ExpressionError(tokens[eq], "incomplete definition")
            name, params = _header(tokens[:eq], names)
            term = _parse(tokens[eq + 1 :], names, params, max_bits)
            names[name] = _encode(term, params, max_bits, copy)
        tokens.clear()

    if tokens:
        if any(t[0] == "=" for t in tokens):
            raise ExpressionError(tokens[0], "missing ';' and final expression")
        return _encode(_parse(tokens, names, {}, max_bits), {}, max_bits, copy)
    if result is None:
        end_match = re.compile(r"\Z").search(source)
        assert end_match is not None
        raise ExpressionError(end_match, "missing final expression")
    return result


def _compressed_nodes(term: oracle.Term) -> int:
    count = 0
    stack: list[oracle.Term] = [term]
    while stack:
        cur = stack.pop()
        if isinstance(cur, oracle.Lam):
            stack.append(cur.body)
        elif isinstance(cur, oracle.App):
            count += 1
            stack.append(cur.arg)
            stack.append(cur.fun)
        else:
            count += 1
    return count


def _normalize_python(lid: int, max_steps: int, max_nodes: int) -> Result:
    cur = oracle.decode_nat(lid)
    if _compressed_nodes(cur) > max_nodes:
        return Result("nodes", None, 0)
    seen: set[oracle.Term] = {cur}
    for steps in range(max_steps):
        nxt = oracle.step(cur)
        if nxt is None:
            return Result("normal", oracle.encode_nat(cur), steps)
        if nxt in seen:
            return Result("cycle", None, steps + 1)
        if _compressed_nodes(nxt) > max_nodes:
            return Result("nodes", None, steps + 1)
        seen.add(nxt)
        cur = nxt
    if oracle.step(cur) is None:
        return Result("normal", oracle.encode_nat(cur), max_steps)
    return Result("steps", None, max_steps)


def evaluate_expr(
    source: str,
    bindings: Mapping[str, int] | None = None,
    *,
    max_bits: int = _MAX_BITS,
    max_steps: int = 10_000,
    max_nodes: int = 100_000,
) -> Result:
    """Compile and evaluate an expression in normal order within the given budgets."""
    _require_nat(max_steps, "max_steps")
    _require_nat(max_nodes, "max_nodes")
    lid = compile_expr(source, bindings, max_bits=max_bits)
    import limb

    native = limb.native
    if native is not None:
        try:
            status, rank, steps = native.normalize(lid, 0, max_steps, max_nodes)
            return Result(status, rank, steps)
        except OverflowError:
            pass
    return _normalize_python(lid, max_steps, max_nodes)
