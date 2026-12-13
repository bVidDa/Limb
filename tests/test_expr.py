"""Unit and differential tests for the pure-Python `limb.expr` algebraic DSL."""

from __future__ import annotations

import random
import unittest
from unittest import mock

import limb
from limb import ExpressionError, Result, compile_expr, evaluate_expr, oracle
from limb.expr import _node_affine, _read_node


def _wrap_lams(k: int, term: oracle.Term) -> oracle.Term:
    for _ in range(k):
        term = oracle.Lam(term)
    return term


def _insert_closed(term: oracle.Term, depth: int, extra: int = 0) -> oracle.Term:
    """Insert a closed unary De Bruijn term under `depth` outer binders (+ `extra` root λs).

    Because the inserted term is closed, its internal De Bruijn indices stay unchanged!
    """
    return _wrap_lams(extra, term)


def _decode_giant_var(rank: int) -> tuple[int, int]:
    """Decode a single compressed Var node `(level, binders)` directly without unary Lam expansion."""
    cursor, binders, level = _read_node(rank, 0, False)
    assert cursor == 0 and level is not None
    return level, binders


def _encode_giant_var(level: int, binders: int) -> int:
    digit, radix = _node_affine(0, binders, level, True)
    assert radix == 0
    return digit


class ExpressionDslTests(unittest.TestCase):
    def test_examples(self) -> None:
        self.assertEqual(compile_expr("I(x) = x; I"), 0)
        self.assertEqual(compile_expr("D(x) = x(x); D(D)"), 441)
        self.assertEqual(compile_expr("drop(x,y) = y; drop(0x1B9)"), 21185)
        res = evaluate_expr("drop(x,y)=y; drop(441)")
        self.assertIsInstance(res, Result)
        self.assertEqual(res, ("normal", 0, 1))
        self.assertEqual(evaluate_expr("4(4)").status, "cycle")

        src = """
            # Application of composition to identity
            compose(f,g,x) = f(g(x));
            twice = compose(I, I);
            twice(I);  # Result
        """
        bindings = {"I": 0}
        self.assertEqual(compile_expr(src, bindings), 284087)
        self.assertEqual(evaluate_expr(src, bindings), ("normal", 0, 5))
        self.assertEqual(bindings, {"I": 0})

    def test_order_and_budgets(self) -> None:
        self.assertEqual(compile_expr("2(4,0)"), compile_expr("(2(4))(0)"))
        self.assertNotEqual(compile_expr("2(4,0)"), compile_expr("2(4(0))"))
        self.assertEqual(evaluate_expr("0(441)", max_steps=1), ("steps", None, 1))
        self.assertEqual(evaluate_expr("4", max_nodes=1).status, "nodes")
        self.assertEqual(compile_expr("0(0)", max_bits=1), 1)
        self.assertEqual(compile_expr("0(0,0)", max_bits=2), 3)
        self.assertEqual(compile_expr("I(x)=x; I", max_bits=0), 0)

        for src in ("4", "0(0,0)", "unused=4; 0", "0x4"):
            with self.subTest(src=src), self.assertRaises(OverflowError):
                compile_expr(src, max_bits=1)
        with self.assertRaises(OverflowError):
            compile_expr("0", {"n": 2}, max_bits=1)

    def test_closed_and_scoped(self) -> None:
        self.assertEqual(compile_expr("I=0; C(x)=I; C"), 6)
        self.assertEqual(compile_expr("I=0; C(I,z)=I; C"), 2)
        self.assertEqual(
            compile_expr("D(x)=x(x); K(y)=D; K"),
            oracle.encode_nat(_wrap_lams(2, oracle.App(oracle.Var(0), oracle.Var(0)))),
        )
        self.assertEqual(
            compile_expr("A(f,g,x)=f(g(x)); A"),
            compile_expr("B(z,t,a)=z(t(a)); B"),
        )
        # S = λx.λy.λz. (x z) (y z): De Bruijn indices x=2, y=1, z=0
        s_term = _wrap_lams(
            3,
            oracle.App(
                oracle.App(oracle.Var(2), oracle.Var(0)),
                oracle.App(oracle.Var(1), oracle.Var(0)),
            ),
        )
        self.assertEqual(compile_expr("S(x,y,z)=x(z,y(z)); S"), oracle.encode_nat(s_term))

    def test_against_oracle_trees_and_giant_binder(self) -> None:
        rng = random.Random(303)
        samples = [0, 1, 4, 1794]
        samples.extend(rng.getrandbits(96) for _ in range(60))
        for n in samples:
            term = oracle.decode_nat(n)
            d = rng.choice([1, 2, 7, 8, 9, 20])
            params = ",".join(f"x{i}" for i in range(d))
            # Under d binders x0..x_{d-1}, x0 has De Bruijn index d - 1.
            x0 = oracle.Var(d - 1)
            for body, expected in [
                ("A", _insert_closed(term, d, d)),
                ("A(A)", _wrap_lams(d, oracle.App(term, term))),
                ("x0(A,x0)", _wrap_lams(d, oracle.App(oracle.App(x0, term), x0))),
                ("A(x0(A))", _wrap_lams(d, oracle.App(term, oracle.App(x0, term)))),
            ]:
                src = f"F({params})={body}; F"
                with self.subTest(n=n, src=src):
                    self.assertEqual(compile_expr(src, {"A": n}), oracle.encode_nat(expected))
            self.assertEqual(compile_expr("A(A)", {"A": n}), oracle.encode_nat(oracle.App(term, term)))
            self.assertEqual(compile_expr("0(A)", {"A": n}), 12 * n + 1)

        # Giant binder k = 10**40 (far beyond u64::MAX) works in pure Python
        giant_k = 10**40
        giant = _encode_giant_var(giant_k - 1, giant_k)
        self.assertEqual(_decode_giant_var(giant), (giant_k - 1, giant_k))
        # F(x0,x1,x2) = A merges 3 outer binders and shifts level by +3
        wrapped = compile_expr("F(x0,x1,x2)=A; F", {"A": giant})
        self.assertEqual(_decode_giant_var(wrapped), (giant_k - 1 + 3, giant_k + 3))
        # Zero-decode tail shortcut for 0(A)
        self.assertEqual(compile_expr("0(A)", {"A": giant}), 12 * giant + 1)

    def test_deep_and_long(self) -> None:
        k = 3000
        self.assertEqual(compile_expr("0(" * k + "0" + ")" * k), (12**k - 1) // 11)
        self.assertEqual(compile_expr("0" + "(0)" * k), (1 << k) - 1)
        self.assertEqual(compile_expr("1" + "0" * 4500), 10**4500)

    def test_invalid_syntax(self) -> None:
        invalid = (
            "",
            "  # comment only",
            ";",
            "x",
            "-1",
            "0 1",
            "0()",
            "()",
            "(0,1)",
            "0,1",
            "0(,1)",
            "0(0,)",
            "(0",
            "0)",
            "0(0))",
            "0;1",
            "0;;",
            "0=0;0",
            "=0;0",
            "X=;0",
            "x=0;",
            "x=0; x=1; x",
            "f(x,x)=x;f",
            "f()=0;f",
            "f(x,)=x;f",
            "f(x y)=x;f",
            "f(x)=f(x);f",
            "f=x;x=0;f",
            "0_1",
            "0x",
            "f(x)=x; x",
            "open('test')",
            "0.__class__",
            "x=1",
            "a=0; 1=2",
        )
        for text in invalid:
            with self.subTest(text=text), self.assertRaises(ExpressionError):
                compile_expr(text)
        with self.assertRaises(ExpressionError) as caught:
            compile_expr("I=0;\n I(bad)")
        self.assertEqual((caught.exception.line, caught.exception.column), (2, 4))

    def test_invalid_options(self) -> None:
        with self.assertRaises(TypeError):
            compile_expr(12)  # type: ignore[arg-type]
        for bindings in ({"x": -2}, {"x": True}, {"X!": 4}, [], {1: 0}):
            with self.subTest(bindings=bindings), self.assertRaises((TypeError, ValueError)):
                compile_expr("0", bindings)  # type: ignore[arg-type]
        for bad in (-1, True):
            with self.assertRaises((TypeError, ValueError)):
                compile_expr("0", max_bits=bad)
            with self.assertRaises((TypeError, ValueError)):
                evaluate_expr("0", max_steps=bad)
            with self.assertRaises((TypeError, ValueError)):
                evaluate_expr("0", max_nodes=bad)

    def test_evaluate_expr_native_and_pure_python_parity(self) -> None:
        cases = [
            ("I(x)=x; I", None, {}),
            ("drop(x,y)=y; drop(441)", None, {}),
            ("4(4)", None, {"max_steps": 16}),
            ("0(441)", None, {"max_steps": 1}),
            ("4", None, {"max_nodes": 1}),
            ("compose(f,g,x)=f(g(x)); twice=compose(I,I); twice(I)", {"I": 0}, {}),
        ]
        for src, bindings, kwargs in cases:
            with mock.patch.object(limb, "native", None):
                py_res = evaluate_expr(src, bindings, **kwargs)
            if limb.native is not None:
                rs_res = evaluate_expr(src, bindings, **kwargs)
                self.assertEqual(py_res, rs_res, msg=f"mismatch on {src!r}")
            else:
                self.assertIsInstance(py_res, Result)


if __name__ == "__main__":
    unittest.main()
