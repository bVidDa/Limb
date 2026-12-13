"""Unit tests for the standalone optional SAT table synthesizer (`tools/synth_tables.py`)."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from limb.oracle import decode_nat
from tools import synth_tables as st

HAS_PYSAT = importlib.util.find_spec("pysat") is not None


def _sat_model_exists(clauses: list[tuple[int, ...]], forced: dict[int, bool]) -> bool:
    """Tiny unit-propagation + backtracking check for small CNFs without `python-sat`."""
    assignment = dict(forced)

    def simplify(cnf: list[tuple[int, ...]], assign: dict[int, bool]) -> list[tuple[int, ...]] | None:
        while True:
            new_cnf: list[tuple[int, ...]] = []
            unit_lit = 0
            for clause in cnf:
                sat = False
                rem: list[int] = []
                for lit in clause:
                    var = abs(lit)
                    if var in assign:
                        if assign[var] == (lit > 0):
                            sat = True
                            break
                    else:
                        rem.append(lit)
                if sat:
                    continue
                if not rem:
                    return None
                if len(rem) == 1 and unit_lit == 0:
                    unit_lit = rem[0]
                new_cnf.append(tuple(rem))
            if unit_lit == 0:
                return new_cnf
            assign[abs(unit_lit)] = unit_lit > 0
            cnf = new_cnf

    def solve(cnf: list[tuple[int, ...]], assign: dict[int, bool]) -> bool:
        reduced = simplify(cnf, assign)
        if reduced is None:
            return False
        if not reduced:
            return True
        var = abs(reduced[0][0])
        for val in (True, False):
            branch = dict(assign)
            branch[var] = val
            if solve(reduced, branch):
                return True
        return False

    return solve(clauses, assignment)


class SynthTablesTests(unittest.TestCase):
    def test_build_cnf_omega_all_seven_modes(self) -> None:
        omega = decode_nat(441)
        self.assertEqual(
            st.MODES,
            ("spine", "sparse", "general", "absorb", "absorb1", "free", "free1"),
        )
        for mode in st.MODES:
            with self.subTest(mode=mode):
                built = st.build_cnf(omega, marks=3, mode=mode)
                self.assertIsNotNone(built)
                clauses, row_vars = built
                self.assertGreater(len(clauses), 1)
                self.assertGreater(len(row_vars), 0)
                self.assertEqual(clauses[0], (1,))
                for clause in clauses:
                    self.assertTrue(all(isinstance(lit, int) and lit != 0 for lit in clause))
                # The classic Omega rule (2, 2, 1) must satisfy every mode's CNF.
                self.assertIn((2, 2, 1), row_vars)
                forced = {v: (r == (2, 2, 1)) for r, v in row_vars.items()}
                self.assertTrue(
                    _sat_model_exists(clauses, forced),
                    f"Omega CNF should be satisfiable by (2, 2, 1) under mode={mode!r}",
                )

    def test_build_cnf_validation_and_edge_cases(self) -> None:
        omega = decode_nat(441)
        with self.assertRaises(ValueError):
            st.build_cnf(omega, marks=3, mode="bogus")
        with self.assertRaises(ValueError):
            st.build_cnf(omega, marks=2, mode="spine")
        with self.assertRaises(ValueError):
            st.build_cnf(omega, marks=3, mode="spine", max_clauses=0)
        # Clause budget overflow returns None cleanly
        self.assertIsNone(st.build_cnf(omega, marks=4, mode="general", max_clauses=1))
        # Normal form I (LID 0) has no head redex for spine mode
        self.assertIsNone(st.build_cnf(decode_nat(0), marks=3, mode="spine"))

    def test_is_safe_table_and_format_lean_table(self) -> None:
        omega_table = st.expand_rules([(2, 2, 1)])
        self.assertTrue(st.is_safe_table(omega_table))
        self.assertTrue(st.is_safe_table([(1, 0, 1)]))
        self.assertTrue(st.is_safe_table([(1, 0, 1), (0, -1, 0), (0, 1, 2)]))

        # Exact Lean `Verify.lean` wire format
        self.assertEqual(
            st.format_lean_table(omega_table),
            "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1",
        )

        # Unsafe tables must be rejected
        for bad in (
            [],
            [(0, -1, 0)],  # missing (1, 0, 1)
            [(1, 0, 1), (0, -1, 1)],  # f=0, b=1 != 0, a=-1 != 1
            [(1, 0, 1), (0, 0, 1)],  # f=0, b=1 != 0, a=0 != 1
            [(1, 0, 1), (-1, 0, 1)],  # negative f
            [(1, 0, 1), (2, -2, 1)],  # a < -1
            [(True, 0, 1)],  # bool instead of int
        ):
            with self.subTest(bad=bad):
                self.assertFalse(st.is_safe_table(bad))
                with self.assertRaises(ValueError):
                    st.format_lean_table(bad)

    def test_pure_python_verify_table_and_reductions(self) -> None:
        omega_table = st.expand_rules([(2, 2, 1)])
        omega = decode_nat(441)
        self.assertTrue(st.verify_table(omega_table, omega))
        self.assertFalse(st.verify_table(omega_table, decode_nat(0)))
        self.assertFalse(st.verify_table(omega_table, decode_nat(21185)))

        u_omega = st.to_unary(omega)
        self.assertEqual(st.complete_dev(u_omega), u_omega)
        stepped = st.head_step(u_omega)
        self.assertEqual(stepped, (u_omega, "r"))
        self.assertIsNone(st.head_step(st.to_unary(decode_nat(0))))

    def test_discover_table_optional_pysat(self) -> None:
        omega = decode_nat(441)
        if not HAS_PYSAT:
            with self.assertRaisesRegex(RuntimeError, "python-sat is required"):
                st.discover_table(omega, marks=3, mode="spine")
        else:
            rows = st.discover_table(omega, marks=3, mode="spine")
            self.assertIsNotNone(rows)
            assert rows is not None
            self.assertTrue(st.is_safe_table(rows))
            self.assertTrue(st.verify_table(rows, omega))
            self.assertTrue(st.format_lean_table(rows).startswith("T 1 0 1 "))


if __name__ == "__main__":
    unittest.main()
