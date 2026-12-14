"""Deterministic seeded differential fuzzer: `limb._native` (Rust) <-> `limb.oracle` (Python).

Generates 320+ closed lambda terms (including > u64 LID ranks and long binder runs k = 8..24
crossing GAMMA = 8) with fixed seed 0x51A7C0DE and verifies bit-for-bit parity across
`lid_to_blc`, `blc_to_lid`, `step`, `normalize`, `normalize_blc`, `tree`, and `successors`.
"""

from __future__ import annotations

import random
import unittest

from limb import native, oracle
from limb.oracle import App, Lam, Term, Var

SEED = 0x51A7C0DE
U64_MAX = (1 << 64) - 1


def _wrap_lams(k: int, body: Term) -> Term:
    for _ in range(k):
        body = Lam(body)
    return body


def _gen_closed(rng: random.Random, apps: int, max_lam: int) -> Term:
    def build(depth: int, rem: int) -> Term:
        need = 1 if depth == 0 else 0
        k = max(need, rng.randint(0, max_lam))
        d = depth + k
        if rem == 0:
            return _wrap_lams(k, Var(rng.randrange(d)))
        left = rng.randrange(rem)
        return _wrap_lams(k, App(build(d, left), build(d, rem - 1 - left)))

    return build(0, apps)


def _to_flat(term: Term, ctx: int = 0) -> list[tuple[int, int | None]]:
    """Convert `oracle.Term` to preorder `(k, level_or_None)` list for `native.tree`."""
    out: list[tuple[int, int | None]] = []
    stack: list[tuple[Term, int]] = [(term, ctx)]
    while stack:
        cur, d0 = stack.pop()
        k = 0
        while isinstance(cur, Lam):
            cur = cur.body
            k += 1
        d = d0 + k
        if isinstance(cur, Var):
            out.append((k, d - 1 - cur.idx))
        elif isinstance(cur, App):
            out.append((k, None))
            stack.append((cur.arg, d))
            stack.append((cur.fun, d))
        else:
            raise TypeError(f"unexpected term: {cur!r}")
    return out


def _generate_corpus() -> list[Term]:
    rng = random.Random(SEED)
    terms: list[Term] = []

    # 280 random closed terms spanning small, medium, and > u64 ranks.
    for i in range(280):
        apps = rng.randint(0, 10 if i % 4 else 14)
        max_lam = 3 if i % 9 else 10
        terms.append(_gen_closed(rng, apps, max_lam))

    # 34 long binder-run terms explicitly crossing GAMMA = 8 (k = 8..24).
    for k in range(8, 25):
        inner = _gen_closed(rng, rng.randint(1, 5), 2)
        terms.append(_wrap_lams(k, inner))
        # Direct variable under k binders (exercises GAMMA run-length boundary).
        terms.append(_wrap_lams(k, Var(rng.randrange(k))))

    # 20 explicit > u64 rank terms with redexes and nested applications.
    for _ in range(20):
        terms.append(_gen_closed(rng, rng.randint(8, 13), 4))

    return terms


class DifferentialFuzzTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = _generate_corpus()

    def test_oracle_self_consistency_and_coverage(self) -> None:
        self.assertGreaterEqual(len(self.corpus), 320)
        big_u64_hits = 0
        long_binder_hits = 0
        for idx, term in enumerate(self.corpus):
            rank = oracle.encode_nat(term)
            if rank > U64_MAX:
                big_u64_hits += 1
            k = 0
            cur = term
            while isinstance(cur, Lam):
                k += 1
                cur = cur.body
            if k >= 8:
                long_binder_hits += 1

            self.assertEqual(oracle.decode_nat(rank), term, f"LID roundtrip #{idx}")
            bits = oracle.format_blc(term)
            self.assertEqual(oracle.parse_blc(bits), term, f"BLC roundtrip #{idx}")

            py_step = oracle.step(term)
            py_succs = oracle.successors(term)
            if py_step is None:
                self.assertEqual(py_succs, [], f"normal term has successors #{idx}")
            else:
                self.assertGreater(len(py_succs), 0)
                self.assertEqual(py_succs[0], py_step, f"leftmost redex mismatch #{idx}")

        self.assertGreaterEqual(big_u64_hits, 40, f"expected >=40 >u64 ranks, got {big_u64_hits}")
        self.assertGreaterEqual(long_binder_hits, 34)

    @unittest.skipIf(native is None, "native extension not built (run scripts/build_py.py)")
    def test_native_matches_oracle_bit_for_bit(self) -> None:
        max_steps = 48
        max_nodes = 4096
        normal_checked = 0
        big_u64_checked = 0
        succ_checked = 0

        for idx, term in enumerate(self.corpus):
            rank = oracle.encode_nat(term)
            blc_expected = oracle.format_blc(term)
            flat_in = _to_flat(term)
            if rank > U64_MAX:
                big_u64_checked += 1

            # 1 & 2: lid_to_blc and blc_to_lid (including > u64 BigUint ranks).
            self.assertEqual(native.lid_to_blc(rank), blc_expected, f"lid_to_blc #{idx}")
            self.assertEqual(native.blc_to_lid(blc_expected), rank, f"blc_to_lid #{idx}")

            # 3: step
            py_step = oracle.step(term)
            rs_step = native.step(rank)
            if py_step is None:
                self.assertIsNone(rs_step, f"step expected None #{idx}")
            else:
                self.assertEqual(rs_step, oracle.encode_nat(py_step), f"step mismatch #{idx}")

            # 4, 5 & 6: normalize, normalize_blc, and tree
            status, nf_lid, steps = native.normalize(rank, 0, max_steps, max_nodes)
            b_status, b_steps, b_nf = native.normalize_blc(blc_expected, max_steps, max_nodes)
            t_status, t_flat, t_steps = native.tree(flat_in, 0, max_steps, max_nodes)

            self.assertEqual((status, steps), (b_status, b_steps), f"blc status/steps #{idx}")
            self.assertEqual((status, steps), (t_status, t_steps), f"tree status/steps #{idx}")

            if status == "normal":
                py_nf, py_k, py_ok = oracle.normalize(term, max_steps)
                self.assertTrue(py_ok, f"oracle failed to normalize #{idx}")
                self.assertEqual(steps, py_k, f"normalize steps #{idx}")
                self.assertEqual(nf_lid, oracle.encode_nat(py_nf), f"normalize lid #{idx}")
                self.assertEqual(b_nf, oracle.format_blc(py_nf), f"normalize_blc nf #{idx}")
                self.assertEqual(t_flat, _to_flat(py_nf), f"tree nf #{idx}")
                normal_checked += 1

            # 7: successors (exact preorder redex list)
            if len(blc_expected) <= 160:
                py_succ_lids = [oracle.encode_nat(s) for s in oracle.successors(term)]
                rs_succ_lids = [lid for _, lid in native.successors(rank)]
                self.assertEqual(rs_succ_lids, py_succ_lids, f"successors #{idx}")
                succ_checked += 1

        self.assertGreaterEqual(normal_checked, 200)
        self.assertGreaterEqual(big_u64_checked, 40)
        self.assertGreaterEqual(succ_checked, 200)


if __name__ == "__main__":
    unittest.main()
