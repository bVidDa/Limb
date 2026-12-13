"""End-to-end differential tests verifying `limb._native` (PyO3) against `limb.oracle`."""

from __future__ import annotations

import unittest

from limb import native, oracle


@unittest.skipIf(native is None, "native extension not built (run scripts/build_py.py)")
class DifferentialTests(unittest.TestCase):
    def test_codec_step_and_normalize_parity(self) -> None:
        for n in range(2048):
            term = oracle.decode_nat(n)
            blc_expected = oracle.format_blc(term)
            self.assertEqual(native.lid_to_blc(n), blc_expected)
            self.assertEqual(native.blc_to_lid(blc_expected), n)

            py_step = oracle.step(term)
            rs_step = native.step(n)
            if py_step is None:
                self.assertIsNone(rs_step)
            else:
                self.assertEqual(rs_step, oracle.encode_nat(py_step))

            status, nf_lid, steps = native.normalize(n, 0, 64, 4096)
            b_status, b_steps, b_nf = native.normalize_blc(blc_expected, 64, 4096)
            self.assertEqual((status, steps), (b_status, b_steps))
            if status == "normal":
                py_nf, py_k, ok = oracle.normalize(term, 64)
                self.assertTrue(ok)
                self.assertEqual(steps, py_k)
                self.assertEqual(nf_lid, oracle.encode_nat(py_nf))
                self.assertEqual(b_nf, oracle.format_blc(py_nf))

    def test_golden_census_dag_compact_symbolic(self) -> None:
        self.assertEqual(len(native.catalog()), 2705)
        self.assertEqual(native.counts(0, 100_000, 256, 4096, True), (99332, 515, 0, 153))
        counts, ex = native.scan(0, 1000, 32, 100, True)
        self.assertEqual(counts, (998, 0, 0, 2))
        self.assertEqual(len(ex), 2)

        dag = native.normalize_dag(1_351_113, 0, 5000)
        self.assertIsNotNone(dag)
        terms, steps, nodes, _, _ = dag
        self.assertEqual((steps, nodes, len(terms)), (113_299_034, 1_463_011_221, 296))

        comp = native.normalize_compact(90_432_969)
        self.assertIsNotNone(comp)
        _, _, c_nodes, _, c_height, _, _ = comp
        self.assertEqual(c_nodes.bit_length(), 34_290)
        self.assertEqual(c_height, 142_717)

        sym = native.analyze_symbolic(49_893_849)
        self.assertIsNotNone(sym)
        label, mod7, _ = sym
        self.assertEqual(label, "N(2^(2^50331648))")
        self.assertEqual(mod7, 2)

    def test_prove_and_index(self) -> None:
        for div_lid in (441, 1521, 3033, 735_273):
            self.assertIsNotNone(native.prove_divergence(div_lid))
        for ok_lid in (0, 1, 21185, 951_705):
            self.assertIsNone(native.prove_divergence(ok_lid))
        target, paths = native.prove_normal(21185)
        self.assertEqual((target, paths), (0, ["r"]))
        dest = native.rigid_destination(441)
        self.assertEqual(dest, (441, "-", 1))

        idx = native.InverseIndex(0, 4096)
        self.assertGreater(idx.edges, 0)
        for n in range(512):
            expected = idx.minimum(n)
            if expected is not None and expected[0] >= n:
                expected = None
            self.assertEqual(native.best_expansion(n), expected)

        witnesses, first_unknown = native.synth_search([0, 1, 2], 1000, 32, 100)
        self.assertEqual(witnesses[0], 0)
        self.assertIsNone(first_unknown)


if __name__ == "__main__":
    unittest.main()
