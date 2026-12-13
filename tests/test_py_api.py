"""Comprehensive API and error-handling tests for the `limb._native` PyO3 extension."""

from __future__ import annotations

import unittest

from limb import native


@unittest.skipIf(native is None, "native extension not built (run scripts/build_py.py)")
class NativeApiTests(unittest.TestCase):
    def test_module_names_and_rank_validation(self) -> None:
        for cls in (
            native.Prepared,
            native.CompiledFamilies,
            native.CompactNormal,
            native.Symbolic,
            native.InverseIndex,
        ):
            self.assertEqual(cls.__module__, "limb._native")

        # PyBool must be rejected with TypeError, negative ints with ValueError.
        for bad_bool in (True, False):
            with self.assertRaises(TypeError):
                native.step(bad_bool)
            with self.assertRaises(TypeError):
                native.normalize(bad_bool)
            with self.assertRaises(TypeError):
                native.Prepared(bad_bool)
        for neg in (-1, -(10**30)):
            with self.assertRaises(ValueError):
                native.step(neg)
            with self.assertRaises(ValueError):
                native.lid_to_blc(neg)
        for bad_type in ("0", 1.5, None):
            with self.assertRaises(TypeError):
                native.step(bad_type)

    def test_eval_prepared_tree_reduce_successors_and_bench(self) -> None:
        # Prepared handles (small and BigUint ranks + non-zero context)
        p = native.Prepared(21185, 0)
        self.assertGreater(p.nodes, 0)
        self.assertEqual(p.step(), 0)
        self.assertEqual(p.normalize(16, 128), ("normal", 0, 1))
        self.assertEqual(p.normalize(0, 128), ("steps", None, 0))

        big = 12 * (1 << 80) + 1  # (λx.x) Q -> Q in 1 step
        pb = native.Prepared(big)
        self.assertEqual(pb.step(), 1 << 80)
        self.assertEqual(pb.normalize(16, 1024), native.normalize(big, 0, 16, 1024))

        pc = native.Prepared(0, 2)
        self.assertEqual(pc.nodes, 1)
        self.assertIsNone(pc.step())
        self.assertEqual(pc.normalize(8, 16), ("normal", 0, 0))

        # reduce_at & successors
        succs = native.successors(21185)
        self.assertIn(("", 0), succs)
        self.assertEqual(native.reduce_at(21185, 0, ""), 0)
        with self.assertRaises(ValueError):
            native.reduce_at(0, 0, "")
        with self.assertRaises(ValueError):
            native.reduce_at(21185, 0, "0001")
        with self.assertRaises(ValueError):
            native.blc_to_lid("01")
        with self.assertRaises(ValueError):
            native.normalize_blc("invalid")

        # Flat tree evaluator: (λx.x)(λx.x) -> λx.x
        status, out, steps = native.tree([(0, None), (1, 0), (1, 0)], 0, 16, 64)
        self.assertEqual((status, out, steps), ("normal", [(1, 0)], 1))
        # Open context tree: free var at level 1 under context 2
        self.assertEqual(native.tree([(0, 1)], 2, 16, 64), ("normal", [(0, 1)], 0))
        # Invalid flat trees
        with self.assertRaises(ValueError):
            native.tree([])  # incomplete
        with self.assertRaises(ValueError):
            native.tree([(0, None), (1, 0)])  # incomplete
        with self.assertRaises(ValueError):
            native.tree([(1, 0), (1, 0)])  # excess nodes
        with self.assertRaises(ValueError):
            native.tree([(1, 1)])  # level out of scope
        with self.assertRaises(OverflowError):
            native.tree([(2**64 - 1, 0)], 1)  # depth overflow

        # bench across all three modes + error cases
        sample = [0, 1, 21185]
        for mode in ("tree", "plain", "lid"):
            times, rows = native.bench(sample, 2, mode)
            self.assertEqual(len(times), 2)
            self.assertEqual(rows, [("normal", 0, 0), ("normal", 0, 1), ("normal", 0, 1)])
        with self.assertRaises(ValueError):
            native.bench(sample, 0, "lid")
        with self.assertRaises(ValueError):
            native.bench(sample, 1, "unknown")
        with self.assertRaises(ValueError):
            native.bench([441], 1, "tree")  # Omega does not normalize

    def test_batch_functions_and_limits(self) -> None:
        rows = native.interval(0, 64, 0, 32, 256)
        self.assertEqual(len(rows), 64)
        for i, row in enumerate(rows):
            self.assertEqual(row, native.normalize(i, 0, 32, 256))

        open_rows = native.interval(0, 16, 2, 16, 64)
        self.assertEqual(open_rows[0], ("normal", 0, 0))

        fs = native.first_steps(0, 64, 0)
        self.assertEqual(fs, [native.step(i, 0) for i in range(64)])

        # scan with trailing context and parallel flag
        c_par, ex_par = native.scan(0, 500, 32, 100, True, 0)
        c_seq, ex_seq = native.scan(0, 500, 32, 100, False, 0)
        self.assertEqual((c_par, ex_par), (c_seq, ex_seq))
        c_ctx, ex_ctx = native.scan(0, 32, 16, 64, True, 2)
        self.assertEqual(sum(c_ctx), 32)
        self.assertEqual(len(ex_ctx), sum(c_ctx[1:]))

        # counts accepting bool and str BatchMode
        expected = native.counts(0, 2000, 64, 512, "parallel")
        for mode in (True, False, "plain", "lid", "batch", "parallel", None):
            got = native.counts(0, 2000, 64, 512) if mode is None else native.counts(0, 2000, 64, 512, mode)
            self.assertEqual(got, expected)
        with self.assertRaises(ValueError):
            native.counts(0, 10, 16, 64, "invalid")
        with self.assertRaises(TypeError):
            native.counts(0, 10, 16, 64, 123)

        # Block size cap (> 1 << 20)
        too_big = (1 << 20) + 1
        with self.assertRaises(ValueError):
            native.interval(0, too_big)
        with self.assertRaises(ValueError):
            native.scan(0, too_big)
        with self.assertRaises(ValueError):
            native.first_steps(0, too_big)

    def test_compiled_families(self) -> None:
        cf = native.CompiledFamilies(1000, 2, 5000)
        self.assertGreater(len(cf), 300)
        self.assertFalse(cf.truncated)
        self.assertTrue(cf.verify())

        rule, steps, path, parents = cf.family(0)
        self.assertEqual(len(rule), 4)
        self.assertEqual(steps, 1)
        self.assertIsNotNone(path)
        self.assertIsNone(parents)
        with self.assertRaises(IndexError):
            cf.family(len(cf))

        jump = cf.jump(11 + 576 * 7, 2)
        self.assertIsNotNone(jump)
        self.assertEqual((jump[0], jump[1]), (0, 2))

        cov = cf.coverage(0, 10_000, 1)
        proj = cf.project(0, 10_000, 1)
        self.assertEqual(len(proj), 10_000)
        self.assertEqual(cov, sum(1 for x in proj if x is not None and x[1] == 1))

        self.assertEqual(cf.normalize(21185, 32, 256), native.normalize(21185, 0, 32, 256))
        self.assertEqual(cf.interval(0, 128, 32, 256), native.interval(0, 128, 0, 32, 256))

        with self.assertRaises(ValueError):
            native.CompiledFamilies(10, 0, 1)
        with self.assertRaises(ValueError):
            cf.project(0, (1 << 20) + 1, 1)
        with self.assertRaises(ValueError):
            cf.interval(0, (1 << 20) + 1, 16, 64)

    def test_grammar_compact_and_symbolic(self) -> None:
        comp = native.normalize_compact(21185)
        self.assertIsNotNone(comp)
        self.assertEqual(comp.nodes, 1)
        self.assertEqual(comp.binders, 1)
        self.assertEqual(comp.height, 2)
        self.assertEqual(comp.steps, 1)
        self.assertGreaterEqual(comp.work, 1)
        self.assertIsInstance(comp.method, str)
        self.assertEqual(comp.context, 0)
        self.assertEqual(comp.rule_count, len(comp.rules()))
        self.assertEqual(comp.prefix(10), [0, 2])
        self.assertEqual(comp.token(""), 0)
        self.assertEqual(comp.token("0"), 2)
        self.assertIsNone(comp.token("1"))
        self.assertEqual(comp.subtree(""), (1, 1, 2))
        self.assertEqual(comp.variable_count(0), 1)
        self.assertEqual(comp.binder_count(""), 1)
        self.assertEqual(comp.binder_count("", modulus=5), 1)

        # first_compact & classify_compact
        fc = native.first_compact([0, 21185, 441], [1024, 16384], 65_536, True)
        self.assertEqual(len(fc), 3)
        self.assertIsNotNone(fc[0])
        self.assertIsNotNone(fc[1])
        self.assertIsNone(fc[2])

        classes = native.classify_compact([0, 1, 21185, 441], 0, 16384, 65_536, 1200, True)
        self.assertEqual(len(classes), 4)
        # 0, 1, 21185 all normalize to I -> same representative 0
        for row in classes[:3]:
            self.assertIsNotNone(row)
            self.assertEqual(row[0], 0)
            self.assertFalse(row[1])
        self.assertIsNone(classes[3])

        # Symbolic object properties
        sym = native.analyze_symbolic(49_893_849)
        self.assertIsNotNone(sym)
        self.assertEqual(sym.label, "N(2^(2^50331648))")
        self.assertGreater(sym.work, 0)
        self.assertTrue(sym.is_church)
        self.assertIsNone(sym.seed)
        self.assertGreater(sym.bits_lower_bound, 1_000_000)
        self.assertGreater(sym.formula_size, 0)
        self.assertIsNone(sym.value(max_bits=64))
        self.assertEqual(sym.modulo(7), 2)
        self.assertEqual(sym.measures_mod(7), (5, 2, 5))
        self.assertEqual(sym.variable_mod(0, 7), 2)
        self.assertEqual(sym.token("001"), 1)
        self.assertIsNone(native.analyze_symbolic(441))

    def test_prove_meetings_and_rigid_batch(self) -> None:
        batch = native.rigid_destinations([0, 441, 1521, 21185], 16, 256)
        self.assertEqual(len(batch), 4)
        self.assertIsNone(batch[0])
        self.assertEqual(batch[1], native.rigid_destination(441, 16, 256))
        self.assertEqual(batch[2], native.rigid_destination(1521, 16, 256))
        self.assertIsNone(batch[3])

        reps, edges = native.meetings([0, 1, 21185])
        self.assertEqual(reps, [0, 0, 0])
        self.assertEqual(len(edges), 2)
        with self.assertRaises(ValueError):
            native.meetings([1, 1])
        with self.assertRaises(ValueError):
            native.meetings([5, 2])

    def test_search_route_and_prove_range(self) -> None:
        # Normalizing terms must never yield a divergence route
        self.assertIsNone(native.search_route(0))
        self.assertIsNone(native.search_route(21185))
        self.assertIsNone(native.search_route(21185, "best", 64, 128))

        # Canonical head (Omega = 441), table (1521), and recurrence (7_349_841) witnesses
        self.assertEqual(native.search_route(441, "head"), ("H", "H 441 0 r"))
        self.assertEqual(native.search_route(441, "best", 32, 64), ("H", "H 441 0 r"))
        self.assertEqual(native.search_route(441, "light"), ("H", "H 441 0 r"))
        self.assertEqual(native.search_route(441, "full"), ("H", "H 441 0 r"))
        tbl = native.search_route(1521, "best", 32, 64)
        self.assertIsNotNone(tbl)
        self.assertEqual(tbl[0], "C")
        self.assertTrue(tbl[1].startswith("C 1521 0 "))

        rec = native.search_route(7_349_841, "head", 64, 128)
        self.assertIsNotNone(rec)
        self.assertEqual(rec[0], "R")
        self.assertTrue(rec[1].startswith("R 7349841 "))

        rec_best = native.search_route(7_349_841, "best", 128, 128)
        self.assertIsNotNone(rec_best)
        self.assertEqual(rec_best[0], "R")
        self.assertTrue(rec_best[1].startswith("R 7349841 "))

        # Invalid mode & strict u64 validation
        with self.assertRaises(ValueError):
            native.search_route(441, "invalid")
        with self.assertRaises(TypeError):
            native.search_route(True)
        with self.assertRaises(ValueError):
            native.search_route(-1)
        with self.assertRaises(OverflowError):
            native.search_route(1 << 80)

        # prove_range matches counts on [0, 10_000) and accounts for every LID
        normal_count, certs, pending = native.prove_range(0, 10_000)
        expected_counts = native.counts(0, 10_000, 256, 4096)
        self.assertEqual(normal_count, expected_counts[0])
        self.assertEqual(normal_count + len(certs) + len(pending), 10_000)
        self.assertGreater(len(certs), 0)
        cert_lids = {lid for lid, _, _ in certs}
        self.assertIn(441, cert_lids)

        # Empty range & boundary/validation errors
        self.assertEqual(native.prove_range(5, 5), (0, [], []))
        with self.assertRaises(ValueError):
            native.prove_range(10, 5)
        with self.assertRaises(ValueError):
            native.prove_range(0, (1 << 20) + 1)
        with self.assertRaises(TypeError):
            native.prove_range(True, 10)
        with self.assertRaises(ValueError):
            native.prove_range(-1, 10)

    def test_inverse_index_extract_and_synthesis(self) -> None:
        idx = native.InverseIndex(0, 2048)
        self.assertEqual(idx.start, 0)
        self.assertEqual(idx.count, 2048)
        self.assertEqual(len(idx), idx.edges)
        self.assertGreater(idx.edges, 0)
        self.assertGreaterEqual(idx.big_edges, 0)
        self.assertGreater(idx.distinct, 0)
        self.assertGreater(idx.storage_bytes, 0)

        preds = idx.predecessors(0)
        self.assertEqual(len(preds), idx.multiplicity(0))
        self.assertEqual(idx.minimum(0), preds[0])
        with self.assertRaises(TypeError):
            idx.multiplicity(True)
        with self.assertRaises(OverflowError):
            native.InverseIndex(2**64 - 1, 2)

        # best_expansions batch + error mappings
        batch = native.best_expansions([0, 1, 2, 10], 1_000_000)
        self.assertEqual(batch, [native.best_expansion(n, 1_000_000) for n in (0, 1, 2, 10)])
        with self.assertRaises(ValueError):
            native.best_expansion(441, 1)  # Budget error -> ValueError
        with self.assertRaises(OverflowError):
            native.best_expansion(1 << 130, 1_000_000)  # Overflow -> OverflowError

        # search_normals alias + normal_routes
        res1 = native.synth_search([0, 2], 512, 32, 128)
        res2 = native.search_normals([0, 2], 512, 32, 128)
        self.assertEqual(res1, res2)
        routes = native.normal_routes([(0, 0), (1, 0), (21185, 0)], 32, 128)
        self.assertEqual(routes, ["-", "r", "r"])
        self.assertIsNone(native.normal_routes([(441, 0)], 8, 64))


if __name__ == "__main__":
    unittest.main()
