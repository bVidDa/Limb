"""Comprehensive native SDK tests covering `limb._native` symbols (68 total),
pure-β prelude exactness, exact arbitrary-precision AIT (zero floats), golf, and >60-bit prove_tree."""

from __future__ import annotations

import unittest

import limb
from limb import native

EXPECTED_SDK_SYMBOLS = {
    "__version__",
    "parse_lam",
    "parse_lam_prelude",
    "format_lam",
    "format_db",
    "boxchar",
    "blc_bit_len",
    "ast_nodes",
    "encode_church",
    "decode_church",
    "encode_bool",
    "decode_bool",
    "encode_bin_nat",
    "decode_bin_nat",
    "encode_pair",
    "decode_pair",
    "encode_list",
    "decode_list",
    "ait_census",
    "ait_bb",
    "ait_omega",
    "ait_solomonoff",
    "golf_lam",
    "golf_blc",
    "golf_lid",
    "prove_tree_blc",
    "prove_tree_lam",
    "find_pattern",
    "find_rate",
    "find_unitary",
    "synth_safe",
    "demand_eval",
}


def assert_no_floats(tc: unittest.TestCase, obj: object, path: str = "root") -> None:
    tc.assertFalse(isinstance(obj, float), f"unexpected float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(tc, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_floats(tc, v, f"{path}[{i}]")


@unittest.skipIf(native is None, "native extension not built (run scripts/build_py.py)")
class NativeAitGolfTests(unittest.TestCase):
    def test_version_symbol_count_and_reexports(self) -> None:
        self.assertEqual(limb.__version__, "1.2.0-rc1")
        self.assertEqual(native.__version__, "1.2.0-rc1")
        exported = {
            name
            for name in dir(native)
            if not name.startswith("__") or name == "__version__"
        }
        self.assertEqual(len(exported), 68)
        self.assertTrue(EXPECTED_SDK_SYMBOLS.issubset(exported))
        for name in exported - {"__version__"}:
            self.assertIs(getattr(limb, name), getattr(native, name))

    def test_lambda_parsers_formatters_boxchar_and_metrics(self) -> None:
        id_blc = native.parse_lam("\\x. x")
        self.assertEqual(id_blc, "0010")
        self.assertEqual(native.parse_lam_prelude("\\x. x"), id_blc)
        self.assertEqual(native.format_lam(id_blc), "\\a. a")
        self.assertEqual(native.format_db(id_blc), "\\. 1")
        self.assertEqual(native.blc_bit_len(id_blc), 4)
        self.assertEqual(native.ast_nodes(id_blc), 2)

        uni = native.boxchar(id_blc, "standard", "unicode")
        asc = native.boxchar(id_blc, "alt", "ascii")
        self.assertIn("─", uni)
        self.assertIn("-", asc)

        # User 1-based line:col preserved even with prelude enabled.
        with self.assertRaises(ValueError) as ctx:
            native.parse_lam_prelude("\n  unknown_ident")
        self.assertIn("2:3:", str(ctx.exception))

        with self.assertRaises(ValueError):
            native.boxchar(id_blc, "bogus", "unicode")
        with self.assertRaises(ValueError):
            native.boxchar(id_blc, "standard", "bogus")

    def test_prelude_codecs_and_pure_beta_exactness(self) -> None:
        # Church booleans
        t_blc = native.encode_bool(True)
        f_blc = native.encode_bool(False)
        self.assertEqual(native.decode_bool(t_blc), True)
        self.assertEqual(native.decode_bool(f_blc), False)
        self.assertIsNone(native.decode_bool("0010"))

        # Church numerals strictly reject eta-contracted I = \x. x
        self.assertIsNone(native.decode_church("0010"))
        for n in (0, 1, 2, 7, 12, 100):
            enc = native.encode_church(n)
            self.assertEqual(native.decode_church(enc), n)

        # Pairs and BLC Scott/pair lists
        p_blc = native.encode_pair(t_blc, native.encode_church(3))
        self.assertEqual(native.decode_pair(p_blc), (t_blc, native.encode_church(3)))
        self.assertIsNone(native.decode_pair("0010"))

        empty_blc = native.encode_list([])
        self.assertEqual(empty_blc, f_blc)
        self.assertEqual(native.decode_list(empty_blc), [])
        items = [t_blc, f_blc, native.encode_church(4), p_blc]
        lst_blc = native.encode_list(items)
        self.assertEqual(native.decode_list(lst_blc), items)

        # BinNat exact BigUint up to 2^200 + boolean-consistent polarity (0=false, 1=true)
        for val in (0, 1, 2, 5, 42, 1 << 64, 1 << 200, (1 << 200) + 987654321):
            b_blc = native.encode_bin_nat(val)
            self.assertEqual(native.decode_bin_nat(b_blc), val)
        self.assertEqual(native.decode_list(native.encode_bin_nat(1)), [t_blc])
        self.assertEqual(native.decode_list(native.encode_bin_nat(2)), [f_blc, t_blc])

        # Pure-beta prelude arithmetic exactness (zero eta!)
        def eval_church(src: str) -> int | None:
            bits = native.parse_lam_prelude(src)
            status, _, nf = native.normalize_blc(bits, 10_000, 100_000)
            self.assertEqual(status, "normal", src)
            return native.decode_church(nf)

        def eval_bool(src: str) -> bool | None:
            bits = native.parse_lam_prelude(src)
            status, _, nf = native.normalize_blc(bits, 10_000, 100_000)
            self.assertEqual(status, "normal", src)
            return native.decode_bool(nf)

        self.assertEqual(eval_church("two = succ (succ zero); pow two zero"), 1)
        self.assertEqual(eval_church("two = succ (succ zero); three = succ two; pow two three"), 8)
        self.assertEqual(
            eval_church("c3 = succ (succ (succ zero)); c4 = succ c3; mul c3 c4"),
            12,
        )
        self.assertEqual(eval_church("mul zero (succ (succ zero))"), 0)
        self.assertEqual(
            eval_church("c2 = succ (succ zero); c5 = add c2 (succ c2); sub c5 c2"),
            3,
        )
        self.assertEqual(eval_church("pred zero"), 0)
        self.assertIs(eval_bool("iszero zero"), True)
        self.assertIs(eval_bool("iszero (succ zero)"), False)
        self.assertIs(eval_bool("and true (not false)"), True)
        self.assertIs(eval_bool("or false (if false true false)"), False)
        self.assertIs(eval_bool("fst (pair true false)"), True)
        self.assertIs(eval_bool("snd (pair true false)"), False)
        self.assertIs(eval_bool("null nil"), True)
        self.assertIs(eval_bool("null (cons true nil)"), False)
        self.assertIs(eval_bool("head (cons true (cons false nil))"), True)
        self.assertIs(eval_bool("head (tail (cons true (cons false nil)))"), False)

        # Strict integer validation on prelude encoders
        with self.assertRaises(TypeError):
            native.encode_church(True)
        with self.assertRaises(ValueError):
            native.encode_church(-1)
        with self.assertRaises(TypeError):
            native.encode_bin_nat(False)
        with self.assertRaises(ValueError):
            native.encode_bin_nat(-5)

    def test_ait_exact_zero_floats_bb35_omega_solomonoff(self) -> None:
        census = native.ait_census(4, 18, emit_certs=True)
        assert_no_floats(self, census, "ait_census")
        self.assertEqual(census["total_open"], 0)
        self.assertGreater(census["total_closed"], 0)
        self.assertGreater(census["total_divergent"], 0)
        self.assertIsInstance(census["certs_text"], str)
        self.assertIn("B ", census["certs_text"])

        bb35 = native.ait_bb(35, 35)
        assert_no_floats(self, bb35, "ait_bb")
        self.assertEqual(len(bb35), 1)
        self.assertEqual(bb35[0]["bits"], 35)
        self.assertEqual(bb35[0]["open"], 0)
        self.assertEqual(bb35[0]["bb_bits"], 38_127_987_424_941)
        self.assertEqual(bb35[0]["cumulative_max"], bb35[0]["bb_bits"])
        for bits in (128, 129, 130):
            with self.assertRaisesRegex(ValueError, "127"):
                native.ait_solomonoff(bits)
        self.assertEqual(bb35[0]["witness_blc"], "01000101101010000001110011100111010")

        omega = native.ait_omega(30)
        assert_no_floats(self, omega, "ait_omega")
        self.assertEqual(omega["q_bits"], 128)
        self.assertEqual(omega["census_open"], 0)
        self.assertLess(omega["lower_q128"], omega["upper_q128"])
        self.assertLessEqual(omega["k_closed_lo_q128"], omega["k_closed_hi_q128"])
        self.assertGreaterEqual(omega["certified_digits"], 9)
        self.assertTrue(omega["certified_binary"].startswith("0.001000000"))

        sol = native.ait_solomonoff(18, top_k=5)
        assert_no_floats(self, sol, "ait_solomonoff")
        self.assertEqual(sol["q_bits"], 128)
        self.assertEqual(len(sol["entries"]), 5)
        for e in sol["entries"]:
            self.assertLessEqual(e["speed_prior_lo_q128"], e["speed_prior_hi_q128"])
            self.assertGreater(e["prior_den"], 0)

    def test_golf_lam_blc_lid(self) -> None:
        g_lam = native.golf_lam("(\\x. x) (\\y. y)")
        self.assertEqual(g_lam["best_blc"], "0010")
        self.assertGreater(g_lam["saved"], 0)
        self.assertIsNotNone(g_lam["link"])

        g_pre = native.golf_lam("add (succ zero) zero", prelude=True)
        self.assertEqual(native.decode_church(g_pre["best_blc"]), 1)
        self.assertIsNotNone(g_pre["link"])

        g_blc = native.golf_blc("0100100010")
        self.assertEqual(g_blc["best_blc"], "0010")

        g_lid = native.golf_lid(21_185, metric="lid")
        self.assertEqual(g_lid["best_lid"], 0)
        self.assertIsNotNone(g_lid["link"])

        with self.assertRaises(ValueError):
            native.golf_blc("0010", metric="invalid")

    def test_prove_tree_and_stage5_provers_over_60_bits(self) -> None:
        # >60-bit normalizing prelude term (zero u64 LID ceiling!)
        wide_norm_blc = native.parse_lam_prelude("mul (succ (succ zero)) (succ (succ (succ zero)))")
        self.assertGreater(len(wide_norm_blc), 60)
        pn = native.prove_tree_blc(wide_norm_blc)
        self.assertEqual(pn["status"], "normal")
        self.assertEqual(native.decode_church(pn["nf_blc"]), 6)
        self.assertIsNotNone(pn["cert"])
        self.assertTrue(pn["cert"].startswith("BN "))

        # >60-bit divergent term (Y applied to a non-trivial combinator under extra lambdas)
        wide_div_src = "Y (\\f x. f (pair x true))"
        wide_div_blc = native.parse_lam_prelude(wide_div_src)
        self.assertGreater(len(wide_div_blc), 60)
        pd = native.prove_tree_lam(wide_div_src, prelude=True)
        self.assertEqual(pd["status"], "divergent")
        self.assertIsNotNone(pd["cert"])
        self.assertNotEqual(pd["cert"], "")

        # BB35 symbolic witness directly via prove_tree_blc
        p35 = native.prove_tree_blc("01000101101010000001110011100111010")
        self.assertEqual(p35["status"], "normal_symbolic")
        self.assertIn("N(", p35["symbol"])

        # Direct Stage-5 / last-frontier provers accepting BOTH StrictU64 LID and BLC str
        omega_blc = native.lid_to_blc(441)
        pat_lid = native.find_pattern(441)
        pat_blc = native.find_pattern(omega_blc)
        self.assertIsNotNone(pat_lid)
        self.assertIsNotNone(pat_blc)
        self.assertTrue(pat_blc["blc_cert"].startswith("BP "))
        self.assertIsNone(native.find_pattern(0))

        rate_blc = native.lid_to_blc(5_877_801)
        self.assertEqual(native.find_rate(5_877_801)["lean"], "A 5877801 r 0 0 0 3 1")
        self.assertTrue(native.find_rate(rate_blc)["blc_cert"].startswith("BA "))
        self.assertIsNone(native.find_rate(0))

        unit_blc = native.lid_to_blc(31_818_537)
        self.assertEqual(native.find_unitary(31_818_537)["lean"], "U 31818537 - 0 0")
        self.assertEqual(native.find_unitary(unit_blc)["kind"], "U")
        self.assertIsNone(native.find_unitary(0))

        safe_lid = native.synth_safe(441, max_pre=0)
        safe_blc = native.synth_safe(omega_blc, max_pre=0)
        inter_lid = native.synth_safe(19_071_981, max_pre=1)
        self.assertEqual(safe_lid["kind"], "safe")
        self.assertEqual(safe_blc["kind"], "safe")
        self.assertIn("\nB ", safe_blc["lean"])
        self.assertEqual(inter_lid["kind"], "inter")
        self.assertIsNone(native.synth_safe(0))

        dem_norm = native.demand_eval(21_185, prove=True)
        dem_div = native.demand_eval(441)
        dem_wide = native.demand_eval(wide_norm_blc, prove=True)
        self.assertTrue(dem_norm["proven_normal"])
        self.assertFalse(dem_div["proven_normal"])
        self.assertTrue(dem_wide["proven_normal"])

        # StrictU64 validation on LidOrBlc
        with self.assertRaises(TypeError):
            native.find_pattern(True)
        with self.assertRaises(ValueError):
            native.find_rate(-1)
        with self.assertRaises(OverflowError):
            native.find_unitary(1 << 80)


if __name__ == "__main__":
    unittest.main()
