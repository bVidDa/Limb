# Benchmarks & Performance Targets (`v0.5.0`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v0.5.0` Results (2.89× Faster 1B Prover, `< 1,000` Open in 1B, `0`-Open BLC 35b, Counter-IR & Layer-3 SDK)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb prove --census 100_000_000 --dir`** + parallel Lean (`12` workers) | `1,356,465` certs/links/routes + `1,701` late pos (`775` open before `limb close`) | **`11.89 s`** prove + **`3.77 s`** Lean (**`15.67 s` total**) | **2.89× faster Rust proving** than `v0.4.0` (`34.35 s → 11.89 s`); **`0.506 s`** on `[0, 10M)` |
| **1B Lean 4.36.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, `Verify.lean` + C# chunker, 12 workers) | **`11,284,254 / 11,284,254`** (incl. all 3 formerly hanging depth-25 table-231 LIDs) | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0` (`377.2 s + 3 hangs`), **0 hangs** |
| **1B automated last-frontier closure (`limb close`)** across `[0, 1B)` + live Lean 4.36.0 audit | **`980` open across all `1,000,000,000` closed terms (`99.999902 %` closed)**: `[0,100M)`=`9`, `[0,500M)`=`370`, `[500M,1B)`=`610` (R1 closed `1,206 / 2,186`: `643` pure-Rust CDCL SAT `Trap.Safe` + `71` `Intersections` + `92` deep `Patterns` + `122` Tier-3 + `82` curated + `69` `Rates` + `44` `Unitaries` + `30` bitset `bridges` + `52` `demand_pos`) | `419.87 s` frontier SAT + **`0.99 s`** Lean (**`1,154 / 1,154` verified**, 0 failures) | **38.5× fewer open** than `NuevoLambda` rev6's `37,722`; single digits (**`9` open**) in `[0, 100M)`; **0 per-LID hacks** |
| **`limb extract-ir --batch`** on all `980` remaining open 1B LIDs (`--events 32768 --mode strong`) | **`257 / 980` (`26.2 %`)** zero-mismatch counter skeletons (`linear=24`, `quadratic=179`, `cubic=41`, `coupled_affine=13`, `verified_visits >= 4`, `0` mismatches) | **`1.841 s`** | Honest `"proof_status": "empirical_fit"`, ready for `Blind-TIPL` |
| **`limb ait census 4 35 --certs`** + `limb_verify.exe blc` | **`13,177,198`** closed (`13,141,028` normal, `36,170` div, **`0` open**); `36,150` `BlcVerify.lean` certs verified live; **`BBλ(35) = 5·3²⁷ + 6 = 38,127,987,424,941`** bits inline | **`340 ms`** census | **0 open across all 13.18M terms `4..=35` bits**; **1.66× faster** than `v0.4.0` (`564 ms → 340 ms`) |
| **`limb ait omega --max-bits 35`** (exact `Q0.128` fixed-point, 0 floats) | **9 certified leading binary digits (`0.001000000`)**, **`[0.1252054658, 0.1259841838]`** | **`339 ms`** | **Beats `a9lim/blam`'s 41-bit upper bound (`0.12598526`) using only 35 bits!** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med (**0.14 ms** min) |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.36.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **28 / 28** `.lean` files (`10` root + `18` `Theory/*`), **114 / 114** theorems (`44` root + `70` theory) | **26.60 s** | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

### Automated Verification Gates (`fast_check.ps1` + `audit_all_lean.ps1`)

- **Rust release test suite:** **`160 / 160` passed** (including `fuzz_invariants` `2.52 s`, `fuzz_workspace` `0.08 s`, `counter_ir`, `tree_blc_lean`, `frontier_lean`, `speed_parity`, `verify_fast_lean`, `closure_lean`, `schemes_memory_lean`, `lean_roundtrip`, `ait_verify`, `golf_links_lean`, `lambda_boxchar`).
- **Python test suites:** **`35 / 35` passed** in `0.656 s` (`test_differential`, `test_py_api`, `test_py_v05` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py`; every `.rs`, `.py`, `.lean` file strictly **`< 1,000` physical lines** (verified by `ReadAllLines().Length`).
