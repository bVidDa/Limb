# Benchmarks & Performance Targets (`v0.7.0`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v0.7.0` Results (`0`-Open `[0, 100M)` & `BLC 4..40`, Pentational `BBλ(40)`, `1` Open in `41b`, `465` Open in `1B`)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb ait census 4 40 --certs`** + `limb_verify.exe blc` | **`283,817,255`** closed (`282,855,032` normal, `962,223` div, **`0` open**); **`962,223 / 962,223`** `BlcVerify.lean` certs verified live; **`BBλ(39) > 2^12086286059297`**, **`BBλ(40) > 2^^^17`** (`F F F`, `SelfIter.lean`) | **`30.24 s`** census + **`5.18 s`** Lean | **First `0`-open Lean-verified closure of BLC `4..=40` (`283.8M` terms)** & **2.6× faster** than `v0.6.0`'s `79.0 s` |
| **`limb ait census 4 41` / `4 42`** (NF DP + `SelfIter` + `IndexedMarks` + CDCL `Tag P`) | `4..=41`: `526,039,969` closed (**`1` open** — `S (S S) S`, down `9 → 1`); `4..=42`: **`978,614,437`** closed (**`12` open**, **`99.9999988 %`**, down `29 → 12`) | **`48.01 s`** (`41b`) / **`105.96 s`** (`42b`) | **`184×` fewer open than `a9lim/blam`** at 41 bits; **2.4× / 2.1× faster** than `v0.6.0` |
| **`limb ait omega --max-bits 40` / `41`** + 4-module `OmegaVerify` (exact `Q0.128`, 0 floats) | `41b`: **`[0.12570438500, 0.12598107910]`** (`open=1`, width `0.00027669`, **31.2 % tighter** than `v0.6.0`); `40b`: **`[0.12569600860, 0.12598123762]`** (`open=0`); `35b`: `[0.12565158, 0.12598200]` | **`29.17 s`** (`40b`) / **`46.22 s`** (`41b`) | **2.5× faster** than `v0.6.0` (`115.6 s`); `31` kernel-proved theorems across `OmegaCore`/`OmegaNormVerify`/`OmegaDivVerify`/`OmegaVerify` |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` + live Lean 4.36.0 audit | **`[0, 100M)` = `0` OPEN (`100.000000 %` CLOSED!)**, `[0, 200M)` = **`19`** (`-55.8 %`), `[0, 300M)` = `66`, `[0, 500M)` = **`158`** (`-39.5 %`), **`[0, 1B)` = `465` open (`99.9999535 %` closed)** (`v0.7.0` closed **`247 / 712` (`34.69 %`)**: `193` `IndexedMarks` + `19` demand `Patterns` + `15` `demand_pos` + `12` CDCL `CounterMarks` + `6` `Links` + `2` `Trap.Safe`) | `223.09 s` frontier closure (`3.2×` faster than `v0.6.0`) + **`232 / 232`** Lean certs verified live (`EXIT=0`) | **First `0`-open closure of `[0, 100M)`**; **`81.1×` fewer open** than `NuevoLambda` rev6 (`37,722`); **0 per-LID hacks** |
| **`limb prove --census 100_000_000 --dir`** + parallel Lean (`12` workers) | `1,356,465` certs/links/routes + `1,701` late pos | **`11.89 s`** prove + **`3.77 s`** Lean (**`15.67 s` total**) | **2.89× faster Rust proving** than `v0.4.0`; **`0.506 s`** on `[0, 10M)` |
| **1B Lean 4.36.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.36.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **36 / 36** `.lean` files (`14` root + `22` `Theory/*`), **178 / 178** theorems (`83` root + `95` theory) | **33.91 s** | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

### Automated Verification Gates (`fast_check.ps1` + `audit_all_lean.ps1`)

- **Rust release test suite:** **`190 / 190` passed** (including `frontier_lean` asserting **`22/22 = 0` open in `[0, 100M)`** with live Lean audit, `indexed_marks_lean`, `ind_counter_unit`, `fuzz_invariants`, `fuzz_workspace`, `counter_ir`, `tree_blc_lean`, `speed_parity`, `verify_fast_lean`, `closure_lean`, `schemes_memory_lean`, `lean_roundtrip`, `ait_verify`, `golf_links_lean`, `lambda_boxchar`).
- **Python test suites:** **`35 / 35` passed** in `0.599 s` (`test_differential`, `test_py_api`, `test_py_v05` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py`; every `.rs`, `.py`, `.lean`, `.ps1` file strictly **`< 1,000` physical lines** (verified by `ReadAllLines().Length`).
