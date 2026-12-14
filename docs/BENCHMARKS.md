# Benchmarks & Performance Targets (`v0.6.0`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v0.6.0` Results (`0`-Open BLC 39b, `Ω_λ` + `OmegaVerify.lean`, `712` Open in 1B, `4` Open in 100M)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb ait census 4 39 --certs`** + `limb_verify.exe blc` | **`152,937,208`** closed (`152,443,013` normal, `494,195` div, **`0` open**); **`494,195 / 494,195`** `BlcVerify.lean` certs verified live; **`BBλ(39) > 2^7625597484990`** inline | **`17.40 s`** census + **`2.26 s`** Lean | **First `0`-open Lean-verified closure of BLC `4..=39` (`152.9M` terms)** (`v0.5.0` closed `4..=35`) |
| **`limb ait census 4 40` / `4 41` / `4 42`** (NF DP + dead-λ bijection + `run_blc_width`) | `4..=40`: `283,817,255` closed (**`3` open**, `BBλ(40) = N(2^(2^2059))`); `4..=41`: `526,039,969` closed (**`9` open**); `4..=42`: **`978,614,437`** closed (**`29` open**, **`99.9999970 %`**) | **`79.0 s`** (`40b`) / **`115.6 s`** (`41b`) / **`224.1 s`** (`42b`) | **20× fewer open than `a9lim/blam`** at 41 bits; nearly **1 billion BLC terms** in 3.7 min |
| **`limb ait omega --max-bits 40` / `41`** + `lean/OmegaVerify.lean` (exact `Q0.128`, 0 floats) | `40b`: **`[0.12556618456, 0.12598257129]`** (`open=3`); `41b`: **`[0.12558019402, 0.12598237516]`** (`open=9`, gap `0.00040218`); `35b`: `[0.12548830, 0.12598351]` | **`79.0 s`** (`40b`) / **`115.6 s`** (`41b`) | **Beats `a9lim/blam`'s 41-bit bound on BOTH sides even at 35 bits!** `OmegaVerify.lean`: 12 kernel-proved theorems |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` + live Lean 4.36.0 audit | **`712` open across all `1,000,000,000` closed terms (`99.9999288 %` closed)**: `[0,100M)`=**`4`**, `[0,200M)`=**`43`**, `[0,300M)`=`112`, `[0,500M)`=**`261`**, `[0,1B)`=**`712`** (`v0.6.0` closed **`268 / 980` (`27.35 %`)**: `124` 3-tier CDCL `Trap.Safe` + `70` `CounterMarks` + `24` `demand_pos` + `22` `Intersections` + `14` deep `Patterns` + `13` `IndSchemes` + `1` `wide_table_search`) | `723.51 s` frontier closure + **`< 0.30 s`** Lean (**`244 / 244` verified**, 0 failures) | **53.0× fewer open** than `NuevoLambda` rev6's `37,722`; **`[0, 100M)` cut `9 → 4` (`55.6 %`)**; **0 per-LID hacks** |
| **`limb prove --census 100_000_000 --dir`** + parallel Lean (`12` workers) | `1,356,465` certs/links/routes + `1,701` late pos | **`11.89 s`** prove + **`3.77 s`** Lean (**`15.67 s` total**) | **2.89× faster Rust proving** than `v0.4.0`; **`0.506 s`** on `[0, 10M)` |
| **1B Lean 4.36.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.36.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **31 / 31** `.lean` files (`11` root + `20` `Theory/*`), **137 / 137** theorems (`61` root + `76` theory) | **28.76 s** | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

### Automated Verification Gates (`fast_check.ps1` + `audit_all_lean.ps1`)

- **Rust release test suite:** **`177 / 177` passed** (including `ind_counter_unit`, `fuzz_invariants`, `fuzz_workspace`, `counter_ir`, `tree_blc_lean`, `frontier_lean`, `speed_parity`, `verify_fast_lean`, `closure_lean`, `schemes_memory_lean`, `lean_roundtrip`, `ait_verify`, `golf_links_lean`, `lambda_boxchar`).
- **Python test suites:** **`35 / 35` passed** in `0.635 s` (`test_differential`, `test_py_api`, `test_py_v05` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py`; every `.rs`, `.py`, `.lean` file strictly **`< 1,000` physical lines** (verified by `ReadAllLines().Length`).
