# Benchmarks & Performance Targets (`v1.1.0`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.37.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v1.1.0` Results (`0`-Open `BLC 4..=43`, Exact `BBλ(43) > 2^^^^4`, `13` Open in `BLC 44`, `0` Open in `[0, 200M)`, `123` Open in `[0, 1B)`, `Ω_λ(43)`)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb ait census 4 43 --certs`** + `limb_verify.exe blc --jobs 8` | **`1,819,529,156`** closed (`1,812,839,229` normal, `6,689,927` div, **`0` open**; `43b` row: `840,914,719` = `837,753,659` norm + `3,161,060` div + **`0` open**); **`6,689,927 / 6,689,927`** `BlcVerify.lean` certs verified live; exact **`BBλ(43) = (M+56)·2^(M-1)-24 > 2^^^^4`** (`EB_pre(1)`) | **`511.8 s`** census (`1,987.6 MB` peak RSS) + **`24.9 s`** Lean (`268.5k certs/s`) | **First `0`-open Lean-verified closure of `BLC 4..=43` (`1.82B` terms)** & exact **`BBλ(43)`** (`14 → 0` vs `v1.0.2`); `extract-certs` matched `10/10` holdouts in `0.872 s` |
| **`limb prove --blc-file open44.txt --deep`** + `limb_verify.exe blc` | **`BLC 44`** (`1,573,331,752` terms): closed **`18 / 31`** previously open (**`4`** norm + **`14`** div: `BCTL:7, BW/BIx:2, BW/BA:2, BW/BInd:1, BW/BC:1, BRy/D:1`) → **`13` open (`99.9999992 %`)** | **`278.2 s`** prove + **`0.061 s`** Lean (`14 / 14`) | Direct `TreeProver` + `BW`/`BCTL`/`BRy` closure on 44-bit frontier |
| **`limb ait omega --max-bits 43`** + 4-module `OmegaVerify` (exact `Q0.128`, 0 floats) | `43b` (`open=0`): **`[0.12574552601, 0.12597933423]`** (width **`2.33808e-4`**, `certified_binary = 0.001000000` [9 bits]); `lower_43 > 515/4096` (`12`-bit) & `> 65923/524288` (`19`-bit) | **`534.5 s`** exact `Q0.128` census + tail certification | Tightened from `v1.0.2` `42b` width `2.40969e-4`; `0` open at `43b` |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` + live Lean 4.37.0 audit | **`[0, 100M)` = `0` OPEN**, **`[0, 200M)` = `0` OPEN (`2 → 0`, 100.0000000 %!)**, **`[0, 500M)` = `41` OPEN (`66 → 41`, `-37.9 %`)**, **`[0, 1B)` = `123` OPEN (`197 → 123`, `-37.6 %`, `99.9999877 %`)** (`v1.1.0` closed **`74 / 197` (`37.56 %`)**: `ctl: 48`, `iterate_classes: 10`, `typed: 6`, `lambdai: 5`, `bw: 4`, `relay: 1`) | **`1,691.8 s`** default deep (`1,044.8 s` `--fast` closing `60 / 197` → `137`) + **`64 / 64`** Lean certs verified live (`EXIT=0`) | **First `0`-open closure of `[0, 200M)`!** **`306.7×` fewer open** than `NuevoLambda` rev6 (`37,722`); **0 per-LID hacks** |
| **`limb census 0 100000000 --scan`** / **`limb prove --census 100000000`** | Scan: `77.42 M LID/s`; Prove: `1,356,465` proved (`5.23 M LID/s`) | **`1.292 s`** scan / **`19.10 s`** prove | Exact parity with `[0, 100M)` `0`-open closure |
| **1B Lean 4.37.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.37.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **44 / 44** `.lean` files (`15` root + `29` `Theory/*`), **283 / 283** theorems | **0 warnings** | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

## 3. Standalone `crates/limb-blind` (`v0.9.0`) Acceleration (`examples/bench_blind.rs`)

Pure-β bit-for-bit parity verified against `limb_eval::Engine::normalize_tree` on every benchmark workload (`cargo run --release --manifest-path crates/limb-blind/Cargo.toml --example bench_blind`):

| Workload | Exact Result | Pure-β `limb-eval` | `limb-eval` β-Steps | `BlindSession` (`limb-blind`) | Speedup |
|---|---:|---:|---:|---:|---:|
| `$fib(T=20)` | `6765` | `1.24 ms` | `65,776` | `0.19 ms` | **`6.41×`** |
| `$fib(T=24)` | `46368` | `7.54 ms` | `450,270` | `0.26 ms` | **`28.46×`** |
| `$fib(T=28)` | `317811` | `46.66 ms` | `3,085,514` | `1.52 ms` | **`30.55×`** |
| `$fib(T=30)` | `832040` | `100.74 ms` | `8,077,764` | `3.73 ms` | **`26.99×`** |
| `$counter(T=500)` | `500` | `32.53 ms` | `4,501,513` | `0.18 ms` | **`172.43×`** |
| `$mul(50, 50)` | `2500` | `0.21 ms` | `5,365` | `0.05 ms` | **`4.05×`** |
| `peid: add(mul(50,50), 123)` | `2623` | `0.11 ms` | `5,380` | `0.04 ms` | **`2.56×`** |

### Automated Verification Gates (`fast_check.ps1` + `audit_all_lean.ps1` + Standalone Clone)

- **Rust release test suite:** **`239 / 239` workspace tests** (`+ 1` ignored exhaustive 41b bench) + **`5 / 5` `limb-blind` parity tests** = **`244 / 244` passed** (including `wave1_v110_lean`, `wave2_lambdai_lean`, `wave3_ctl_relay_lean`, `wave4_perf_exchange`, `review_regressions`, `size_rank`, `omega_v08_verify`, `norm_gfp_v08`, `towers2_lean`, `tag_i_sat_lean`, `frontier_lean` asserting **`0` open in `[0, 100M)`** with live Lean audit, `indexed_marks_lean`, `ind_counter_unit`, `fuzz_invariants`, `fuzz_workspace`, `counter_ir`, `tree_blc_lean`, `speed_parity`, `verify_fast_lean`, `closure_lean`, `schemes_memory_lean`, `lean_roundtrip`, `ait_verify`, `golf_links_lean`, `lambda_boxchar`, and `limb-blind::parity`).
- **Python test suites:** **`35 / 35` passed** in `0.63 s` (`test_differential`, `test_py_api`, `test_py_ait_golf` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** + standalone **`limb-blind`** compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py` + `limb-blind`; root `Cargo.lock` retains its exact 5 direct external core dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`, zero `blind-*`/`serde`); every `.rs`, `.py`, `.lean`, `.ps1` file strictly **`< 1,000` physical lines**. See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) for documented structural walls (`Ω_λ` `129/1024` and root-workspace optional `blind-*`).
