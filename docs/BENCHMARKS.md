# Benchmarks & Performance Targets (`v0.9.0`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.37.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v0.9.0` Results (`0`-Open `BLC 4..=41` & `4..=42`, `BBλ(41)`/`BBλ(42)`, `Ω_λ > 515/4096` [12-Bit Lower], `2` Open in `200M`, `197` Open in `1B`, `limb-blind` Bridge)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb ait census 4 41 --certs`** + `limb_verify.exe blc` | **`526,039,969`** closed (`524,227,429` normal, `1,812,540` div, **`0` open**); **`1,812,540 / 1,812,540`** `BlcVerify.lean` certs verified live; **`BBλ(41) > 2^(2^134)`** (`N(3^(3^85))`) | **`~48 s`** census + **`~25 s`** Lean | **First `0`-open Lean-verified closure of BLC `4..=41` (`526.0M` terms)** & **`BBλ(41)`** (`184+ → 0` vs `a9lim/blam`) |
| **`limb ait census 4 42 --certs`** + `limb_verify.exe blc` | **`978,614,437`** closed (`975,085,570` normal, `3,528,867` div, **`0` open**); **`3,528,867 / 3,528,867`** `BlcVerify.lean` certs verified live; **`BBλ(42) > 2^^^17`** (`L(1, F F F)`) | **`220.44 s`** census (`--certs`) + Lean verified live | **First `0`-open Lean-verified closure of BLC `4..=42` (`978.6M` terms)** & **`BBλ(42)`** (down `12 → 0`) |
| **`limb ait omega --max-bits 42`** + 4-module `OmegaVerify` (exact `Q0.128`, 0 floats) | `42b` (`open=0`): **`[0.12573846597, 0.12597943533]`** (width **`0.000240969`**, **12.9 % tighter** than `v0.7.0`); `lower_42 = 0.0010000000110000011..._2 > 515/4096` (**12-bit lower bound crossed!**) & `> 65923/524288` (19-bit) | Exact `Q0.128` fixed-point + `52` kernel theorems | `omega_norm` v3 + `R_v7` (`136` `Trap.Safe` rows) kernel-certified in `OmegaCore`/`OmegaNormVerify`/`OmegaDivVerify`/`OmegaVerify` |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` + live Lean 4.36.0 audit | **`[0, 100M)` = `0` OPEN (`100.0000000 %`)**, **`[0, 200M)` = `2` OPEN (`99.9999990 %`, `-89.5 %`: `181875897`, `192451257`)**, **`[0, 500M)` = `66` OPEN (`99.9999868 %`, `-58.2 %`)**, **`[0, 1B)` = `197` OPEN (`99.9999803 %`, `-57.6 %`)** (`v0.8.0` closed **`268 / 465` (`57.63 %`)**: `106` `IndexedMarks` + `66` `EagerSmartDemand`/`demand` + `51` `Trap.Safe` + `37` `Towers2` + `7` `CounterMarks` + `1` `Intersections`) | `1434.42 s` full 1B deep closure + **`202 / 202`** Lean certs verified live (`EXIT=0`) | **Under `200` open in the entire First Billion!** **`191.5×` fewer open** than `NuevoLambda` rev6 (`37,722`); **0 per-LID hacks** |
| **`limb prove --census 100_000_000 --dir`** + parallel Lean (`12` workers) | `1,356,465` certs/links/routes + `1,701` late pos | **`11.89 s`** prove + **`3.77 s`** Lean (**`15.67 s` total**) | **2.89× faster Rust proving** than `v0.4.0`; **`0.506 s`** on `[0, 10M)` |
| **1B Lean 4.36.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.37.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **37 / 37** `.lean` files (`14` root + `23` `Theory/*`), **219 / 219** theorems (`106` root + `113` theory) | **34.82 s** | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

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

### Automated Verification Gates (`fast_check.ps1` + `audit_all_lean.ps1` + Cross-Repo `Plim`)

- **Rust release test suite:** **`218 / 218` workspace tests** (`+ 1` ignored exhaustive 41b bench) + **`5 / 5` `limb-blind` parity tests** = **`223 / 223` passed** (including `review_regressions`, `size_rank`, `omega_v08_verify`, `norm_gfp_v08`, `towers2_lean`, `tag_i_sat_lean`, `frontier_lean` asserting **`0` open in `[0, 100M)`** with live Lean audit, `indexed_marks_lean`, `ind_counter_unit`, `fuzz_invariants`, `fuzz_workspace`, `counter_ir`, `tree_blc_lean`, `speed_parity`, `verify_fast_lean`, `closure_lean`, `schemes_memory_lean`, `lean_roundtrip`, `ait_verify`, `golf_links_lean`, `lambda_boxchar`, and `limb-blind::parity`).
- **Python test suites:** **`35 / 35` passed** in `0.633 s` (`test_differential`, `test_py_api`, `test_py_v05` covering **68** native symbols at `v0.9.0`, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Cross-repo compatibility (`Plim v0.3.0`):** **`116 / 116` tests passed** against `Limb v0.9.0` with zero modifications.
- **Portability & Hygiene:** All **6 pure core crates** + standalone **`limb-blind`** compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py` + `limb-blind`; root `Cargo.lock` retains its exact 5 direct external core dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`, zero `blind-*`/`serde`); every `.rs`, `.py`, `.lean`, `.ps1` file strictly **`< 1,000` physical lines**. See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) for documented structural walls (`Ω_λ` `129/1024` and root-workspace optional `blind-*`).
