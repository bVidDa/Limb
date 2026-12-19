# Benchmarks & Performance Targets (`v1.2.0-rc1`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.37.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v1.2.0-rc1` Results (`BLC 44` `1` Open [`273275001`], `BLC 45` `61 → 31`, `BLC 46` `162 → 73`, `[0, 1B)` `101` Open [`24.4×` Faster, `96/96` Lean-Verified], `59/59` Lean Modules)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb prove --blc-file frontier44.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 44`** (`1,573,331,752` terms): closed **`12 / 13`** previously open (**`13 / 14`** CSV rows: `BWM:7 [DC/FC×2/RB/RS/TL/UP], BHR:2, BIP:1, BTM:1, BExp:1, BIx:1`) → **`1` open (`273275001`, `99.99999994 %`)** | **`17.23 s`** prove + **`7.22 s`** Lean (`13 / 13`, `EXIT=0`) | **`13 → 1` open** on `BLC 44`; **100% live Lean 4.37.0 verified** across all 6 new `BlcVerifyExt.lean` tags |
| **`limb prove --blc-file open45.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 45`** frontier (`61` open): closed **`30 / 61` (`49.2 %`)** (`12` norm + `18` div) → **`31` open**; **`28 / 28`** emitted certs (`BEndo:10, BC:5, BIx:4, BHR:4, B:4, BLI:1`) verified live | **`29.85 s`** prove + **`0.62 s`** Lean (`28 / 28`, `EXIT=0`) | **`61 → 31` open** on `BLC 45` |
| **`limb prove --blc-file open46.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 46`** frontier (`162` open): closed **`89 / 162` (`54.9 %`)** (`47` norm + `42` div) → **`73` open**; **`73 / 73`** emitted certs (`BEndo:31, BIx:15, BC:9, B:7, BP:4, BInd:3, BHR:2, BW:1, BLI:1`) verified live | **`141.89 s`** prove + **`28.66 s`** Lean (`73 / 73`, `EXIT=0`) | **`162 → 73` open** on `BLC 46` |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` (`197` LIDs) + live Lean 4.37.0 audit | **`[0, 100M)` = `0` OPEN**, **`[0, 200M)` = `0` OPEN**, **`[0, 500M)` = `32` OPEN (`41 → 32`)**, **`[0, 1B)` = `101` OPEN (`123 → 101`, `99.9999899 %`)**; closed **`96 / 197` (`48.73 %`)**: `ctl:48, endo_fast:10, hr:9, typed:6, lambdai:5, bw:4, wm:3, ip:3, endo_deep:3, exp:2, tm:1, relay:1, indexed_marks:1` | **`69.44 s`** default (**`24.36×`** faster than `v1.1.0`'s `1,691.8 s`) / **`58.33 s`** `--fast` (`17.91×` faster, closing `70 / 197 → 127`) + **`96 / 96` (`100 %`)** Lean verified (`EXIT=0`) | **Zero uncertified closures** (all 13 `BEndo` + 2 `BExp` + 81 div verified live in Lean 4.37.0); **`373.5×` fewer open** than `NuevoLambda` rev6 (`37,722`) |
| **`limb ait census 4 43 --certs`** + `limb_verify.exe blc --jobs 8` | **`1,819,529,156`** closed (`1,812,839,229` normal, `6,689,927` div, **`0` open**; exact **`BBλ(43) = (M+56)·2^(M-1)-24 > 2^^^^4`** [`EB_pre(1)`]) | **`511.8 s`** census (`1,987.6 MB` peak RSS) + **`24.9 s`** Lean (`268.5k certs/s`) | Preserved `0`-open Lean-verified closure of `BLC 4..=43` (`v1.1.0`) |
| **`limb ait omega --max-bits 43`** + 4-module `OmegaVerify` (exact `Q0.128`, 0 floats) | `43b` (`open=0`): **`[0.12574552601, 0.12597933423]`** (width **`2.33808e-4`**, `certified_binary = 0.001000000` [9 bits]); `lower_43 > 515/4096` (`12`-bit) & `> 65923/524288` (`19`-bit) | **`534.5 s`** exact `Q0.128` census + tail certification | Exact `Q0.128`, `0` open at `43b` |
| **`limb census 0 100000000 --scan`** / **`limb prove --census 100000000`** | Scan: `77.42 M LID/s`; Prove: `1,356,465` proved (`5.23 M LID/s`) | **`1.292 s`** scan / **`19.10 s`** prove | Exact parity with `[0, 100M)` `0`-open closure |
| **1B Lean 4.37.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.37.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **59 / 59** `.lean` files (`16` root + `43` `Theory/*`), **318 / 318** theorems | **`29.3 s`** parallel DAG (`0` warnings) | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]` |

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

- **Rust test suite (`scripts/fast_check.ps1`, `LIMB_REQUIRE_LEAN=1`):** **`259 / 259` workspace tests** (`+ 4` ignored heavy benchmarks) + **`5 / 5` `limb-blind` parity tests** = **`264 / 264` passed** (including new `v12_tau_pump`, `v12_hole_return`, `v12_word_machines`, `v12_endo_exp`, `v12_perf_regression`, plus all v1.1.0 suites).
- **Python test suites:** **`35 / 35` passed** in `0.57 s` (`test_differential`, `test_py_api`, `test_py_ait_golf` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** + standalone **`limb-blind`** compile cleanly on `wasm32-unknown-unknown` with `0` warnings and `0` floats; `clippy -D warnings` clean across workspace + `limb-py` + `limb-blind`; root `Cargo.lock` retains its exact `18` packages (`5` direct external core deps: `num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`); every `.rs`, `.py`, `.lean`, `.ps1` file strictly **`< 1,000` physical lines**. See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) for documented structural walls.
