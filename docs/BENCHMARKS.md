# Benchmarks & Performance Targets (`v1.2.1-rc1`)

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.37.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b; `184+` open by 41b) | 138.82 ms / 448 ms | `blam` 41-bit `Ω_λ` upper bound: `0.12598526` |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v1.2.1-rc1` Results (`BLC 44` `1` Open [`273275001`], `BLC 45` `61 → 16` [`45/45` Lean], `BLC 46` `162 → 35` [`127/127` Lean], `[0, 1B)` `69` Open [`128/128` Lean, `8.78 s` `--fast`], `73/73` Lean Modules)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb prove --blc-file frontier44.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 44`** (`1,573,331,752` terms): closed **`12 / 13`** previously open (**`13 / 14`** CSV rows: `BWM:7, BHR:2, BExp:1, BIP:1, BIx:1, BTM:1`) → **`1` open (`273275001`, `99.99999994 %`)** | **`21.93 s`** prove + **`7.19 s`** Lean (`13 / 13`, `EXIT=0`) | Regression-free **`1` open** on `BLC 44`; **100% live Lean 4.37.0 verified** (see [`docs/HOLDOUT_44.md`](HOLDOUT_44.md)) |
| **`limb prove --blc-file open45.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 45`** frontier (`61` open): closed **`45 / 61` (`73.8 %`)** (`12` norm + `33` div) → **`16` open**; **`45 / 45` (`100 %`)** verified live (`BEndo:12, BC:5, BKP:5, B:5, BPT:4, BHR:4, BIx:4, BCL(S1):1, BCL(S4D):1, BCL(S4E):1, BBL:1, BCTL:1, BLI:1`) | **`73.58 s`** prove + **`0.66 s`** Lean (`45 / 45`, `EXIT=0`) | **`20 → 16` open** vs `v1.2.0` (`+4` closed via `BKP` + `BCL S4D/S4E`, **100% live Lean cert coverage**) |
| **`limb prove --blc-file open46.csv --deep`** + `limb_verify.exe blc --jobs 8` | **`BLC 46`** frontier (`162` open): closed **`127 / 162` (`78.4 %`)** (`49` norm + `78` div) → **`35` open**; **`127 / 127` (`100 %`)** verified live (`BEndo:48, BIx:17, B:10, BC:8, BPT:8, BCTL:5, BP:4, BKP:4, BCL(S1):3, BCL(S2):3, BW:3, BI:3, BInd:3, BEta:2, BHR:2, BCL(S4C):1, BBL:1, BDem:1, BLI:1`) | **`267.86 s`** prove + **`31.10 s`** Lean (`127 / 127`, `EXIT=0`) | **`48 → 35` open** vs `v1.2.0` (`+13` closed via `PreTrap v2`, `PeelGfp-256`, `EndoClasses v4`, `BEta`, `BKP`, `BCL S4C`; **100% live Lean**) |
| **1B automated frontier closure (`limb close`)** across `[0, 1B)` (`197` LIDs) + live Lean 4.37.0 audit | **`[0, 100M)` = `0` OPEN**, **`[0, 200M)` = `0` OPEN**, **`[0, 500M)` = `23` OPEN**, **`[0, 1B)` = `69` OPEN (`77 → 69`, `99.9999931 %`)**; closed **`128 / 197` (`64.97 %`)**: `ctl:48, endo_fast:12, ctl_ext:11, hr:9, typed:6, endo_deep:6, lambdai:5, bl:5, pt:5, bw:4, wm:3, ip:3, bix:3, cl:2, bkp:2, exp:2, tm:1, relay:1` | **`274.97 s`** default + **`8.14 s`** Lean (**`128 / 128`**, `EXIT=0`); **`8.78 s`** `--fast` (closing **`81 / 197 → 116`**, **`81 / 81`** Lean in `0.20 s`) | **100% Lean-verified** (`0` uncertified closures); `+8` net new 1B closures vs `v1.2.0` (`PreTrap v2`, `PeelGfp-256`, `BKP`); **`546.7×` fewer open** than `NuevoLambda` rev6 (`37,722`) |
| **`limb ait census 4 43 --certs`** + `limb_verify.exe blc --jobs 8` | **`1,819,529,156`** closed (`1,812,839,229` normal, `6,689,927` div, **`0` open**; exact **`BBλ(43) = (M+56)·2^(M-1)-24 > 2^^^^4`** [`EB_pre(1)`]) | **`511.8 s`** census (`1,987.6 MB` peak RSS) + **`24.9 s`** Lean (`268.5k certs/s`) | Preserved `0`-open Lean-verified closure of `BLC 4..=43` (`v1.1.0`) |
| **`limb ait omega --max-bits 43`** + 4-module `OmegaVerify` (exact `Q0.128`, 0 floats) | `43b` (`open=0`): **`[0.12574552601, 0.12597933423]`** (width **`2.33808e-4`**, `certified_binary = 0.001000000` [9 bits]); `lower_43 > 515/4096` (`12`-bit) & `> 65923/524288` (`19`-bit) | **`534.5 s`** exact `Q0.128` census + tail certification | Exact `Q0.128`, `0` open at `43b` |
| **`limb census 0 100000000 --scan`** / **`limb prove --census 100000000`** | Scan: `77.42 M LID/s`; Prove: `1,356,465` proved (`5.23 M LID/s`) | **`1.292 s`** scan / **`19.10 s`** prove | Exact parity with `[0, 100M)` `0`-open closure |
| **1B Lean 4.37.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, 12 workers) | **`11,284,254 / 11,284,254`** | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0`, **0 hangs** |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273`, 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Verified live by `Links.lean` + 60-family η-free fuzzer |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **100 % Lean 4.37.0 Full Audit (`scripts/audit_all_lean.ps1`)** | **73 / 73** `.lean` files (`16` root + `57` `Theory/*`), **365 / 365** theorems (`118` root + `247` theory) | **`30.7 s`** parallel DAG (`0` warnings) | `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]`; `33` BLC tags |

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

- **Rust test suite (`scripts/fast_check.ps1`, `LIMB_REQUIRE_LEAN=1`):** **`295 / 295` workspace tests** (`+ 4` ignored heavy benchmarks) + **`5 / 5` `limb-blind` parity tests** = **`300 / 300` passed** (including new `v121_pretrap_peel`, `v121_endo_eta`, `v121_param_s4`, plus all `v12_rc3_*`, `v12_rc2_*`, `v12_*`, and `v1.1.0` suites).
- **Python test suites:** **`35 / 35` passed** in `0.58 s` (`test_differential`, `test_py_api`, `test_py_ait_golf` covering **68** native symbols, `test_fuzz_differential` across 334 random terms vs `oracle.py`, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** + standalone **`limb-blind`** compile cleanly on `wasm32-unknown-unknown` with `0` warnings and `0` floats; `clippy -D warnings` clean across workspace + `limb-py` + `limb-blind`; root `Cargo.lock` retains its exact `18` packages (`5` direct external core deps: `num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`); every `.rs`, `.py`, `.lean`, `.ps1` file strictly **`< 1,000` physical lines**. See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) for documented structural walls.
