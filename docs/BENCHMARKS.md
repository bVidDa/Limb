# Benchmarks & Performance Targets

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda` & External Evaluators)

Reference measurements from `NuevoLambda` on the `strong-reduction-tests` corpus (`1,197` BLC cases, revision `4ee66cb5`):

| Evaluator / Mode | Beta Exact | Total Time | Logical β-Contractions | Notes |
|---|---:|---:|---:|---|
| `NuevoLambda` `auto` (direct tree) | 1,197 / 1,197 | 17.76 ms | 271,895,000,490,864,801 | Machine + Need |
| `NuevoLambda` `lid` (BLC -> LID -> BLC) | 1,197 / 1,197 | 1,046 ms | 271,895,000,490,864,801 | Codec dominated (848 ms decode) |
| `Blam` (external baseline) | 1,182 / 1,197 | ~38.4 ms | — | 15 timeouts/failures |
| `AIT` / `HOAS` / `Optiscope` | < 1,197 | > 50 ms | — | External reference runs |

### Golden Census & Symbolic Targets (`NuevoLambda`)

- `count_range(0, 100_000, max_steps=256, max_nodes=4096)` = `(normal=99332, steps=515, nodes=0, cycle=153)`
- `normalize_dag(1_351_113)`: `steps = 113_299_034`, `nodes = 1_463_011_221`, `terms = 296`
- `normalize_compact(90_432_969)`: `nodes.bit_length() = 34_290`, `height = 142_717`, `rules = 162`
- `analyze_symbolic(49_893_849)`: `N(2^(2^50331648))`, `mod 7 == 2`

## 2. Measured `limb v0.2.0` Results (4-Wave Upgrade)

| Workload / Mode | Exact Pass / Coverage | Measured Time | vs `v0.1.0` / Footprint |
|---|---:|---:|---|
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** | **15.15 ms** median (**14.56 ms** min) | `271,895,000,490,864,801` logical β |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `codec` roundtrip | **1,197 / 1,197** | encode **`164.43 ms`** / decode **`837.74 ms`** | Faster than `v0.1.0` (`173.32 / 860.49 ms`) |
| `strong-reduction-tests` (`tests_eal`, 532 cases) — `auto` (direct tree) | **532 / 532** | **0.16 ms** median (**0.14 ms** min) | `3,390` logical β |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.101 s** | **98.80 M LID/s** (up from `90.63 M LID/s`) |
| `limb prove --census 1_000_000` (461 tables + parallel `Queue`) | **9,099 / 9,099** (`0` unproved) | **0.036 s** | **22.9× faster** than `v0.1.0` (`0.824 s`) |
| `limb prove --census 10_000_000` (`certs` + `links` + `routes` + `signs`) | **114,190 / 114,193** (`99.997 %`, `3` hard LIDs) | **1.234 s** synthesis | **>150× faster** than `v0.1.0` (>3 min timeout) |
| **Lean 4.36.0** live verification on `[0, 10_000_000)` (`limb_verify.exe`) | `90,068` certs + `24,038` links + `84` routes (`42 H, 42 R`) | **`2.312 s` total** (`2.236 + 0.045 + 0.031 s`) | 100 % streaming kernel-checked, `0` failures |
| `limb classes build --limit 1_000_000` (`NL-classes-1`, self-audited) | `172,495` pos classes, `2,854` neg comp, `6,244` links, `1` late | **0.087 s** (build + audit) | SHA-256 verified, Python `mmap` `ClassIndex` exact |
| `limb classes audit` on `[0, 1_000_000)` (`Machine::unshared` + `meet::follow`) | `990,902` pos + `9,098` neg (`0` discrepancies) | **0.034 s** | Independent streaming 4 MiB verification |
| `limb-index::InverseIndex::new(0, 1_000_000)` + 1M `minimum()` | `1,636,606` edges (`299,419` distinct, `855` big) | **35.46 ms** build / **78.52 ms** 1M lookups | **25.0 MiB** storage (`162,150` hits) |
| `limb-index::best_expansions(0..20_000)` (DP, no forward sweep) | **636 / 20,000** strictly smaller (100% exact) | **6.18 ms** | Exact parity vs `InverseIndex::minimum` |
| **Lean 4.36.0** engine-theory suite (`lean/Theory/`, 14 modules) | **14 / 14** modules, **61** theorems axiom-audited | **7.30 s** | `0 sorry`, `0` warnings, standard axioms only |

> Note on the 3 open LIDs in `[0, 10_000_000)` (`4_412_025`, `5_877_801`, `6_988_689`): these are the known deep structural cases in `[0, 10M)` requiring custom inductive proofs beyond automated marking tables and linear `H`/`R` routes; `7_349_841` is resolved automatically.

### Automated Verification Gates (`fast_check.ps1` + `verify_lean.ps1 -Theory`)

- **Rust release test suite:** `92 / 92` passed (`limb-codec`: 14, `limb-arith`: 6, `limb-eval`: 42, `limb-prove`: 13 unit + 1 live Lean roundtrip, `limb-index`: 16).
- **Python test suites:** `21 / 21` passed in `0.111 s` (`test_differential`, `test_py_api` covering 34 native symbols, `test_expr` incl. pure-Python fallback & giant binder `10**40`, `test_classes` incl. `NL-rigid-1` overlay & tamper checks).
- **Portability & Hygiene:** All 5 pure core crates compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py`; every source file strictly `< 1,000 LOC`.
