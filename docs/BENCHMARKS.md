# Benchmarks & Performance Targets

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda` & External Evaluators)

Reference measurements from `NuevoLambda` on the `strong-reduction-tests` corpus (`1,197` BLC cases, revision `4ee66cb5`) and large censuses:

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `NuevoLambda` `lid` (BLC -> LID -> BLC) | 1,197 / 1,197 | 1,046 ms | Codec dominated (848 ms decode) |
| `NuevoLambda` 500M sweep + Rust planner (`AVANCE_1000M.md`) | `[500M, 1000M)` | `26.31 s` sweep + `368.50 s` planner | Before Lean verification & route search |
| `Blam` (external baseline) | 1,182 / 1,197 | ~38.4 ms | 15 timeouts/failures |

## 2. Measured `limb v0.3.0` Results (500M-Scale Streaming Census & Closure)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **`limb prove --census 100_000_000 --dir`** (streaming `TriSigns` + 461 tables + tiered `first_compact`) | **`1,357,319`** certs/links/routes + `1,701` late pos (`805` open = **`99.941 %`** of exceptions closed on pass 1) | **`32.75 s`** | Constant O(chunk) RAM, resumable `census.json` SHA-256 |
| **Parallel Lean 4.36.0 on `[0, 100_000_000)`** (`verify_lean_parallel.ps1 -Workers 8`) | `1,013,361` certs (21 chunks) + `338,226` links (7 chunks) + `5,732` routes (1 chunk) | **`14.36 s` total** (`12.01 + 0.90 + 1.27 s`) | **100 % kernel-checked** in 14.4 s; **47.1 s total** from 0 to 100M verified! |
| **`limb prove --schemes`** on 100M `open.txt` (805 LIDs) + `limb_verify schemes` | **`69 / 805`** additional divergences closed & Lean-verified | **`0.096 s`** | `limb_verify memory` also verified `69` entries in `0.538 s` |
| **`limb classes forest` (`OMIT`)** on `[0, 100_000_000)` | `229,419` neg components, `762` open components, **`21` open LIDs closed** | **`1.942 s`** | Full 100M open-aware forest without waiting for 0 open |
| **`limb prove --census 10_000_000 --dir --deep`** (`FullStrategies`) + parallel Lean | `114,191` proofs (`89,824` certs + `24,282` links + `85` routes), **`unproved = 2`** (down from 3!) | **`1.383 s`** prove + **`1.15 s`** parallel Lean | `0.94 s` certs + `0.15 s` links + `0.06 s` routes |
| `limb classes forest` (`OMIT`) + `bridges` on `[0, 10_000_000)` | `25,600` neg components, `2` open, `114,151` anchors scanned | **`0.128 s`** forest / **`0.085 s`** bridges | Zero false positives; verified by `meet::follow` |
| `limb prove --census 1_000_000` (461 tables + parallel `Queue`) | **9,099 / 9,099** (`0` unproved) | **0.036 s** | **22.9× faster** than `v0.1.0` (`0.824 s`) |
| `limb classes build --limit 1_000_000` (`NL-classes-1`, self-audited) | `172,495` pos classes, `2,854` neg comp, `6,244` links, `1` late | **0.087 s** build / **0.034 s** audit | Independent `Machine::unshared` + `meet::follow` + SHA-256 |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.101 s** | **98.80 M LID/s** |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** | **15.15 ms** median (**14.56 ms** min) | `271,895,000,490,864,801` logical β; codec `164.4 / 837.7 ms` |
| `strong-reduction-tests` (`tests_eal`, 532 cases) — `auto` | **532 / 532** | **0.16 ms** median (**0.14 ms** min) | `3,390` logical β |
| `limb-index::InverseIndex::new(0, 1_000_000)` + 1M `minimum()` | `1,636,606` edges (`299,419` distinct, `25.0 MiB`) | **35.46 ms** build / **78.52 ms** lookups | `extract::best_expansions [0, 20k)`: `6.18 ms` |
| **Lean 4.36.0** engine-theory suite (`lean/Theory/`, 14 modules) | **14 / 14** modules, **61** theorems axiom-audited | **~7–14 s** | `0 sorry`, `0` warnings, standard axioms only |

### Projected `[0, 500M)` Scaling (Anchored to Measured `[0, 100M)`)
- Streaming proving (`limb prove --census 500000000 --dir`): **~2.7 min** (vs `368.5 s` / `6.1 min` in `NuevoLambda`'s planner alone).
- Parallel Lean 4.36.0 verification (`verify_lean_parallel.ps1 -Workers 8`): **~1.2 min** (all `certs` + `links` + `routes` kernel-checked).
- Total end-to-end 500M certified pipeline: **< 4 minutes** in constant O(chunk) RAM with full checkpoint/resume support.

### Automated Verification Gates (`fast_check.ps1` + `verify_lean.ps1 -Theory`)

- **Rust release test suite:** `103 / 103` passed (`limb-codec`: 14, `limb-arith`: 6, `limb-eval`: 42, `limb-index`: 21, `limb-prove`: 17 unit + 3 live Lean integration tests covering `certs`, `links`, `routes`, `schemes`, `memory`).
- **Python test suites:** `27 / 27` passed in `0.128 s` (`test_differential`, `test_py_api` covering 36 native symbols, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All 5 pure core crates compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace + `limb-py`; every source file strictly `< 1,000 LOC`.
