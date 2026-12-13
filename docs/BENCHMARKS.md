# Benchmarks & Performance Targets

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`).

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

## 2. Measured `limb v0.1.0` Results (Phases 2–4)

Measured via `bench_strong`, `emit_certs` + Lean 4.36.0 `limb_verify.exe`, and `bench_index`:

| Workload / Mode | Exact Pass / Coverage | Measured Time | Throughput / Footprint |
|---|---:|---:|---|
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** | **14.61 ms** median (14.47 ms min) | `271,895,000,490,864,801` logical β |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `codec` roundtrip | **1,197 / 1,197** | encode `173.32 ms` / decode `860.49 ms` | 100% bit-exact LID <-> BLC |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `lid` (via BigUint) | **1,197 / 1,197** | `1,058.61 ms` | `271,895,000,490,864,801` logical β |
| `strong-reduction-tests` (`tests_eal`, 532 cases) — `auto` (direct tree) | **532 / 532** | **0.15 ms** median (0.14 ms min) | `3,390` logical β |
| `batch::counts(0, 100_000, 256, 4096)` (Parallel) | `[99332, 515, 0, 153]` | **0.003 s** | **29.85 M LID/s** |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.110 s** | **90.63 M LID/s** |
| `limb-prove` + **Lean 4.36.0** `[0, 100_000)` exceptions | **668 / 668** (`0` unproved) + 64 `N` | **0.034 s** synthesis | 100% machine-checked by `limb_verify.exe` |
| `limb-prove` + **Lean 4.36.0** `[0, 1_000_000)` exceptions | **9,099 / 9,099** (`9,098 C + 1 N`, `0` unproved) | **0.824 s** synthesis | 100% machine-checked by `limb_verify.exe` |
| `limb-index::InverseIndex::new(0, 1_000_000)` + 1M `minimum()` | `1,636,606` edges (`299,419` distinct, `855` big) | **37.07 ms** build / **83.33 ms** 1M lookups | **25.0 MiB** storage (`162,150` hits) |
| `limb-index::best_expansions(0..20_000)` (DP, no forward sweep) | **636 / 20,000** strictly smaller (100% exact) | **6.36 ms** | Exact parity vs `InverseIndex::minimum` |

### Golden Verification Summary (All Automated in `fast_check.ps1` + `verify_lean.ps1`)

- **Rust release test suite:** `72 / 72` passed in `0.28 s` (`limb-codec`: 14, `limb-arith`: 6, `limb-eval`: 42, `limb-prove`: 5, `limb-index`: 5).
- **Differential parity vs `python/limb/oracle.py`:** `2,048 / 2,048` ranks verified (BLC decode, LID roundtrip, 1-step normal-order β, `2,043` exact normal forms + step counts).
- **Portability:** All 5 core crates (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`) pass `cargo check --workspace --lib --target wasm32-unknown-unknown`.
- **Lean 4.36.0 formal verification:** `lean/{Trap,Confluence,Verify,Audit}.lean` compile cleanly with zero Mathlib dependencies and verify all `9,098` divergence + `65` normal certificates in `[0, 1_000_000)`.
- **Golden witnesses verified:**
  - `normalize_dag(1_351_113)` = `(steps=113_299_034, nodes=1_463_011_221, terms=296)`
  - `normalize_compact(90_432_969)` = `(nodes.bits=34_290, steps.bits=34_285, height=142_717)`
  - `symbolic(49_893_849)` = `N(2^(2^50331648))`, `mod 7 == 2`
  - `limb_arith::catalog()` = `2,705` disjoint rules covering `413,469 / 1,000,000` closed ranks in 1 step.
