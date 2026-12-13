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

## 2. Measured `limb v0.1.0` Results (Phase 2)

Measured via `cargo run --release -p limb-eval --example bench_strong`:

| Workload / Mode | Exact Pass | Measured Time | Logical β-Contractions / Throughput |
|---|---:|---:|---|
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** | **14.61 ms** median (14.47 ms min) | `271,895,000,490,864,801` |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `codec` roundtrip | **1,197 / 1,197** | encode `173.32 ms` / decode `860.49 ms` | 100% bit-exact LID <-> BLC |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `lid` (via BigUint) | **1,197 / 1,197** | `1,058.61 ms` | `271,895,000,490,864,801` |
| `strong-reduction-tests` (`tests_eal`, 532 cases) — `auto` (direct tree) | **532 / 532** | **0.15 ms** median (0.14 ms min) | `3,390` |
| `strong-reduction-tests` (`tests_eal`, 532 cases) — `lid` (via BigUint) | **532 / 532** | `2.12 ms` | `3,390` |
| `batch::counts(0, 100_000, 256, 4096)` (Parallel) | `[99332, 515, 0, 153]` | **0.003 s** | **29.85 M LID/s** |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.110 s** | **90.63 M LID/s** |

### Golden Verification Summary (All Automated in `cargo test --release --workspace`)

- **Rust release test suite:** `61 / 61` passed in `0.22 s` (`limb-codec`: 14, `limb-arith`: 6, `limb-eval`: 41).
- **Differential parity vs `python/limb/oracle.py`:** `2,048 / 2,048` ranks verified (BLC decode, LID roundtrip, 1-step normal-order β, `2,043` exact normal forms + step counts).
- **Portability:** `limb-codec`, `limb-arith`, and `limb-eval` all pass `cargo check --workspace --lib --target wasm32-unknown-unknown`.
- **Golden witnesses verified:**
  - `normalize_dag(1_351_113)` = `(steps=113_299_034, nodes=1_463_011_221, terms=296)`
  - `normalize_compact(90_432_969)` = `(nodes.bits=34_290, steps.bits=34_285, height=142_717)`
  - `symbolic(49_893_849)` = `N(2^(2^50331648))`, `mod 7 == 2`
  - `limb_arith::catalog()` = `2,705` disjoint rules covering `413,469 / 1,000,000` closed ranks in 1 step.
