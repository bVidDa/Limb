# Benchmarks & Performance Targets

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`).

## 1. Reference Baselines (`NuevoLambda` & External Evaluators)

Reference measurements from `NuevoLambda` on the `strong-reduction-tests` corpus (`1,197` BLC cases, revision `4ee66cb5`):

| Evaluator / Mode | Beta Exact | Total Time | Logical β-Contractions | Notes |
|---|---:|---:|---:|---|
| `NuevoLambda` `auto` (direct tree) | 1,197 / 1,197 | 17.76 ms | 271,895,000,490,864,801 | Machine + Need + Dag |
| `NuevoLambda` `lid` (BLC -> LID -> BLC) | 1,197 / 1,197 | 1,046 ms | 271,895,000,490,864,801 | Codec dominated (848 ms decode) |
| `Blam` (external baseline) | 1,182 / 1,197 | ~38.4 ms | — | 15 timeouts/failures |
| `AIT` / `HOAS` / `Optiscope` | < 1,197 | > 50 ms | — | External reference runs |

### Golden Census & Symbolic Targets (`NuevoLambda`)

- `count_range(0, 100_000, max_steps=256, max_nodes=4096)` = `(normal=99332, steps=515, nodes=0, cycle=153)`
- `normalize_dag(1_351_113)`: `steps = 113_299_034`, `nodes = 1_463_011_221`, `terms = 296`
- `normalize_compact(90_432_969)`: `nodes.bit_length() = 34_290`, `height = 142_717`, `rules = 162`
- `analyze_symbolic(49_893_849)`: `N(2^(2^50331648))`, `mod 7 == 2`

## 2. Measured `limb` Results

*(Populated at the end of Phase 2 after running `bench_strong` and `cargo test --release`.)*
