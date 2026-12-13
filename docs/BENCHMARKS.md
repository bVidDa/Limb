# Benchmarks & Performance Targets

All numbers in this document are measured locally on the project workstation (AMD Ryzen 7 9800X3D, 8C/16T, 61.6 GB RAM, Windows 11, Rust `--release` with `lto = "thin"`, `codegen-units = 1`, Lean 4.36.0).

## 1. Reference Baselines (`NuevoLambda`, `a9lim/blam`, `tromp/AIT`)

| Evaluator / Mode | Beta Exact / Coverage | Measured Time | Notes |
|---|---:|---:|---|
| `NuevoLambda` `auto` (direct tree, `tests` 1,197 cases) | 1,197 / 1,197 | 17.76 ms | `271,895,000,490,864,801` logical β |
| `a9lim/blam` `lazy` (`tests` 1,197 cases / `4..=32` BLC census) | 1,197 / 1,197 (`1` open at 32b) | 138.82 ms / 448 ms | `blam kn`: 148.07 ms (33 fails) |
| `tromp/AIT` `nf.exe` (`tests` 1,197 cases) | 1,163 / 1,197 (34 η-diffs) | 74.08 ms | Reduces with η |
| `NuevoLambda` rev6 1B census (`[0, 1B)` open count) | `37,722` open (`37,456` in `[500M, 1B)`) | `26.31 s` sweep + `368.50 s` planner (`[500M, 1B)`) | Before Lean verification & route search |

## 2. Measured `limb v0.4.0` Results (1B Lean Speedup, Automated Closure, Native AIT & Certified Golf)

| Workload / Mode | Exact Pass / Coverage | Measured Time | Notes / vs Previous |
|---|---:|---:|---|
| **1B Lean 4.36.0 `C`-cert audit** (`target/censo_1b/certs_div.txt`, `Verify.lean` + C# chunker, 12 workers) | **`11,284,254 / 11,284,254`** (incl. all 3 formerly hanging depth-25 table-231 LIDs `690384465`, `827226513`, `960942609`) | **`13.71 s` wall** (`13.45 s` Lean) | **27.5× faster** than `v0.3.0` (`377.2 s + 3 hangs`), **0 hangs** |
| **1B automated open-case closure (`limb close`)** on all `18,175` open 1B LIDs + live Lean 4.36.0 audit | **`15,989 / 18,175` closed (`87.97 %`)**: `4,033` routes, `477` rates, `9,716` patterns, `1,701` Tier-3 tables, `62` late pos; **`2,186` remaining across `[0, 1B)`** (`99.99978 %` closed) | **`112.32 s`** prove + **`23.17 s`** Lean (`15,927 / 15,927` verified, 0 failures) | `[0,100M)`=`22`, `[0,500M)`=`807`, `[500M,1B)`=`1,379` (**17.2× fewer open** than `NuevoLambda` rev6's `37,722`; 0 per-LID hacks) |
| **`limb prove --census 100_000_000 --dir`** + parallel Lean (`12` workers) | `1,356,402` certs/links/routes + `1,701` late pos (`838` open before `limb close`) | **`34.35 s`** prove + **`3.45 s`** Lean (**`37.8 s` total**) | Lean verification **4.16× faster** than `v0.3.0` (`14.36 s → 3.45 s`); end-to-end **−20 %** faster (`47.1 s → 37.8 s`) |
| **`limb ait census 4 32 --certs`** + `limb_verify.exe blc` | **`2,148,823`** closed (`2,143,179` normal, `5,644` div, **`0` open**); `5,643` `BlcVerify.lean` certs verified | **`106 ms`** census (`0.68 s` Lean) | **4.2× faster than `blam`** (`448 ms`, `1` open) |
| **`limb ait census 4 35`** & **`limb ait bb 4 35`** | **`13,177,198`** closed (`1` open); **`BBλ(35) = 5·3²⁷ + 6 = 38,127,987,424,941`** bits (`[N(7625597484987)]`) | **`555–564 ms`** | Resolves `BBλ(35)` inline without unfolding (where `blam` reports `Unknown`) |
| **`limb ait omega --max-bits 32`** (exact `Q0.128` fixed-point, 0 floats) | **9 certified leading binary digits (`0.001000000`)**, `[0.125106265534, 0.125989481167]` | **`110 ms`** | Rigorous `BigUint::sqrt` $K_{\text{closed}}$ tail bound + monotone fixed-point solver |
| **`limb ait solomonoff 22`** | `6,069` programs, `1,802` distinct normal forms, exact `m(x)`, `K(x)`, `S_lo(x)` | **`6 ms`** | Zero floating-point error |
| **`limb golf`** + `limb_verify.exe links` (pure β, 0 η-moves) | `13 → 0` (`16 → 4` bits), `11022 → 6273` (`meet-in-the-middle`), 171b repeated subterm → **71b** (`-100` bits) | **`< 10 ms`** | Every compression verified live by `Links.lean` |
| `strong-reduction-tests` (`tests`, 1,197 cases) — `auto` (direct tree) | **1,197 / 1,197** exact β | **14.95 ms** median (**14.51 ms** min) | **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**; `tests_eal`: **0.16 ms** med (**0.14 ms** min) |
| `batch::counts(0, 10_000_000, 256, 4096)` (Parallel) | `[9885792, 97943, 28, 16237]` | **0.102 s** | **98.37 M LID/s** |
| **Lean 4.36.0** engine-theory suite (`lean/Theory/`, 16 modules) | **16 / 16** modules, **65** theorems axiom-audited | **21.79 s** | `0 sorry`, `0` warnings, `[propext, Classical.choice, Quot.sound]` only |

### Automated Verification Gates (`fast_check.ps1` + `verify_lean.ps1 -Theory`)

- **Rust release test suite:** **`131 / 131` passed** (`limb-codec`: 20, `limb-arith`: 6, `limb-eval`: 44, `limb-index`: 25, `limb-prove`: 27 incl. 5 live Lean integration suites, `limb-ait`: 9 incl. `BlcVerify.lean`).
- **Python test suites:** **`27 / 27` passed** in `0.125 s` (`test_differential`, `test_py_api` covering 36 native symbols, `test_expr`, `test_classes`, `test_synth_tables`).
- **Portability & Hygiene:** All **6 pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) compile cleanly on `wasm32-unknown-unknown` with `0` warnings; `clippy -D warnings` clean across workspace; every `.rs`, `.py`, and `.lean` file strictly `< 1,000 LOC`.
