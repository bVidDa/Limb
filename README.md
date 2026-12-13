# limb (`v0.3.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic Rust workspace, a zero-Mathlib Lean 4.36.0 formal trust kernel + engine-theory suite, and an independent Python reference oracle:

- **Bijective λ-term enumeration (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / 2-level block division / partial root contraction), signed zigzag `Z <-> Λ`, preorder compressed tape, indexed β-edges, and first-class **BLC** (`Binary Lambda Calculus`) interop.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog covering 41.3 % of closed ranks in 1 step) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine`, `Need`, `Dag`, symbolic `Grammar`), direct BLC/tree normalization (`14.56 ms` min / `15.15 ms` median on 1,197 `strong-reduction-tests` cases, `271,895,000,490,864,801` logical contractions), and `98.80 M LID/s` parallel range census (`batch`).
- **500M-scale streaming divergence prover & Lean 4.36.0 trust kernel (`limb-prove` + `lean/`):** 461 verified `Trap.Safe` marking tables with 1B-ranked Tier-1 order, zero-allocation flat-preorder `Scratch`, Rayon two-tier `Queue` with **2-bit `TriSigns` (`known` + `negative`) open-safe prefix linking**, streaming resumable `--dir`/`--resume` census with SHA-256 `census.json`, tiered `first_compact` (`16k → 65k → 320k`), `H`/`R` route prover (`--deep` `FullStrategies`), native Rust **parametric `schemes` & WHNF `memory` provers**, **12-module `limb_verify.exe`** (`certs`, `links`, `routes`, `schemes`, `memory`), parallel sharded `scripts/verify_lean_parallel.ps1`, and **14 formal engine-theory Lean 4 modules** (`lean/Theory/`, 61 theorems axiom-audited, `0 sorry`). Certifies **`[0, 100M)`** (`1,357,319` proofs, `99.94 %` of exceptions in pass 1) in **`32.75 s`** + parallel Lean verification in **`14.36 s`**, with `schemes` closing `69` more open LIDs in `0.096 s` and `OpenForest` closing `21` more in `1.94 s`.
- **Inverse β-indexing, synthesis, `NL-classes-1` & multi-step bridges (`limb-index`):** exhaustive 1-step `InverseIndex`, 128-bit DP minimum predecessor extraction (`best_expansion`), minimum-witness range synthesis (`search`, `routes`), byte-compatible **`NL-classes-1`** binary builder + independent `Machine::unshared`/`meet::follow` streaming auditor, **open-aware `OMIT` `OpenForest`**, bounded multi-step **`bridges`** (`walk_bfs`/`walk_smallest`/`find_bridges`), and pure-stdlib Python `mmap` `ClassIndex`.
- **Unified CLI, full `limb-py`, `limb.expr` & optional SAT tool (`limb-cli`, `limb-py`, `python/limb`, `tools/`):** `limb` CLI (`eval`, `codec`, `census`, `prove`, `classes`, `index`, `bench`), 36-symbol PyO3 extension `limb._native`, pure-Python algebraic DSL `limb.expr`, and optional standalone SAT `Trap.Safe` synthesizer `tools/synth_tables.py`.

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000 LOC` governance, and agent workflow.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic crate graph, Lean 4 kernel/theory layout, and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured benchmark results and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full Rust + wasm32 + Python oracle + differential + API + expr + classes + SAT tests
powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1

# 2. Build & run a streaming, resumable census + parallel Lean 4.36.0 verification
cargo build --release -p limb-cli
.\target\release\limb.exe prove --census 10000000 --dir target\census_10m --deep
powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1 -Theory
powershell -ExecutionPolicy Bypass -File scripts/verify_lean_parallel.ps1 `
    -CertFile target\census_10m\certs.txt -LinksFile target\census_10m\links.txt `
    -RoutesFile target\census_10m\routes.txt -Limit 10000000 -Workers 8

# 3. Close remaining open LIDs with parametric schemes, WHNF memory, OMIT forest, and bridges
.\target\release\limb.exe prove --schemes target\census_10m\open.txt --out target\census_10m\schemes.txt
.\target\release\limb.exe classes forest --limit 10000000 --signs target\census_10m\signos.bin --known target\census_10m\known.bin --out target\census_10m\forest

# 4. Build optional PyO3 native extension (`limb._native`) and run all Python suites
python scripts/build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
