# limb (`v0.2.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic Rust workspace, a zero-Mathlib Lean 4.36.0 formal trust kernel + engine-theory suite, and an independent Python reference oracle:

- **Bijective λ-term enumeration (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / 2-level block division / partial root contraction), signed zigzag `Z <-> Λ`, preorder compressed tape, indexed β-edges, and first-class **BLC** (`Binary Lambda Calculus`) interop.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog covering 41.3 % of closed ranks in 1 step) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine`, `Need`, `Dag`, symbolic `Grammar`), direct BLC/tree normalization (`14.56 ms` min / `15.15 ms` median on 1,197 `strong-reduction-tests` cases, `271,895,000,490,864,801` logical contractions), and `98.80 M LID/s` parallel range census (`batch`).
- **Large-scale divergence prover & Lean 4.36.0 trust kernel (`limb-prove` + `lean/`):** 461 verified `Trap.Safe` marking tables with 1B-ranked Tier-1 order, zero-allocation flat-preorder `Scratch`, Rayon two-tier `Queue` with 1-step `signs` confluence links, `H`/`R` head-descent & structural-recurrence route prover, 262-binder `Verify.lean` streaming verifier (`certs`, `links`, `routes`), and **14 formal engine-theory Lean 4 modules** (`lean/Theory/`, 61 theorems axiom-audited, `0 sorry`). Certifies `[0, 1M)` (`9,099 / 9,099`, `0` unproved) in **`0.036 s`** and `[0, 10M)` (`114,190` certs/links/routes, `3` hard cases left) in **`1.234 s`**, 100 % verified live by `limb_verify.exe` in **`2.31 s`**.
- **Inverse β-indexing, synthesis & `NL-classes-1` (`limb-index`):** exhaustive 1-step `InverseIndex`, 128-bit DP minimum predecessor extraction (`best_expansion`), minimum-witness range synthesis (`search`, `routes`), and byte-compatible **`NL-classes-1`** binary equivalence-class builder, independent `Machine::unshared` + `meet::follow` streaming auditor (`0.087 s` build + `0.034 s` audit on `[0, 1M)`), and pure-stdlib Python `mmap` `ClassIndex`.
- **Unified CLI, full `limb-py` & `limb.expr` (`limb-cli`, `limb-py`, `python/limb`):** `limb` CLI (`eval`, `codec`, `census`, `prove`, `classes`, `index`, `bench`), full 34-symbol PyO3 extension `limb._native` (`Prepared`, `CompiledFamilies`, `CompactNormal`, `Symbolic`, `InverseIndex`), and pure-Python algebraic DSL `limb.expr`.

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000 LOC` governance, and agent workflow.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic crate graph, Lean 4 kernel/theory layout, and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured benchmark results and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full Rust + wasm32 + Python oracle + differential + API + expr + classes gate
powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1

# 2. Build & run the unified CLI
cargo build --release -p limb-cli
.\target\release\limb.exe eval --blc 0100100010
.\target\release\limb.exe eval --lid 49893849 --mode symbolic
.\target\release\limb.exe census 0 10000000
.\target\release\limb.exe prove --census 1000000 --out target\lean\certs_1m.txt --signs target\lean\signos_1m.bin --late target\lean\tardios_1m.txt
.\target\release\limb.exe classes build --limit 1000000 --signs target\lean\signos_1m.bin --late-raw target\lean\tardios_1m.txt --out target\classes_1m
.\target\release\limb.exe classes audit target\classes_1m

# 3. Compile Lean 4.36.0 trust kernel (9 modules) + engine-theory suite (14 modules) & verify
powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1 -CertFile target\lean\certs_1m.txt -Limit 1000000 -Expected 9099 -Theory

# 4. Build optional PyO3 native extension (`limb._native`) and run all Python suites
python scripts/build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
