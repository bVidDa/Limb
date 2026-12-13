# limb (`v0.1.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic Rust workspace, a zero-Mathlib Lean 4.36.0 formal trust kernel, and an independent Python reference oracle:

- **Bijective λ-term enumeration (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / 2-level block division / partial root contraction), signed zigzag `Z <-> Λ`, preorder compressed tape, indexed β-edges, and first-class **BLC** (`Binary Lambda Calculus`) interop.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog covering 41.3 % of closed ranks in 1 step) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine`, `Need`, `Dag`, symbolic `Grammar`), direct BLC/tree normalization (`14.61 ms` on 1,197 `strong-reduction-tests` cases, `271,895,000,490,864,801` logical contractions), and `90.6 M LID/s` parallel range census (`batch`).
- **Sound divergence prover & Lean 4.36.0 trust kernel (`limb-prove` + `lean/`):** native Rust safe-marking-table prover (134 verified tables), periodic complete-development detector, rigid Ω destination finder, β-meet union-find forest, and live Lean 4.36.0 certificate verification (`9,099 / 9,099` exceptions in `[0, 1M)` resolved with 0 unproved in `0.824 s`).
- **Inverse β-indexing & witness synthesis (`limb-index`):** exhaustive 1-step `InverseIndex`, 128-bit DP minimum predecessor extraction (`best_expansion`), and minimum-witness range synthesis (`search`, `routes`).
- **Unified CLI & Python bindings (`limb-cli`, `limb-py`):** `limb` CLI (`eval`, `codec`, `census`, `prove`, `index`, `bench`) and PyO3 extension `limb._native`.

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000 LOC` governance, and agent workflow.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic crate graph and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured benchmark results and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full Rust + wasm32 + Python oracle + differential verification gate
powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1

# 2. Build & run the unified CLI
cargo build --release -p limb-cli
.\target\release\limb.exe eval --blc 0100100010
.\target\release\limb.exe eval --lid 49893849 --mode symbolic
.\target\release\limb.exe census 0 100000
.\target\release\limb.exe prove --census 100000 --out target\lean\certs_100k.txt

# 3. Compile Lean 4.36.0 trust kernel and verify emitted certificates
powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1 -CertFile target\lean\certs_100k.txt -Limit 100000 -Expected 668

# 4. Build optional PyO3 native extension (`limb._native`) and run Python differential tests
python scripts/build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
