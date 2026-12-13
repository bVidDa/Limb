# limb

`limb` is a fast, exact untyped λ-calculus engine unifying:

- **Bijective λ-term enumeration (`nuevo-lambda`):** exact `N <-> Λ` (`u64` / `BigUint`) and signed zigzag `Z <-> Λ` codecs with 2-level block division, partial root decoding, and zero-overhead **BLC** (`Binary Lambda Calculus`) interop.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular affine progressions `a + bq -> c + eq` and verifies multi-step Diophantine compositions without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine`, `Need`, `Dag`, and symbolic `Grammar`) with first-class direct BLC/tree evaluation (avoiding BigUint LID conversion overhead) and high-throughput parallel range scanning (`batch`).

## Repository Layout

- [`AGENTS.md`](AGENTS.md) — engineering invariants and AI-agent workflow.
- [`docs/FORMAT.md`](docs/FORMAT.md) — formal specification of the `nuevo-lambda` bijection, compressed preorder tape, and BLC interop.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction semantics and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic crate architecture and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — reproducible benchmark baselines and measurements.
- [`python/limb/oracle.py`](python/limb/oracle.py) — independent literal Python reference oracle (< 250 LOC) for differential testing.

## Quick Verification

```powershell
powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1
```
