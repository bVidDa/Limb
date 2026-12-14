# AGENTS.md — AI-Native Engineering Constitution for `limb`

`limb` is a clean, high-performance untyped λ-calculus engine built around:
1. The exact `nuevo-lambda` bijection between natural/integer identifiers (`LID`) and closed α-equivalence classes of λ-terms (`N <-> Λ`).
2. Multi-engine strong normal-order β-reduction (direct BLC/tree and LID) with exact logical contraction accounting.
3. Exact affine arithmetic compilation of normal-order β-reductions (`a + bq -> c + eq`) and formal divergence verification.

This repository is explicitly structured for **human + AI collaboration**. Every rule below exists to prevent structural entropy, feedback loops, and silent semantic drift.

## 1. Sacred Invariants (Never Violate)

1. **Exact `nuevo-lambda` Bijection (`FORMAT_ID = "nuevo-lambda"`, `GAMMA = 8`)**
   - `decode_nat` and `encode_nat` MUST remain bit-for-bit compatible with `docs/FORMAT.md` and `python/limb/oracle.py`.
   - Any format change requires a new format identifier and an explicit ADR in `docs/adr/`.
2. **Pure Strong Normal-Order β-Reduction (No η)**
   - Evaluation MUST follow leftmost-outermost β-reduction without η-conversion.
   - All evaluators (`Machine`, `Need`, `Dag`, `Grammar`, `batch`) MUST agree on normal forms and on exact logical contraction counts whenever limits are not exceeded.
3. **Acyclic Crate Architecture & `wasm32` Portability**
   - Strictly acyclic dependency flow:
     `limb-codec -> limb-arith -> limb-eval -> limb-prove -> {limb-index, limb-ait} -> {limb-cli, limb-py}`.
   - All 6 pure core crates (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) MUST compile cleanly on `wasm32-unknown-unknown`.
4. **Soundness Over Speculation**
   - No heuristic may be reported as a proven divergence or exact arithmetic rule.
   - Every compiled affine rule (`Compiler::verify`) and every formal certificate MUST pass independent verification.
5. **Anti-Bloat & Anti-Loop Governance**
   - **Hard file cap:** Keep every source file strictly under **1,000 LOC**. Split cohesive submodules before crossing it.
   - **Zero revision clutter:** NEVER create numbered clones (`*_501`, `*_v2`, `*_final2`), dump ad-hoc scripts in the repository root, or accumulate historical logs inside tracked source directories.
   - **Explicit ROI Gate:** Every optimization MUST measure before/after wall-clock performance on a reproducible workload and pass differential parity against `python/limb/oracle.py`. If it adds complexity without measurable gain, revert it.

## 2. Standard Agent Workflow

1. **Orient first (≤ 3 min):** Read `AGENTS.md` and `docs/ARCHITECTURE.md` before modifying code. Consult `docs/FORMAT.md` or `docs/SEMANTICS.md` for mathematical definitions.
2. **Never modify reference siblings:** Keep all work strictly inside this repository.
3. **Verify before every commit:** Run `pwsh -File scripts/fast_check.ps1` (or `powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1`):
   - `cargo fmt --all -- --check`
   - `cargo clippy --workspace --all-targets -- -D warnings`
   - `cargo check` for `--target wasm32-unknown-unknown` on all pure crates
   - `cargo test --release --workspace`
   - `python -m limb.oracle` (independent oracle self-check)
4. **Atomic commits:** One cohesive phase or feature per commit, with concise English commit messages (`feat(...)`, `fix(...)`, `perf(...)`, `docs(...)`, `chore(...)`).
5. **Documentation discipline:** Write all code, comments, ADRs, and docs in concise technical English. Update `docs/BENCHMARKS.md` only with real, locally measured numbers.
