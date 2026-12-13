# Architecture Overview

`limb` is organized as a strictly **acyclic** Rust workspace plus a thin independent Python reference oracle (`python/limb/oracle.py`) and a self-contained Lean 4.36.0 formal verification kernel (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/blocks/partial, Node tape, DagTerm, BLC, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog, multi-step Compiler)
              │
              ▼
          limb-eval    (Machine, Need, Dag, Grammar/symbolic, Engine, Prepared, batch, compiled)
            /   \
           ▼     ▼
    limb-prove   limb-index
    (+ lean/)    (InverseIndex, DP extract, witness synthesis)
           \     /
            ▼   ▼
     limb-cli / limb-py
```

### Design Rules
- **Pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`) have zero OS/filesystem/Python dependencies and **all 5 compile cleanly on `wasm32-unknown-unknown`** (parallel Rayon paths fall back to sequential execution on `wasm32`).
- **First-class BLC/tree path:** External λ-terms enter `limb-eval` directly via `limb_codec::blc::parse_into -> &[Node]` without round-tripping through `BigUint` LIDs (72× faster on BLC corpora).
- **Zero circular dependencies & zero private-field coupling:** Every crate communicates strictly through public APIs.
- **Python isolation:** `crates/limb-py` is excluded from default workspace members so pure Rust and `wasm32` builds never require Python development headers, while `scripts/build_py.py` builds `limb._native` cleanly on demand.
- **Self-contained Lean 4.36.0 trust kernel (`lean/`):** 4 small files (`Trap.lean`, `Confluence.lean`, `Verify.lean`, `Audit.lean`), zero Mathlib dependencies, independently verifying `N` (normalization) and `C` (divergence) certificates emitted by `limb-prove`.

## 2. Complete Module Map (`v0.1.0`)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 300 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `crates/limb-codec` | Bijective codec, BLC parser/formatter, preorder tape, β-edges | `decode`, `encode`, `blocks`, `partial`, `blc`, `edges` |
| `crates/limb-arith` | Exact affine progression rules & multi-step compiler | `catalog`, `project_into`, `shortcut`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators, symbolic grammar, batch census, compiled runner | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `batch`, `compiled` |
| `crates/limb-prove` | Rigid Ω routes, β-meets, trap/periodic prover, Lean cert emitter | `rigid_destination`, `Groups`, `prove_divergence`, `prove_normal`, `CertBatch` |
| `lean/` | Lean 4.36.0 formal kernel (Confluence, Safe Trap, independent decoder) | `Trap.lean`, `Confluence.lean`, `Verify.lean`, `Audit.lean` |
| `crates/limb-index` | Inverse β-index, DP predecessor extraction (128-bit), witness synthesis | `InverseIndex`, `best_expansion`, `best_expansions`, `search`, `routes` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `census`, `prove`, `index`, `bench`) | `limb` |
| `crates/limb-py` | Optional PyO3 extension (`limb._native`) | `scripts/build_py.py`, `tests/test_differential.py` |
