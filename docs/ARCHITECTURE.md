# Architecture Overview

`limb` is organized as a strictly **acyclic** Rust workspace plus a thin independent Python reference oracle (`python/limb/oracle.py`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/blocks/partial, Node tape, Term, BLC, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog, multi-step Compiler)
              │
              ▼
          limb-eval    (Machine, Need, Dag, Grammar/symbolic, Engine, Prepared, batch)
            /   \
           ▼     ▼
  [Phase 3]       [Phase 4]
  limb-prove      limb-index
       \           /
        ▼         ▼
        [Phase 5]
     limb-cli / limb-py
```

### Design Rules
- **Pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`) have zero OS/filesystem/Python dependencies and compile cleanly on `wasm32-unknown-unknown` (parallel Rayon paths in `limb-eval::batch` gracefully fall back to sequential execution on `wasm32`).
- **First-class BLC/tree path:** External λ-terms enter `limb-eval` directly via `limb_codec::blc::parse_blc -> &[Node]` without round-tripping through `BigUint` LIDs (eliminating the ~59× codec bottleneck on large terms).
- **Zero circular dependencies:** `Node`, `Rank`, `Id`, `Term`, `Status`, `Limits`, `blc`, and `edges` live in `limb-codec`, so `limb-arith` never depends on `limb-eval`, and `limb-codec` never depends on `limb-eval::dag`.

## 2. Module Map (Phases 0–2)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 250 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `crates/limb-codec` | Bijective codec, BLC parser/formatter, preorder tape, β-edges | `decode`, `encode`, `blocks`, `partial`, `blc`, `edges` |
| `crates/limb-arith` | Exact affine progression rules & multi-step compiler | `catalog`, `project_into`, `shortcut`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators, symbolic grammar, batch census | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `batch` |
