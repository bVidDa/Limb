# ADR 0001: Acyclic Workspace Architecture and Direct BLC Path

- **Status:** Accepted
- **Date:** 2026-12-13

## Context

The predecessor prototype (`NuevoLambda`) grew into a single monolithic Rust crate with mutual dependencies between codec, DAG extraction, evaluators, and batch scanning, alongside 277 study files and 160 numbered revision copies (`501..506`). In addition, external BLC benchmarks suffered a 58.9× slowdown when forced through `BigUint` LID encoding/decoding (`1,046 ms` vs `17.76 ms` direct tree).

## Decision

1. Split `limb` into strictly acyclic workspace crates:
   `limb-codec -> limb-arith -> limb-eval -> {limb-prove, limb-index} -> {limb-cli, limb-py}`.
2. Place `Node`, `Rank`, `Id`, `Term`, `Status`, `Limits`, `blc`, and `edges` inside `limb-codec`, allowing `limb-arith` to depend only on `limb-codec` and keeping `limb-codec` independent of `limb-eval::dag` via a generic DAG-encoding view/slice interface.
3. Make direct BLC/tree evaluation a first-class API in `limb-eval` alongside LID evaluation.
4. Maintain an independent, literal Python reference oracle (`python/limb/oracle.py`, < 250 LOC) as the ground-truth differential test harness.
5. Enforce `wasm32-unknown-unknown` compilation on all pure core crates (`limb-codec`, `limb-arith`, `limb-eval`) and a hard `< 1,000 LOC` cap per source file.

## Consequences

- Faster incremental builds, clearer ownership boundaries for AI agents, and zero circular module coupling.
- Direct BLC/tree users pay zero `BigUint` codec overhead while full LID arithmetic and census features remain bit-for-bit compatible with `nuevo-lambda`.
