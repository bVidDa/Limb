# `limb v0.5.0` — Freeze & Layer-3 Handoff Manual

> **Audience:** Future AI agents and engineers building Layer-3 bridges between `Blind` and `limb`.
> **Status:** **FROZEN (`limb v0.5.0`)** — pure-β semantics, `nuevo-lambda` codec, 6-crate `wasm32` core, 28-module / 114-theorem Lean 4.36.0 trust kernel, and external wire contracts are locked.

---

## 1. Sacred Invariants (DO NOT VIOLATE)

1. **Pure β-calculus without η:** Every evaluator (`Machine`, `Need`, `Dag`, `Grammar`), divergence prover, `.lam` parser, and `limb golf` strategy enforces strict β-equivalence (`(\x. f x) !=_\beta f`). Never add η-reductions or η-aware compression rules.
2. **Exact `nuevo-lambda` bijection (`GAMMA = 8`):** `limb-codec` implements the exact `N <-> closed Λ` bijection specified in `docs/FORMAT.md` (switching from unary to Elias-gamma lambda-run coding at `GAMMA = 8`) with arbitrary-precision `BigUint` ranks and `context >= 0`. Independent oracle: `python/limb/oracle.py`.
3. **Strictly acyclic 6-crate `wasm32` core:**
   ```text
   limb-codec -> limb-arith -> limb-eval -> limb-prove -> { limb-index, limb-ait } -> limb-cli
   ```
   All 6 core crates MUST remain OS/FS/network-free under `wasm32-unknown-unknown` (Rayon/FS gated behind `#[cfg(not(target_arch = "wasm32"))]`) and communicate strictly via public APIs.
4. **Immutable curated table indices (`0..461`):** `crates/limb-prove/src/curated_tables.txt` is append-frozen and reorder-forbidden so historical `Verify.lean` `C` certificates stay permanently valid. Hit-ranked Tier-3 tables live separately in `extended_tables.txt` (`2,000` tables).
5. **Certificate-backed soundness:** `limb-prove` (`prove_tree`, `Queue`, `close`) MUST NEVER report `Divergent` without an independently Lean-verifiable certificate. `Status::Cycle` from heuristic evaluation is never promoted to proven divergence.
6. **Zero-sorry / standard-axioms Lean kernel:** All **28** `.lean` files (`10` root kernel + `18` `lean/Theory/*`) must compile with **0 warnings**, zero forbidden keywords (`sorry`, `axiom`, `unsafe`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `native_decide`, `partial`), and all **114** audited theorems (`44` root + `70` Theory) may depend ONLY on `[propext, Classical.choice, Quot.sound]`.
7. **Physical LOC cap (`< 1,000` lines):** Every `.rs`, `.py`, `.lean`, and `.ps1` source file (excluding `\target\`, `\.lake\`, `\__pycache__\`) MUST remain strictly `< 1,000` physical lines as measured by `[System.IO.File]::ReadAllLines($path).Length`.

---

## 2. Frozen Wire Formats & Contracts

| Contract / Artifact | Scope | Frozen Specification |
|---|---|---|
| **`NL-classes-1`** (+ `NL-rigid-1`, `OMIT` OpenForest) | Binary mmap β-equivalence class index | Fixed little-endian binary tables built/audited by `limb classes` (`crates/limb-index/src/classes/`) and read zero-copy in Python stdlib (`python/limb/classes.py`). |
| **`limb_verify.exe` (10 modes)** | Native Lean 4.36.0 streaming auditor (`lean/Audit.lean`) | `certs`, `links` (incl. `--destinations <distinct>`), `routes`, `blc`, `schemes`, `memory`, `patterns`, `rates`, `intersections`, `unitaries`. |
| **`BlcVerify.lean` (7 cert tags + `T`)** | Arbitrary-size BLC certificate stream (zero `u64` LID cap) | Table header `T <rows>` plus 7 term tags: `BN` (normal), `B` (table/periodic), `BH` (head route), `BR` (recurrence route), `BP` (DAG pattern), `BA` (affine rate), `BS` (parametric scheme). Distinct BLC bitstrings enforced per stream. |
| **`limb-rpc-1` / `docs/BRIDGE_CONTRACT.md`** | Layer-3 NDJSON stdio RPC (`Blind` <-> `limb`) | Versioned request/response envelope (`protocol: "limb-rpc-1"`) exposing evaluation, `prove-tree`, pure-β `golf`, and AIT queries over stdin/stdout without FFI coupling. |
| **`limb-counter-ir-1`** | Structured counter/symbolic IR | Canonical versioned IR interchange (`protocol: "limb-counter-ir-1"`) for exporting/importing counter-machine and symbolic reduction structures between `limb` and Layer-3 planners. |

---

## 3. Copy-Paste Verification Runbook (Windows PowerShell 5.1)

> **Shell rules:** Windows PowerShell 5.1 has no `&&` / `||` (use `;` and check `$LASTEXITCODE`). Always clear `$env:RUSTC_WRAPPER = ''` before running `cargo`.

```powershell
# 0. Clear rustc wrapper in current shell
$env:RUSTC_WRAPPER = ''

# 1. Full fast quality gate: Python oracle + unit/differential/fuzz tests, cargo fmt,
#    clippy -D warnings, 6-crate wasm32 check, cargo test --release --workspace, <1000 physical LOC cap
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Rebuild native Lean 4.36.0 verifier (target\lean\limb_verify.exe) + 18-module Theory suite
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory

# 3. Full 100% Lean audit: 28/28 static scan + zero-warning compile + 114/114 theorem #print axioms
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 4. Parallel sharded Lean audit for large census outputs (certs / links / routes)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean_parallel.ps1 `
    -CertFile target\censo_100m\certs_div.txt -Limit 100000000 -Workers 12

# 5. Rebuild optional PyO3 native extension (limb._native) and re-run Python differential + fuzz suites
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"
python -m unittest discover -s tests -v
```

### Targeted Differential Fuzzers (`< 5 s` combined in `--release`)

```powershell
$env:RUSTC_WRAPPER = ''
cargo test --release -p limb-prove --test fuzz_invariants
cargo test --release -p limb-cli --test fuzz_workspace
$env:PYTHONPATH = "$PWD\python"
python -m unittest tests\test_fuzz_differential.py -v
```

---

## 4. Known Open Frontiers (`limb v0.5.0`)

| Frontier Benchmark | Closed / Status | Remaining Open | Key Certified Metric |
|---|---|---:|---|
| **`[0, 100M)` LID census** | `99,999,991 / 100,000,000` (`99.999991 %`) | **`9`** | All divergent/link certs Lean-verified |
| **`[0, 1B)` LID census** | `999,999,020 / 1,000,000,000` (`99.999902 %`) | **`980`** | Down from `2,186` (`v0.4.0`) and `37,722` (`NuevoLambda` rev6) |
| **Exhaustive BLC `4..=35` bits** | **`13,177,198 / 13,177,198` (`100 %`)** | **`0`** | Exact `A114852`, `BBλ(35) = 5·3²⁷ + 6 = 38,127,987,424,941` bits inline |
| **Chaitin's Omega `Ω_λ` (`max_bits = 35`)** | Exact `Q0.128` fixed-point (0 floats) | `0` open | **`omega_upper(35) = 0.12598418`**, 9+ leading binary digits `0.001000000...` |

---

## 5. Layer-3 Non-Goals & Guardrails (Bridging `Blind` + `limb`)

- **Keep `limb` pure and domain-agnostic:** Do NOT put `Blind` orchestration, agent memory, search heuristics, LLM prompts, or external I/O into the 6 core Rust crates. Consume `limb` as a frozen proof & evaluation kernel via `limb-rpc-1`, `limb-counter-ir-1`, CLI subcommands, `limb._native`, or `wasm32`.
- **Never widen the trusted computing base (TCB):** Any new divergence family discovered in Layer-3 MUST either compile down to existing Lean 4 certificates (`B`/`BH`/`BR`/`BP`/`BA`/`BS`/`I`/`U`/`N`) or add a zero-sorry, axiom-audited Lean module checked by `scripts/audit_all_lean.ps1`.
- **Preserve binary/text wire stability:** Never break field order, delimiter syntax, or semantic meaning of `NL-classes-1`, `limb_verify.exe` modes, `BlcVerify.lean` tags, `limb-rpc-1`, or `limb-counter-ir-1`; bump protocol version strings if incompatible extensions are ever required.
- **No per-LID hacks:** All solvers and closers must be general mathematical rules/procedures backed by Lean proofs, never hard-coded lookup tables of open LIDs.
- **Run both gates before any future tag:** A change is only release-ready when BOTH `scripts\fast_check.ps1` and `scripts\audit_all_lean.ps1` pass with zero warnings and zero skipped checks.
