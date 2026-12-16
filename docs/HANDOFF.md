# `limb v0.9.0` — Freeze & Layer-3 Handoff Manual

> **Audience:** Future AI agents and engineers building Layer-3 bridges between `Blind`, `Plim`, and `limb`.
> **Status:** **RELEASED (`limb v0.9.0`)** — pure-β semantics, `nuevo-lambda` codec (`dag_to_nodes`), 6-crate `wasm32` core + opt-in standalone `crates/limb-blind` bridge (`up to 172×` speedup with bit-for-bit pure-β parity), warm `TreeProver`, `GolfResult::link_steps`, 37-module / 219-theorem Lean 4.37.0 trust kernel, and external wire contracts are locked. See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) before attempting `Ω_λ < 129/1024` or root-workspace `blind-*` dependencies.

---

## 1. Sacred Invariants (DO NOT VIOLATE)

1. **Pure β-calculus without η:** Every evaluator (`Machine`, `Need`, `Dag`, `Grammar`, `SelfIter`, `NeutralWrap`, `EagerSmartDemand`), divergence prover, `.lam` parser, and `limb golf` strategy enforces strict β-equivalence (`(\x. f x) !=_\beta f`). Never add η-reductions or η-aware compression rules.
2. **Exact `nuevo-lambda` bijection (`GAMMA = 8`):** `limb-codec` implements the exact `N <-> closed Λ` bijection specified in `docs/FORMAT.md` (switching from unary to Elias-gamma lambda-run coding at `GAMMA = 8`) with arbitrary-precision `BigUint` ranks and `context >= 0`. Independent oracle: `python/limb/oracle.py`.
3. **Strictly acyclic 6-crate `wasm32` core (+ excluded standalone bridges):**
   ```text
   limb-codec -> limb-arith -> limb-eval -> limb-prove -> { limb-index, limb-ait } -> limb-cli
   ```
   All 6 core crates MUST remain OS/FS/network-free under `wasm32-unknown-unknown` (Rayon/FS gated behind `#[cfg(not(target_arch = "wasm32"))]`) and communicate strictly via public APIs. Root `Cargo.lock` retains its exact 5 direct external dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`); optional bridges (`crates/limb-py`, `crates/limb-blind`) MUST stay excluded in root `Cargo.toml`.
4. **Immutable curated table indices (`0..461`):** `crates/limb-prove/src/curated_tables.txt` is append-frozen and reorder-forbidden so historical `Verify.lean` `C` certificates stay permanently valid. Hit-ranked Tier-3 tables live separately in `extended_tables.txt` (`2,000` tables).
5. **Certificate-backed soundness:** `limb-prove` (`prove_tree`, `Queue`, `close`) MUST NEVER report `Divergent` without an independently Lean-verifiable certificate. `Status::Cycle` from heuristic evaluation is never promoted to proven divergence.
6. **Zero-sorry / standard-axioms Lean kernel:** All **37** `.lean` files (`14` root kernel + `23` `lean/Theory/*`) must compile with **0 warnings**, zero forbidden keywords (`sorry`, `axiom`, `unsafe`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `native_decide`, `partial`), and all **219** audited theorems (`106` root + `113` Theory) may depend ONLY on `[propext, Classical.choice, Quot.sound]`.
7. **Physical LOC cap (`< 1,000` lines):** Every `.rs`, `.py`, `.lean`, and `.ps1` source file (excluding `\target\`, `\.lake\`, `\__pycache__\`) MUST remain strictly `< 1,000` physical lines as measured by `[System.IO.File]::ReadAllLines($path).Length`.

---

## 2. Frozen Wire Formats & Contracts

| Contract / Artifact | Scope | Frozen Specification |
|---|---|---|
| **`NL-classes-1`** (+ `NL-rigid-1`, `OMIT` OpenForest) | Binary mmap β-equivalence class index | Fixed little-endian binary tables built/audited by `limb classes` (`crates/limb-index/src/classes/`) and read zero-copy in Python stdlib (`python/limb/classes.py`). |
| **`limb_verify.exe` (14 modes)** | Native Lean 4.37.0 streaming auditor (`lean/Audit.lean`) | `certs`, `links` (incl. `--destinations <distinct>`), `routes`, `blc`, `schemes`, `memory`, `patterns`, `rates`, `intersections`, `unitaries`, `indschemes`, `countermarks`, `indexedmarks`, `towers2`. |
| **`BlcVerify.lean` (14 cert tags + `T`)** | Arbitrary-size BLC certificate stream (zero `u64` LID cap) | Table header `T <rows>` plus 14 term tags: `BN` (normal), `B` (table/periodic), `BH` (head route), `BR` (recurrence route), `BP` (DAG pattern), `BA` (affine rate), `BS` (parametric scheme), `BU` (unitary), `BNR` (nested rate), `BI` (intersection mark), `BInd` (inductive scheme), `BC` (counter mark), `BIx` (indexed mark), `BT2` (Towers2 `M`/`F`/`C`). Distinct BLC bitstrings enforced per stream. |
| **`limb-rpc-1` / `docs/BRIDGE_CONTRACT.md`** | Layer-3 NDJSON stdio RPC (`Blind` <-> `limb`) | Versioned request/response envelope (`protocol: "limb-rpc-1"`) exposing evaluation, `prove-tree` (via warm `TreeProver`), pure-β `golf` (incl. `"rank"` alias for `"lid"`), and AIT queries over stdin/stdout without FFI coupling. |
| **`limb-blind` (`crates/limb-blind`, opt-in)** | Standalone pure-β `Blind` acceleration bridge | Excluded crate (`[workspace]`) recognizing compiled `Blind` PIDs & `peid-to-lid` terms via `BlindSession`, with strict 2-binder Church guards, `BitBudget`/node caps, `wasm32` clean, and transparent `limb-eval` fallback. |
| **`limb-counter-ir-1`** | Structured counter/symbolic IR | Canonical versioned IR interchange (`protocol: "limb-counter-ir-1"`) for exporting/importing counter-machine and symbolic reduction structures between `limb` and Layer-3 planners. |

---

## 3. Copy-Paste Verification Runbook (Windows PowerShell 5.1)

> **Shell rules:** Windows PowerShell 5.1 has no `&&` / `||` (use `;` and check `$LASTEXITCODE`). Always clear `$env:RUSTC_WRAPPER = ''` before running `cargo`.

```powershell
# 0. Clear rustc wrapper in current shell
$env:RUSTC_WRAPPER = ''

# 1. Full fast quality gate: Python oracle + 35 unit/differential/fuzz tests, cargo fmt,
#    clippy -D warnings, 6-crate (+ conditional limb-blind) wasm32 check, 218 workspace +
#    5 limb-blind release tests, <1000 physical LOC cap
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Rebuild native Lean 4.37.0 verifier (target\lean\limb_verify.exe) + 23-module Theory suite
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory

# 3. Full 100% Lean audit: 37/37 static scan + zero-warning compile + 219/219 theorem #print axioms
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

## 4. Known Open Frontiers (`limb v0.9.0`)

| Frontier Benchmark | Closed / Status | Remaining Open | Key Certified Metric |
|---|---|---:|---|
| **`[0, 100M)` LID census** | **`100,000,000 / 100,000,000` (`100 %`)** | **`0`** | **Complete `0`-open closure of `[0, 100M)`** (verified live in `frontier_lean`) |
| **`[0, 200M)` LID census** | **`199,999,998 / 200,000,000` (`99.9999990 %`)** | **`2`** | Down `19 → 2` (`-89.5 %`); only `181875897`, `192451257` remain |
| **`[0, 500M)` LID census** | `499,999,934 / 500,000,000` (`99.9999868 %`) | **`66`** | Down `158 → 66` (`-58.2 %`) |
| **`[0, 1B)` LID census** | `999,999,803 / 1,000,000,000` (`99.9999803 %`) | **`197`** | Down `465 → 197` (`-57.6 %`, **`191.5×`** fewer open than `NuevoLambda` rev6's `37,722`) |
| **Exhaustive BLC `4..=41` bits** | **`526,039,969 / 526,039,969` (`100 %`)** | **`0`** | **`1,812,540`** `BlcVerify.lean` certs verified live; **`BBλ(41) > 2^(2^134)`** (`N(3^(3^85))`) |
| **Exhaustive BLC `4..=42` bits** | **`978,614,437 / 978,614,437` (`100 %`)** | **`0`** | **`3,528,867`** `BlcVerify.lean` certs verified live; **`BBλ(42) > 2^^^17`** (`L(1, F F F)`) |
| **Chaitin's Omega `Ω_λ` (`max_bits = 42`)** | Exact `Q0.128` fixed-point + 4-module `OmegaVerify` | **`0`** | **`[0.12573846597, 0.12597943533]`** (width **`0.000240969`**; **`Ω_λ > 515/4096`** [12-bit] & **`> 65923/524288`** [19-bit] kernel-proved) |

---

## 5. Layer-3 Non-Goals & Guardrails (Bridging `Blind` + `limb`)

- **Keep `limb` pure and domain-agnostic:** Do NOT put `Blind` orchestration, agent memory, search heuristics, LLM prompts, or external I/O into the 6 core Rust crates. Consume `limb` as a frozen proof & evaluation kernel via `limb-rpc-1`, `limb-counter-ir-1`, CLI subcommands, `limb._native`, or `wasm32`.
- **Never widen the trusted computing base (TCB):** Any new divergence family discovered in Layer-3 MUST either compile down to existing Lean 4 certificates (`B`/`BH`/`BR`/`BP`/`BA`/`BS`/`BU`/`BNR`/`BI`/`BInd`/`BC`/`BIx`/`BT2`/`N`) or add a zero-sorry, axiom-audited Lean module checked by `scripts/audit_all_lean.ps1`.
- **Preserve binary/text wire stability:** Never break field order, delimiter syntax, or semantic meaning of `NL-classes-1`, `limb_verify.exe` modes, `BlcVerify.lean` tags, `limb-rpc-1`, or `limb-counter-ir-1`; bump protocol version strings if incompatible extensions are ever required.
- **No per-LID hacks:** All solvers and closers must be general mathematical rules/procedures backed by Lean proofs, never hard-coded lookup tables of open LIDs.
- **Run both gates before any future tag:** A change is only release-ready when BOTH `scripts\fast_check.ps1` and `scripts\audit_all_lean.ps1` pass with zero warnings and zero skipped checks.
