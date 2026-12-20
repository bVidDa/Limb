# AGENTS.md — Operational Guide for `Limb-TILC`

`Limb-TILC` ([`github.com/bVidDa/Limb`](https://github.com/bVidDa/Limb)) is a pure-$\beta$ untyped $\lambda$-calculus engine (exact `nuevo-lambda` bijection, affine $\beta$-compilation, strong normal-order evaluators, AIT census, and a 81-module Lean 4.37.0 formal verifier). This document is the single authoritative constitution for human and AI contributors.

---

## 1. Sacred Invariants (Never Violate)

1. **Pure $\beta$-calculus without $\eta$:** Every evaluator (`Machine`, `Need`, `Dag`, `Grammar`, `SelfIter`, `NeutralWrap`, `EagerSmartDemand`), `.lam` parser, prelude combinator, `limb golf` strategy, and `crates/limb-blind` fast path enforces strict $\beta$-equivalence ($(\lambda x.\, f\,x) \neq_\beta f$, $I \neq_\beta 1$). Never add $\eta$-reductions or $\eta$-aware compression rules; `EtaPostpone` (`BEta`) is strictly restricted to divergence certification (`¬ HasNormalForm t`) via Barendregt's pure-$\beta$ theorem `ParEta t u → HasNormalForm t → HasNormalForm u`.
2. **Exact `nuevo-lambda` bijection (`FORMAT_ID = "nuevo-lambda"`, `GAMMA = 8`):** `limb-codec` implements the exact bijection in [`docs/FORMAT.md`](docs/FORMAT.md) and must remain bit-for-bit identical to [`python/limb/oracle.py`](python/limb/oracle.py). Any format change requires a new format ID and an ADR in `docs/adr/`.
3. **Acyclic 6-crate `wasm32` core + standalone root `Cargo.lock`:**
   ```text
   limb-codec -> limb-arith -> limb-eval -> limb-prove -> { limb-index, limb-ait } -> limb-cli
   ```
   All 6 core crates must remain OS/FS/network-free under `wasm32-unknown-unknown` (Rayon/FS gated behind `#[cfg(not(target_arch = "wasm32"))]`) and have **zero floating-point arithmetic (`0` `f32`/`f64`)**. Root `Cargo.lock` must retain only the 5 direct external core dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`) with zero `blind-*` or `serde` dependencies; optional bridges (`crates/limb-py`, `crates/limb-blind`) must stay in root `Cargo.toml` `exclude`.
4. **Immutable curated table indices (`0..461`):** `crates/limb-prove/src/curated_tables.txt` is append-frozen and reorder-forbidden so historical `Verify.lean` `C` certificates stay permanently valid. Hit-ranked Tier-3 tables live separately in `extended_tables.txt` (`2,000` tables).
5. **Certificate-backed soundness:** `limb-prove` (`prove_tree`, `TreeProver`, `Queue`, `close`) must never report `Divergent` without an independently Lean-verifiable certificate. Heuristic `Status::Cycle` is never promoted to proven divergence. No per-LID lookup hacks.
6. **Zero-sorry Lean 4.37.0 kernel (`lean-toolchain`):** All 81 `.lean` files (`16` root + `65` `lean/Theory/*`) must compile with `0` warnings, zero forbidden constructs (`sorry`, `axiom`, `unsafe`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `native_decide`, `partial`), and all 382 audited theorems must depend only on `[propext, Classical.choice, Quot.sound]`.
7. **Hard file size cap (`< 1,000` physical lines):** Every `.rs`, `.py`, `.lean`, and `.ps1` file (excluding `target/`, `.lake/`, `__pycache__/`) must stay strictly under 1,000 physical lines. Split cohesive submodules before crossing it.

---

## 2. Frozen Wire & API Contracts

| Surface | Scope | Contract |
|---|---|---|
| **Frozen Rust APIs (`Plim` consumers)** | `limb-codec`, `limb-eval`, `limb-prove`, `limb-index` | `Node`, `Rank`, `DagTerm`, `dag_to_nodes`, `Engine::{normalize, normalize_tree, normalize_dag_tree, symbolic_tree}`, `TreeProver`, `prove_tree`, `prove_normal_demand_nodes`, `golf_tree`, `GolfResult::link_steps`. |
| **`limb-rpc-1`** | Persistent NDJSON stdio server (`limb rpc`) | Harmonized with `pimp-rpc-1`: `0` floats, base-10 `BigUint` strings, unified errors (`parse_error`, `invalid_request`, `method_not_found`, `invalid_params`, `internal_error`), dual budget aliases (`max_steps`/`steps`, `max_nodes`/`nodes`, `max_work`/`work` where primary `null` falls back to alias), `version` includes `project`/`repository`/`formats`. See [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md). |
| **`limb-blind` (opt-in)** | Excluded crate `crates/limb-blind` | Accelerates canonical compiled `Blind` PIDs & `peid-to-lid` Church CPS terms via `BlindSession`, with strict 2-binder Church guards (`I != 1`), `BitBudget`/step/node caps (`outcome.steps <= limits.steps`), `wasm32`-clean, and transparent fallback to `limb-eval`. Switch local vs GitHub deps with `scripts/switch_blind_deps.ps1`. |
| **`BlcVerify.lean` & `limb_verify.exe`** | 17 streaming modes + 40 BLC cert tags | `certs`, `links`, `routes`, `blc` (`--jobs N --sorted`; `BN`/`B`/`BH`/`BR`/`BP`/`BA`/`BS`/`BU`/`BNR`/`BI`/`BInd`/`BC`/`BIx`/`BT2`/`BT`/`BE`/`BW`/`BLI`/`BCTL`/`BRy`/`BIP`/`BTM`/`BHR`/`BWM`/`BExp`/`BEndo`/`BBL`/`BDem`/`BPT`/`BCL`/`BSF`/`BKP`/`BEta`/`BDN`/`BKAlg`/`BKS`/`BAR`/`BPDS`/`BKC`/`BLIP`), `schemes`, `memory`, `patterns`, `rates`, `intersections`, `unitaries`, `indschemes`, `countermarks`, `indexedmarks`, `towers2`, `lambdai`, `ctl`, `relay`. |
| **`NL-classes-1` & `limb-counter-ir-1`** | Binary mmap class index & empirical counter IR | Little-endian mmap reader in `python/limb/classes.py`; empirical counter-IR JSON (`"proof_status": "empirical_fit"`) in `limb extract-ir`. |

---

## 3. Standard Agent Workflow & Verification Runbook

1. **Orient first:** Read `AGENTS.md`, [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), and [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) before modifying code. Never modify sibling repositories (`../Blind`, `../Plim`) from a `Limb` task.
2. **Run all verification gates before committing** (PowerShell 5.1 has no `&&`; use `;` and check `$LASTEXITCODE`; clear `$env:RUSTC_WRAPPER = ''` before `cargo`):

```powershell
$env:RUSTC_WRAPPER = ''

# 1. Full fast gate: Python oracle + 35 Python tests, fmt, clippy -D warnings,
#    wasm32 (6 core + conditional limb-blind), fast-test Rust tests (-Release for LTO), < 1000 LOC cap
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Rebuild native Lean 4.37.0 verifier (target\lean\limb_verify.exe) + Theory suite
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory

# 3. Full Lean 4.37.0 audit: 81/81 static scan + zero-warning compile + 382/382 #print axioms
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 4. Rebuild optional PyO3 extension (`limb._native`, 68 symbols) when Rust APIs or version change
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```

3. **Targeted differential fuzzers (`< 5 s` in `--release`):**
```powershell
cargo test --release -p limb-prove --test fuzz_invariants
cargo test --release -p limb-cli --test fuzz_workspace
$env:PYTHONPATH = "$PWD\python"; python -m unittest tests\test_fuzz_differential.py -v
```

4. **Known open frontiers (do not hack per-LID):** `[0, 100M)` is `0` open; `[0, 200M)` is `0` open; `[0, 500M)` has `22` open; `[0, 1B)` has `63` open; `BLC 4..=43` is `0` open; `BLC 44` has `1` open (`LID 273275001`); `BLC 45` has `14` open; `BLC 46` has `30` open. Check [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) before attacking `Ω_λ < 129/1024`.
5. **Style & commits:** Write all code, comments, ADRs, and docs in concise technical English. Update [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) only with locally measured numbers.
