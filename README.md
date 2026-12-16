# Limb-TILC (`v1.0.1`)

`Limb-TILC` (repository: [`github.com/bVidDa/Limb`](https://github.com/bVidDa/Limb), Python package: `limb-tilc`) is a pure-$\beta$ untyped $\lambda$-calculus engine without $\eta$-conversion. It defines the exact bijection `nuevo-lambda` ($\mathbb{N} \leftrightarrow \Lambda_{\text{closed}}$) alongside Tromp's Binary Lambda Calculus (BLC), compiles normal-order reductions into exact affine progressions $a + b q \to_\beta c + e q$, and certifies termination, divergence, and Algorithmic Information Theory (AIT) bounds in Lean 4.37.0 with zero floating-point arithmetic in core crates.

## Verified Results

| Benchmark / Theorem | Result | Reproducible Command | Formal Verification |
|---|---|---|---|
| **BLC exhaustive census (`4..=42` bits)** | `978,614,437 / 978,614,437` closed (**`0` open**; `975,085,570` normal, `3,528,867` divergent) in `220.4 s`; closes `BBλ(40) > 2^^^17`, `BBλ(41) > 2^(2^134)`, `BBλ(42) > 2^^^17` | `limb ait census 4 42 --certs target\blc42.certs` | `3,528,867 / 3,528,867` certs verified in [`lean/BlcVerify.lean`](lean/BlcVerify.lean) + [`lean/Theory/SelfIter.lean`](lean/Theory/SelfIter.lean) |
| **Chaitin's $\Omega_\lambda$ (`max_bits = 42`, `Q0.128`)** | Exact zero-float interval **`[0.12573846597, 0.12597943533]`** (width `0.000240969`); proves $\Omega_\lambda > 515/4096$ (`12`-bit) and $> 65923/524288$ (`19`-bit) | `limb ait omega --max-bits 42` | 4-module [`lean/OmegaVerify.lean`](lean/OmegaVerify.lean) (`52` kernel theorems, exact `K_closed` to 1 ULP) |
| **First Billion `[0, 1B)` LID frontier** | `[0, 100M)`: **`0` open** (`15.67 s` prove + Lean); `[0, 200M)`: **`2` open**; `[0, 500M)`: **`66` open**; `[0, 1B)`: **`197` open** (`99.9999803 %` closed) | `limb prove --census 100000000 --dir target\c100m` | [`lean/Verify.lean`](lean/Verify.lean) + 14-mode `limb_verify.exe` ([`lean/Audit.lean`](lean/Audit.lean)) |
| **Strong normal-order evaluation** | `14.51 ms` min / `14.95 ms` median on `1,197` `strong-reduction-tests` cases (`9.3×` faster than `blam`, `5.0×` faster than `tromp/AIT`) | `limb bench --corpus <path>` | Differential parity against [`python/limb/oracle.py`](python/limb/oracle.py) |
| **Lean 4.37.0 kernel audit** | **`37 / 37` modules**, **`219 / 219` theorems**, `0` warnings, `0` `sorry`, standard axioms only (`35.7 s`) | `scripts\audit_all_lean.ps1` | [`lean/Audit.lean`](lean/Audit.lean) |

## Ecosystem

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.5.1) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1          │
│  Pure-β functions + loops fused into Blind PIDs & Limb LIDs · Lean 4    │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.0.1)              │  │  Limb-TILC  (v1.0.1)            │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · La Gran Tabla · ITS  │  │  BLC 4..=42 · Ω_λ · BB_λ · Golf │
│  GF(2)/MCM · MCP · WASM · Lean 4   │  │  limb-rpc-1 · 5 deps · Lean 4   │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

The 6 core crates (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) are `wasm32-unknown-unknown` clean and depend on exactly 5 external crates (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`), with zero dependency on `Blind` or `Plim`. The optional bridge crate [`crates/limb-blind`](crates/limb-blind) is excluded from the root workspace so standalone clones of `Limb` build without sibling repositories.

## Quickstart

```powershell
# 1. Standalone quality gate (Python oracle + 35 Python tests, fmt, clippy -D warnings,
#    6-crate wasm32 check, 219+ release Rust tests, < 1000 LOC cap)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Full Lean 4.37.0 kernel audit (37 modules, 219 theorems, 0 warnings) + native verifier
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 3. Build and run the CLI
cargo build --release -p limb-cli
.\target\release\limb.exe eval --lam "pow (succ (succ zero)) (succ (succ (succ zero)))" --prelude --json
.\target\release\limb.exe prove --lam "(\x. x x) (\x. x x)" --json
.\target\release\limb.exe ait omega --max-bits 32
.\target\release\limb.exe golf --lid 11022 --metric lid --synth-stop 7000
'{"id":1,"method":"version"}' | .\target\release\limb.exe rpc

# 4. Optional: build the 68-symbol PyO3 extension (`limb._native`)
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```

## For AI Agents

Start with [`AGENTS.md`](AGENTS.md) (invariants, verification runbook, and guardrails) and [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) (verified structural walls so you do not repeat closed lines of attack). For programmatic tool use, launch `limb rpc` (persistent NDJSON server, protocol `limb-rpc-1`, `< 0.1 ms` per warm call, zero floats, base-10 `BigUint` strings) documented in [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md).

## Documentation

| File | Scope |
|---|---|
| [`AGENTS.md`](AGENTS.md) | Sacred invariants, frozen wire contracts, verification runbook, and agent rules |
| [`CHANGELOG.md`](CHANGELOG.md) | Concise version history through `v1.0.1` |
| [`docs/FORMAT.md`](docs/FORMAT.md) | Exact `nuevo-lambda` (`GAMMA = 8`) bijection, Elias-gamma, and BLC spec |
| [`docs/SEMANTICS.md`](docs/SEMANTICS.md) | Strong normal-order pure-$\beta$ reduction without $\eta$ and step accounting |
| [`docs/BLC43.md`](docs/BLC43.md) | Typed beta reducts in the BLC census and proof references for 14 programs at 43 bits |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Acyclic 6-crate graph, excluded bridges (`limb-py`, `limb-blind`), and 37-file Lean layout |
| [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) | `limb-rpc-1` NDJSON schema, `limb-py`, `limb-blind`, `limb-counter-ir-1`, and Lean CLI |
| [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) | Measured benchmarks, `limb-blind` speedups, and verification gate metrics |
| [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) | Verified dead ends (`Ω_λ < 129/1024` static/affine wall; root-workspace optional `blind-*`) |

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE) at your option. Copyright (c) 2026 David Beteta.
