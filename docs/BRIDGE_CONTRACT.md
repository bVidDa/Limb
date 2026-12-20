# `Limb-TILC` Bridge & SDK Contract (`v1.2.0` / `limb-rpc-1`)

Versioned interoperability contract governing all external machine-readable surfaces of `Limb-TILC` ([`github.com/bVidDa/Limb`](https://github.com/bVidDa/Limb)):
- **Python native extension**: `limb._native` (`crates/limb-py` `v1.2.0`, PyPI `limb-tilc`, 68 exported symbols)
- **Persistent NDJSON server**: `limb rpc` (protocol `limb-rpc-1` over `stdin`/`stdout`)
- **One-shot CLI JSON & prelude flags**: `--json` and `--prelude` on `eval`, `codec`, `golf`, `prove`, `ait`
- **Pure-β functional prelude**: `limb_codec::prelude` (`PRELUDE_LAM`, `MAX_PRELUDE_NODES = 1_000_000`)
- **Frozen Rust Layer-3 APIs (`v0.9.0`)**: `limb_codec::dag_to_nodes`, `limb_prove::tree::TreeProver`, `limb_index::golf::GolfResult::link_steps`
- **Opt-in standalone `Blind` acceleration bridge (`v0.9.0`)**: `crates/limb-blind` (excluded standalone crate; see [`docs/DEAD_ENDS.md`](DEAD_ENDS.md))

---

## 1. Core Soundness Invariants

1. **Pure β-reduction only (zero η-conversions):** Every evaluator, compressor (`limb golf`), prelude binding, and encoder preserves exact β-equivalence without η.
   - `decode_church` strictly rejects η-contracted `I = \x. x`; Church `1` is exclusively `\f x. f x`.
   - `pow = \b e f x. e b f x` and `mul = \m n f x. m (n f) x` are η-expanded in `PRELUDE_LAM` so `pow b zero` and `mul m zero` normalize to exact 2-binder Church numerals under pure β.
2. **Certified divergence only:** Neither `limb prove`, `prove_tree_*`, `TreeProver::prove`, nor `limb rpc` (`prove`) ever converts evaluator `Status::Cycle` into `"divergent"`. A `"divergent"` verdict is emitted **if and only if** an independently Lean 4.37.0-verifiable `TreeCert` is produced.
3. **Zero `u64` ceiling on BLC / `.lam` paths:** Arbitrary-size closed terms (`> 43`-bit, `> 60`-bit, `> 200`-bit BLC) operate directly on preorder `&[Node]` slices without LID rank conversion.

---

## 2. Exact Arithmetic & Serialization Wire Rules

| Domain | Rust Type | `limb-py` Type | JSON (`limb rpc` / `--json`) |
| --- | --- | --- | --- |
| Arbitrary-precision natural | `BigUint` | exact Python `int` | base-10 JSON string (`"38127987424941"`) |
| Bijective rank (LID) | `Rank` (`u64` / `BigUint`) | exact Python `int` | base-10 JSON string (`"441"`) |
| `Q0.128` fixed-point fraction | `u128` (`v / 2^128`) | exact Python `int` | base-10 JSON string |
| Small counters / bit widths | `u64` / `usize` | Python `int` | JSON integer |
| Exact decimal/binary views | `String` | Python `str` | JSON string (`"0.001000..."`) |

- **Zero floating-point fields** appear in any AIT (`census`, `bb`, `omega`, `solomonoff`), `golf`, or `prove` output.
- **IEEE-754 safety:** All `BigUint`, `u128`, and `Rank` values are serialized as base-10 JSON strings so JavaScript/JSON clients never lose precision above `2^53 - 1`.
- **Dual numeric input:** JSON requests accept **both** JSON integers (`441`) and base-10 strings (`"441"`) for `lid`, `u64`, `usize`, and `BigUint` fields.
- **Parser guard:** `crates/limb-cli/src/json.rs` implements zero-dependency RFC-8259 parsing with `MAX_JSON_DEPTH = 64` and verbatim numeric lexemes (`JsonValue::Num(String)`).

---

## 3. Pure-β Functional Prelude & Encodings

All encoders in `limb_codec::prelude` enforce `MAX_PRELUDE_NODES = 1_000_000` and operate iteratively in O(N) time with zero recursion (`wasm32-unknown-unknown` clean):

| Type | Pure-β Encoding | Notes |
| --- | --- | --- |
| `bool` | `true = \x y. x` (`0000110`), `false = \x y. y` (`000010`) | Exact 2-binder Church booleans |
| `church` | `n = \f x. f^n x` (`2n + 1` nodes) | `0 = \f x. x`; `decode_church` rejects `I = \x. x` |
| `pair` | `pair a b = \f. f a b` | Validates closedness of both components on encode & decode |
| `list` | `nil = \x y. y`, `cons h t = \f. f h t` | Single-pass O(total_nodes) BLC Scott/pair list |
| `bin_nat` | LSB-first `list` of `bool`: `0 = nil`, `b_i` at index `i` (`4·bits + 1` nodes) | **Boolean-consistent polarity: `0 = false`, `1 = true`** |

> **Polarity note (`BinNat` vs. Tromp `uni.lam`):** John Tromp's `uni.lam` bit-stream I/O uses *inverted* bit polarity (`0 = \x y. x`, `1 = \x y. y`). `limb`'s `BinNat` deliberately uses boolean-consistent polarity (`0 = false = \x y. y`, `1 = true = \x y. x`) so `BinNat` bits compose directly with `PRELUDE_LAM` boolean combinators (`if`, `and`, `or`, `not`). For example: `0 -> nil`, `1 -> [true]`, `2 -> [false, true]`.

### `PRELUDE_LAM` (30 Bindings)

- **Combinators (8):** `I`, `K`, `S`, `B`, `C`, `W`, `Y`, `Z`
- **Booleans (6):** `true`, `false`, `if`, `and`, `or`, `not`
- **Pairs (3):** `pair`, `fst`, `snd`
- **BLC Lists (5):** `nil`, `cons`, `null`, `head`, `tail`
- **Church Numerals (8):** `zero`, `succ`, `add`, `mul`, `pow`, `pred`, `sub`, `iszero`

`parse_lam_with_prelude(src)` parses `src` **first** (preserving exact 1-based user `line:col` errors and rejecting out-of-scope De Bruijn indices before wrapping), computes free variables of the parsed user term, and prepends **only** transitively referenced bindings from `PRELUDE_LAM` (zero overhead on closed terms).

---

## 4. Python Native Extension (`limb-py v1.2.0`, 68 Symbols)

Build with `python scripts/build_py.py`. `limb.__version__ == limb.native.__version__ == "1.2.0"`. If `_native` is absent, `import limb` degrades gracefully with `limb.native is None`.

- **GIL release:** Every compute-heavy native call runs inside `py.allow_threads(...)`.
- **Strict extractors:** `PyRank`, `StrictU64`, and `StrictBigUint` reject `bool` (`TypeError`), negative ints (`ValueError`), and out-of-range `u64` (`OverflowError`).
- **v0.4.0 Core (36 symbols):** `Prepared`, `blc_to_lid`, `lid_to_blc`, `normalize_blc`, `normalize`, `step`, `reduce_at`, `successors`, `tree`, `normalize_dag`, `bench`, `interval`, `scan`, `first_steps`, `counts`, `CompiledFamilies`, `catalog`, `CompactNormal`, `Symbolic`, `normalize_compact`, `first_compact`, `classify_compact`, `analyze_symbolic`, `prove_divergence`, `prove_normal`, `search_route`, `prove_range`, `rigid_destination`, `rigid_destinations`, `meetings`, `InverseIndex`, `best_expansion`, `best_expansions`, `synth_search`, `search_normals`, `normal_routes`.
- **v0.5.0 Additions (32 symbols):**
  - Metadata (1): `__version__`
  - Lambda & Prelude (17): `parse_lam`, `parse_lam_prelude`, `format_lam`, `format_db`, `boxchar`, `blc_bit_len`, `ast_nodes`, `encode_church`, `decode_church`, `encode_bool`, `decode_bool`, `encode_bin_nat`, `decode_bin_nat`, `encode_pair`, `decode_pair`, `encode_list`, `decode_list`
  - AIT (4): `ait_census`, `ait_bb`, `ait_omega`, `ait_solomonoff`
  - Golf (3): `golf_lam`, `golf_blc`, `golf_lid`
  - Arbitrary-term & Stage-5 Provers (7): `prove_tree_blc`, `prove_tree_lam`, `find_pattern`, `find_rate`, `find_unitary`, `synth_safe`, `demand_eval` (last 5 accept either `StrictU64` LID or BLC `str` with zero `u64` ceiling on the BLC path).

---

## 5. Persistent NDJSON Server (`limb rpc` / `limb-rpc-1`)

Launch `limb rpc`. Send one UTF-8 JSON object per newline on `stdin`; receive one single-line JSON response flushed per request on `stdout`. Empty lines are ignored. `RpcSession` keeps `Engine`, `Scratch`, `RouteArena`, and curated `Plan` warm across calls (`< 0.1 ms` per warm request).

### Envelopes

```json
// Request
{"id": 1, "method": "eval", "params": {"lam": "pow (succ (succ zero)) zero", "prelude": true, "decode": "church"}}

// Success Response
{"id": 1, "ok": true, "protocol": "limb-rpc-1", "result": {"mode": "auto", "status": "normal", "steps": 7, "blc": "00000111010", "lam": "\\a b. a b", "lid": "46", "decoded": "1"}}

// Error Response
{"id": 1, "ok": false, "protocol": "limb-rpc-1", "error": {"code": "invalid_params", "message": "..."}}
```

Error codes (`limb-rpc-1` ↔ `pimp-rpc-1` unified set): `parse_error`, `invalid_request`, `method_not_found`, `invalid_params`, `internal_error`.

Dual budget parameter aliases: `steps`/`max_steps`, `nodes`/`max_nodes`, and `work`/`max_work` are accepted across `eval`, `prove`, `golf`, and `ait`. A `null` value on the primary key (`max_*`) falls back to the short alias (`steps`/`nodes`/`work`), and when both are absent or `null` the default is used.

### Method Schemas

1. **`ping`**
   - Params: `{}`
   - Result: `{"pong": true}`
2. **`version`**
   - Params: `{}`
   - Result: `{"project": "Limb-TILC", "repository": "Limb", "sdk_version": "1.2.0", "crate_version": "1.2.0", "protocol": "limb-rpc-1", "format": "nuevo-lambda", "formats": ["nuevo-lambda"], "max_blc_bits": 130}`
3. **`eval`**
   - Params: exactly one of `lam` (str), `blc` (str), `lid` (int|str); optional `prelude` (bool, `false`), `mode` (`"auto"|"dag"|"compact"|"symbolic"`, `"auto"`), `steps` (`4096`), `nodes` (`100000`), `work` (`320000`), `context` (`0`), `decode` (`"church"|"bool"|"bin_nat"`).
   - Result (`auto`): `{"mode":"auto","status":"normal"|"steps"|"nodes"|"cycle","steps":u64,"blc"?:str,"lam"?:str,"lid"?:str,"decoded"?:str|bool|null}`.
   - Result (`dag`): `{"mode":"dag","steps":u64,"nodes":u64,"terms":usize,"work":usize,"hits":usize}`.
   - Result (`compact`): `{"mode":"compact","method":str,"rules":usize,"nodes":str,"nodes_bits":u64,"binders":str,"height":str,"steps":str|null,"work":usize}`.
   - Result (`symbolic`): `{"mode":"symbolic","symbol":str,"work":usize}`.
4. **`prove`**
   - Params: exactly one of `lam`, `blc`, `lid`; optional `prelude` (`false`), `steps` (`4096`), `nodes` (`100000`), `dev_rounds` (`3`), `work` (`320000`), `deep` (`false`).
   - Result: `{"blc":str,"status":"normal"|"normal_symbolic"|"normal_compact"|"divergent"|"unknown", ...}`
     - `normal`: `steps`, `nf_blc`, `nf_lam`, `cert_kind` (`"normal"|null`), `cert` (`"BN ..."|null`)
     - `normal_symbolic`: `symbol`, `work`
     - `normal_compact`: `method`, `rules`, `nodes` (str), `binders` (str), `height` (str), `steps` (str|null), `work`
     - `divergent`: `cert_kind`, `cert` (self-contained `BlcVerify.lean` payload)
5. **`golf`**
   - Params: exactly one of `lam`, `blc`, `lid`; optional `prelude` (`false`), `metric` (`"blc"|"lid"|"rank"|"nodes"`, where `"rank"` is an alias for `"lid"`), `enable_au` (`false`), `synth_stop` (`8192`).
   - Result: `{"metric", "strategy", "input_lid", "best_lid", "metric_before", "metric_after", "saved", "blc_before", "blc_after", "nodes_before", "nodes_after", "best_blc", "best_lam", "link"}`.
6. **`codec`**
   - Params: one of `lam`, `blc`, `lid`, `church` (int|str), `bool` (bool), `bin_nat` (int|str); optional `prelude` (`false`), `context` (`0`), `diagram` (`false`), `style` (`"standard"|"alt"`), `charset` (`"unicode"|"ascii"`).
   - Result: `{"blc", "lam", "db", "lid", "blc_bits", "ast_nodes", "church", "bool", "bin_nat", "diagram"?}`.
7. **`ait`**
   - Params: `op` (`"census"|"bb"|"omega"|"solomonoff"`), plus `min_bits`/`max_bits`/`top_k`/`steps`/`nodes`/`emit_certs`.
   - Result: identical JSON structures to `--json` on `limb ait <op>`, with every `BigUint` and `Q0.128` field as a base-10 string and `total_beta_steps` summed in exact `u128`. On CLI `limb ait census --certs <path> --json`, the huge `certs_text` blob is omitted in favor of `certs_file` and `certs_count` metadata.
   - Solomonoff accepts `4..=127` bits for its Q0.128 weights. Values outside this range produce an invalid-parameter error.
   - For census and BB, `max_nf_bits`, `bb_bits` and `cumulative_max` are decimal strings (Python integers) when materialized. An unmaterialized size is `null` (Python `None`), with an additional `<field>_bound` string when a symbolic bound is available, e.g. `"bb_bits_bound":">2^^^17"`. Do not coerce missing sizes to zero. A witness size alone does not establish optimality when candidates remain unresolved.
   - Decimal and binary Omega lower and upper views round outward. The Q0.128 fields remain the exact endpoints.

---

## 6. One-Shot CLI `--json` and `--prelude` Flags

All one-shot `--json` commands emit the exact same single-line JSON payloads as `limb rpc`:

```text
limb eval  --lam "pow (succ (succ zero)) zero" --prelude --json
limb codec --from-lam "add (succ zero) zero" --prelude --json
limb golf  --lam "(\x. x) (\y. y)" --json
limb prove --lam "(\x. x x) (\x. x x)" --cert omega.cert --json
limb prove --blc-file open44.txt --deep --certs closed44.certs --json
limb ait   census 4 20 --json
limb ait   extract-certs blc43.certs --filter holdouts.txt --out subset.certs --json
limb ait   bb 4 20 --json
limb ait   omega --max-bits 24 --json
limb ait   solomonoff 18 --top 10 --json
```

---

## 7. Lean 4.37.0 Certificate Verification Commands

Every certificate emitted by `limb prove`, `limb golf`, `limb-py`, or `limb rpc` is independently checkable by the native Lean 4.37.0 verifier compiled via `scripts\verify_lean.ps1` (`target\lean\limb_verify.exe`):

```powershell
# Build target\lean\limb_verify.exe (29 linked modules, 17 modes, 0 warnings)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1

# Arbitrary BLC / .lam certificates (BN, T+B, BH, BR, BP, BA, BS, BU, BNR, BI, BInd, BC, BIx, BT2, BT, BE, BW, BLI, BCTL, BRy)
.\target\lean\limb_verify.exe blc omega.cert [expected] [--jobs N] [--sorted]

# Pure-beta compression certificates (<left> <right> <path_left> <path_right>) from limb golf
.\target\lean\limb_verify.exe links golf.cert <count> <limit>

# LID table & periodic development certificates (T + C) from prove_divergence / synth_safe (safe)
.\target\lean\limb_verify.exe certs certs.txt <limit> <expected>

# Head/recurrence routes (H / R) from search_route
.\target\lean\limb_verify.exe routes routes.txt <limit> <expected>

# Stage-5 / last-frontier Theory checkers (duplicate-LID guarded)
.\target\lean\limb_verify.exe patterns      patterns.txt <expected> # find_pattern
.\target\lean\limb_verify.exe rates         rates.txt <expected>    # find_rate
.\target\lean\limb_verify.exe unitaries     unitaries.txt <expected># find_unitary (U / N)
.\target\lean\limb_verify.exe intersections inter.txt <expected>    # synth_safe (inter)
.\target\lean\limb_verify.exe schemes       schemes.txt <expected>  # parametric schemes
.\target\lean\limb_verify.exe lambdai       lambdai.txt <expected>  # non-erasing Lambda-I
.\target\lean\limb_verify.exe ctl           ctl.txt <expected>      # CPS Krivine-Full CTL
.\target\lean\limb_verify.exe relay         relay.txt <expected>    # Relay divergence
```

---

## 8. Frozen Rust Layer-3 APIs & Opt-In `limb-blind` Bridge (`v0.9.0`)

### Core Workspace APIs (`Plim` / Layer-3 Consumers)
- `limb_codec::dag_to_nodes(dag: &[DagTerm], context: u64, max_nodes: u64) -> Option<Vec<Node>>` — iterative, stack-safe, `wasm32`-clean unfolding from topologically ordered `DagTerm` slices to compressed preorder `Node` tapes with `max_nodes` cap.
- `limb_prove::tree::TreeProver` (`new()`, `Default`, `prove(&mut self, input: &[Node], opts: &TreeProveOpts) -> TreeProof`, `ARENA_RESET_CALLS = 2_048`) — amortized warm 8-stage prover with 1:1 parity against `prove_tree`; also backs `RpcSession` in `limb-cli`.
- `limb_index::golf::GolfResult::link_steps(&self) -> u64` — exact β-step count across both sides of the 4-field `Links.lean` certificate (`<src> <dst> <lhs_steps> <rhs_steps>`).

### Standalone Opt-In Bridge (`crates/limb-blind`)
Excluded from the root workspace (`exclude = ["crates/limb-py", "crates/limb-blind"]`) so standalone `Limb` builds without sibling `../Blind` and preserves root `Cargo.lock`'s exact 5 direct external dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`).
- **Exports:** `BlindSession`, `EvalOutcome`, `CompiledPid`, `recognize_compiled_pid`, `try_eval_compiled_pid`, `BitBudget`, `PoolConfig`.
- **Soundness:** strict 2-binder pure-β Church numeral validation (rejects `I = \x. x`, open terms, non-numerals), strict step-budget enforcement across multi-tick, nested PID calls, bridged wrappers, and continuations (`outcome.steps <= limits.steps`), projection-aware output materialization under `limits.nodes` and `BitBudget`, and transparent fallback to `limb_eval::Engine::normalize_tree` with `accelerated: false`. Zero floats, `wasm32-unknown-unknown` clean.
