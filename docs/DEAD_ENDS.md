# Dead Ends & Verified Walls

This document records technical approaches that were investigated, measured against exact walls, and intentionally abandoned so future work does not repeat them without new leverage. For full quantitative evidence on the sole open 44-bit term (`LID 273275001`), see [`docs/HOLDOUT_44.md`](HOLDOUT_44.md).

---

## 1. Pushing Chaitin's `Ω_λ` Upper Bound Below `129/1024` via Static `Trap.Safe` / Affine Grammars (`R_v8`) or `43..45`-Bit Census
- **Attempt:** Certify `Ω_λ < 129/1024 = 0.1259765625` (`9 → 12` binary digits) by extending `R_v7` with static `Trap.Safe` / erasing-affine rules or pushing exhaustive census to `43..45` bits.
- **Exact wall:** Boltzmann sampling (`M = 80,000`, `n ∈ [43, 200]`) puts true `div_tail(>42) = 10.597 ± 0.484 × 10^-6` (`Ω_λ ≈ 0.12597427`, `~4.7σ` below `129/1024`), requiring `div_tail(>42) >= 8.304396 × 10^-6` (`78.4 %`). However, `100 %` of `rDivRows` saturates at `6.820 × 10^-6` (`64.4 %`), an oracle combining `rDivRows` + top-60 tables + all erasing/affine (`<= 1` occ) redexes caps at `8.242 × 10^-6` (`77.8 %`), concrete Lean-sound `R_v8` adds only `0.12–0.17 × 10^-6`, and each extra census bit adds `~0.10 × 10^-6` at `~2×` cost.
- **Condition to reopen:** Certify a **duplicating complete-development (`dev1`/`dev2`)** divergent grammar in `OmegaDivVerify.lean` (whose measured ceiling crosses the threshold at `8.464 × 10^-6`, `79.9 %`).

## 2. Declaring `blind-*` as an `optional = true` Path Dependency in the Root `Limb` Workspace
- **Attempt:** Integrate `Blind` via `optional = true` path dependencies (`default = []`) in root `Cargo.toml`.
- **Exact wall:** Cargo unconditionally resolves every `[dependencies]` path entry during metadata/lockfile resolution even when disabled, breaking standalone checkouts without `../Blind` and injecting `Blind`'s transitive dependencies into root `Cargo.lock` (violating `Limb`'s 5-dep core rule).
- **Resolution / reopen:** Keep `crates/limb-blind` as an excluded standalone workspace (`exclude = ["crates/limb-py", "crates/limb-blind"]`); reopen only if `blind-*` crates are published with zero transitive impact and core policy changes.

## 3. Closing `273275001` via Finite `SELF-COVER` or a Fixed-Arity 1-Parameter `W^[k]` Wrapper
- **Attempt:** Prove `LID 273275001` diverges via finite Böhm/Krivine `SELF-COVER` or a constant-arity (`arity = 11`) 1-parameter wrapper `W^[k]` across rigid-variable scales `fv = 1, 2, 3, ...`.
- **Exact wall:** Pushing the raw-Krivine-verified macro-clock to **`4.832 × 10^28` megas (`> 7.924 × 10^34` shortcut depths ≈ `3.7 × 10^36` greedy depths, `L60`)** yields `HIT_LEAF = 0`, `self_covers = 0`, bit-for-bit frozen `ch[0..3]` across `44/44` checkpoints, stable `FRESH = 537` (`2256/2256` identical `OutNode`s between Scale 2 and Scale 3), and a verified **`11 → 11 → 19` arity jump** caused by the `[T13, T13] → [T14, T14]` slot flip (`M_S3 / M_S2` is `76.5×` larger than `M_S2 / M_S1`). See [`docs/HOLDOUT_44.md`](HOLDOUT_44.md).
- **Condition to reopen:** Formulate a **2-parameter growing-arity `(scale k, arity m)`** inductive invariant in Lean 4.

## 4. Sensible $\lambda$-Models ($D_\infty$, $T^\omega$, $D_A$, $D_n$) on Solvable $\lambda I$ Divergers
- **Attempt:** Refute `273275001`, `F @ H`, `44#12`, `44#13`, `H H`, `W_22`, `A L(A A) B`, or `(A A) @ (A A)` using finite projections of Scott's $D_\infty$, Plotkin's $T^\omega$, Engeler's $D_A$, or sensible filter models.
- **Exact wall:** Exact Krivine HNF reduction confirms all of these terms are **solvable** (`273275001` reaches HNF at `1,002,616` transitions, `129,098` outer lambdas, arity `15`). By Wadsworth's Theorem, $\llbracket M \rrbracket \neq \bot$ in **every** sensible $\lambda$-model, making refutation mathematically impossible in this model class (see [`docs/HOLDOUT_44.md`](HOLDOUT_44.md#3-exact-impossibility--obstruction-theorems)).
- **Condition to reopen:** None for solvable targets — use strict full-$\beta$ $\lambda I$ semantics (`PreTrap`, non-idempotent `Rel`, or `BohmLoop`).

## 5. RFC Match-Bounds on Non-Right-Linear Copying `R_SN`
- **Attempt:** Apply right-hand-side forward closures (RFC Match-Bounds) to prove strong normalization of the 8-rule pure-$\beta$ observer TRS `R_SN` (which is exact for pure-$\beta$ SN on `{F, H, B}` terms).
- **Exact wall:** Rule `(R_F)` `app(F, x) -> app(x, app(x, app(H, x)))` is **non-right-linear** (duplicates `x` three times), violating the right-linearity soundness condition of RFC Match-Bounds. Empirically, the known diverger `G_1 G_1` stays bounded at match-height `3` across `2,500` nodes in `R_SN`, confirming unsoundness.
- **Condition to reopen:** Only via match-bound extensions explicitly proved sound for copying/non-right-linear TRSs (or after linearizing `R_F` under semantic labeling).

## 6. Proving Pure-$\beta$ Normalization of `273275001` via Weak 3-Rule TRS `R_FHB` Termination
- **Attempt:** Reduce pure-$\beta$ normalization of `F F` (`273275001`) to termination of the orthogonal, non-erasing 3-rule combinator TRS `R_FHB` (`B x y z -> x (y z)`, `H x y -> x (B y)`, `F x -> x (x (H x))`).
- **Exact wall:** Weak `R_FHB` **terminates in 12 WHNF (51 DAG) steps on `F F`**, AND **terminates in 2 WHNF steps on the known pure-$\beta$ diverger `G G = (H F) (H F)`** (16 WHNF steps even on `G G x0..x5`). Meanwhile, weak `R_FHB` diverges on `F (B F) F` (`> 50,000` WHNF steps), ruling out global termination proofs as well. Strong reduction under partial applications of `B` and `H` (captured by the 8-rule `R_SN`) is strictly required (see [`docs/HOLDOUT_44.md`](HOLDOUT_44.md)).
- **Condition to reopen:** Work exclusively in the exact 2-way strong observer TRS `R_SN` (or defunctionalized `R_AB` with observer feedback `E(w) -> act#(w, X)`).

## 7. Root-Only GAL Sharing-Graph Cycle Hashes on $\lambda K$ Nets
- **Attempt:** Detect non-termination across the `153` unique `v1.2.0-rc2` survivors (`115` $\lambda K$, `38` $\lambda I$) by hashing the root-reachable component of an eager Gonthier–Abadi–Lévy sharing graph (`canonical_graph_signature`, `cycle_every = 10`).
- **Exact wall:** All `17 / 17` reported `EXACT_GRAPH_CYCLE` hits were **false positives on $\lambda K$ terms** (`beta: k → k+1`). On $\lambda K$ nets, `Era` nodes disconnect garbage components; while eager GAL reduces active pairs inside disconnected garbage, the root-reachable component stays unchanged across ticks, triggering a spurious cycle match. Re-running all `17` with `cycle_every = 0` showed continued active reduction (`beta = 211 .. 97,919`).
- **Condition to reopen:** Restrict root-only graph-isomorphism cycle checks strictly to $\lambda I$ nets (zero `Era`), or explicitly garbage-collect unreachable components / hash all live components before comparing states.

## 8. `BLC 44` Local-Invariant Shortcuts (`Audit12`/`Bad16`) & `BDagNorm` on Open Frontier
- **Attempt:** Generalize `aOf v` stack properties unconditionally across arbitrary $\lambda I$ trees to separate `159.blc` from `125.blc` (Codex 1 Rounds 12–16), or close remaining terms in the `95`-open `BLC 44–46` / `[0, 1B)` frontier with hash-consed DAG normalization (`BDagNorm`, tag `BDN`).
- **Exact wall:** `Bad16` constructs an explicit $\lambda I$ counterexample `D = λz. z H (A H)` with `NF(f₀ (D X))` and `¬NF(f₀ (D (f₀ (D X))))`, falsifying naive unconditional generalization; nine experimental `Edge`-descent searches (`1,677,334` expansions, `21,672,625` ancestor checks) found `0` complete `V` cycles. Separately, `BDagNorm` is retained in `Limb` for sharing-heavy normalizers (e.g. `B^256`) but closes `0` new terms on the current `95`-open frontier.
- **Condition to reopen:** Prove `NF(r (G X))` from `NF(A₀)` (or refute `G (G t₀)`), construct a certified `Edge` return preserving outer `θ`, or target the three canonical `probe(key)` families documented in [`docs/HOLDOUT_44.md`](HOLDOUT_44.md#6-rounds-1216-implication-ladder-gal-cliff-125-vs-159--bridge16innernf).
