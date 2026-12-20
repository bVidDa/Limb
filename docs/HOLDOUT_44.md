# Holdout 44: Technical Dossier on `LID 273275001`

**Target:** BLC `01000110100001100110000111000000111100111010` (`44` bits, `LID 273275001`), the **sole remaining open term** in the exhaustive `BLC 4..=44` pure-$\beta$ census (`1,819,529,156` terms at `4..=43` with `0` open; `1,573,331,752` terms at `44` bits with `1` open, `99.99999994 %` closed).

$$\text{273275001} \equiv (\lambda a.\, a\,a)\,(\lambda a.\, a\,(a\,(\lambda b.\, a\,(\lambda c\,d.\, b\,(c\,d))))) = F\,F \to_\beta F\,(F\,H) \to_\beta F\,(H\,(H\,A))$$

where $B = \lambda b\,c\,d.\, b\,(c\,d)$, $F = \lambda a.\, a\,(a\,(\lambda b.\, a\,(B\,b)))$, $H = G =_\beta F \circ B = \lambda a\,b.\, a\,(a\,(\lambda c.\, a\,(\lambda d.\, b\,(c\,d))))$, and $A =_\beta F \circ B \circ B = \lambda a\,b\,c.\, a\,(a\,(\lambda d.\, a\,(b\,(c\,d))))$. The term is strictly **non-erasing** ($\lambda I$, so $\mathrm{WN} \iff \mathrm{SN}$) and **solvable** (possessing a Head Normal Form at `1,002,616` Krivine transitions, `129,098` outer lambdas, head arity `15`).

**Current status:** **`273275001` remains open.** All empirical and structural evidence points to a self-reproducing rigid-variable stack machine (divergence), while every previously open auxiliary probe from Lambweh Notes 68, 72, and 73 has been closed positively in pure $\beta$.

---

## 1. Macro-Clock Trajectory of Sibling `H (H J)` (`4.832 × 10^28` Megas) & `H (H J) ≠_β V = H (H A)` Erratum

> [!IMPORTANT]
> **Erratum (`v1.2.1-rc1`, verified by Codex 1):** In `273275001 = F F →*_β F (F H) →*_β F (H (H A))`, the true Holdout 44 descendant is **`V = H (H A)`** with $A = \lambda a\,b\,c.\, a\,(a\,(\lambda d.\, a\,(b\,(c\,d))))$ (De Bruijn `3 (2 (1 0))`). The U512 macro-clock trajectory below evaluated the distinct sibling term **`H (H J)`** with reversed inner argument order $J = \lambda a\,b\,c.\, a\,(a\,(\lambda d.\, c\,(b\,(a\,d))))$ (`1 (2 (3 0))`). Direct capture-free Böhm-spine descent confirms **`H (H J) ≠_β V = H (H A)` immediately at depth 2**: `F H` and `V = H (H A)` agree at depths `0, 1, 2` (`(d=15, head=-1, ar=1)`, `(d=5, head=-1, ar=1)`, `(d=6, head=-1, ar=1)`), whereas `H (H J)` diverges at depth `2` (`(d=0, beta=1, head=-8, ar=2)`). Accordingly, the `4.832 × 10^28` macro-clock analysis below characterizes sibling `H (H J)`, while the true Holdout 44 descendant `V = H (H A)` is governed by the exact lower bound in Section 1.1.

Evaluating the sibling spine `H (H J)` (where $J = \lambda a\,b\,c.\, a\,(a\,(\lambda d.\, c\,(b\,(a\,d))))$) via a `U512` hierarchical macro-accelerator with raw Krivine replay verification (`mac == raw == learned: true` on `7/7` logged scale-transition rules) pushed the exact trajectory across Scales `0 → 1 → 2 → 3` into `L60`:

| Scale / Milestone | Rigid Var | Exact Mega `M` | `log3(M)` | Verified Shortcut Depth `d` | `arity(fv)` | `ch[0..3]` Bedrock |
|---|---|---:|---:|---:|---:|---|
| Base | `x182` | `0` | `0.0` | `< 100` | `8` | Init |
| **Scale 1 (`L0#70`)** | `fv[0]` | `134` (`5·3^3-1`) | `4.46` | `~6.5 × 10^3` | `11` | Frozen |
| **Scale 2 (`L0#172`)** | `fv[1]` | `23,241,225,338` (`~5·3^19`) | `21.73` | `~5.8 × 10^16` | `11` | Frozen |
| **Scale 3 (`L0#400/#416`)** | `fv[2]` | `1.660 × 10^20` / `3.083 × 10^20` | `42.39` | `> 2.04 × 10^26` | **`19`** | Frozen |
| **Deep Scale 3 (`L57`)** | `fv[2]` | `3.489 × 10^27` (zero-evict) | `57.73` | `> 8.804 × 10^33` | `19` | Frozen |
| **`L59 (2/2)`** | `fv[2]` | `3.140 × 10^28` (LRU) | `59.73` | **`> 7.924 × 10^34`** | `19` | Frozen (`44/44`) |
| **`L0#680` (in `L60`)** | `fv[2]` | **`4.832 × 10^28`** | **`60.12`** | `~3.7 × 10^36` greedy | `19` | Frozen |

Key mechanically verified invariants across all `44/44` checkpoints (`M = 140 .. 3.14 × 10^28`):
- **Zero leaves & zero self-covers:** `HIT_LEAF = 0`, `self_covers = 0`, `head = x182`, `old_fv = 2300`.
- **Frozen bedrock `ch[0..3]`:** All four bedrock hashes `[7bd4caef1565b605, c1173f9447ac377c, 9a13f6006e1b60af, 0fa704ea1ec29459]` (`21,054` nodes) remain **bit-for-bit identical** across `26+` orders of magnitude.
- **Exact `2256/2256` cloning & stable `FRESH`:** Scale 3 `L0#416` (`dd = 6549, out = 2256, FRESH = 537`) is a `2256/2256` (zero-diff) structural `OutNode` clone of Scale 2 `L0#172`, with `ch4` oscillating cleanly in `[0.91M, 1.39M]` across `10` orders of magnitude inside Scale 3 (`L42..L59`).
- **Exact arithmetic periods:** `L18 = 3^17`, `L19 = 4 · 3^17 = 516,560,652` (`2 × 2` outer `T17/T16` × inner `H2/H1` toggle), `9 · L19 = 4 · 3^19` (exact `5 × 9` cycle matrix driving the universal 5-stage outer motor `M(F_k, Y_k)`), `L34 = 4 · 5 · 3^31`, `L37 = 4 · 5 · 3^34 = 5 · 3^17 · L19`.
- **Surgical origin of the `11 → 11 → 19` arity jump (`[T13, T13] → [T14, T14]` slot flip):** Unwinding the zero-beta `APP`-spines (`T4 = v1 v0`, `T13 = a d`, `T14 = b (a d)`) shows `fv[0]` and `fv[1]` share the `4 + 2 + 5 = 11` template `[14,14,4,14] + [X,X] + [14,14,4,14,14]`, with outer sub-arities `[1,3,2,1]` and `[3,2,1,4]` 100% invariant. On `fv[0]`, the middle pair `arg[4..5]` is `[T13, T13]`, passing bare `T0 = d` into `arg[4]` (producing `fv[1]` of arity `11`). On `fv[1]`, `arg[4..5]` flips to `[T14, T14]`, wrapping an extra application `T13 = (a d)` around `d`, which expands `arg[4..6]` from `[11, 6, 7]` to `[19, 15, 11]` and shifts `fv[2]` to arity `19 = 11 + 8` (`+3` prefix, `+2` middle, `+3` tail). At `L0#558` (`M = 1.28 × 10^25`), `fv[2]`'s `arg[6,8,9]` have already burned to `beta = 0`, placing Scale 4 around `M_S4 ~ 3^(68..76)`.

### 1.1 True Descendant `V = H (H A)`: Lean-Verified `D > 9.21 × 10^66004` Bound & `NF(V) ⇔ NF(K)` Reduction

On the true Holdout 44 descendant $V = H\,(H\,A)$ ($273275001 = F\,F \to^9_\beta F\,(F\,H) \to^8_\beta F\,V$), Codex 1 established two Lean-verified structural results whose general reduction-length infrastructure is now integrated into `Limb v1.2.1-rc1` (`lean/Theory/BetaLength.lean` and `lean/Theory/NormalOrder.lean`):
- **Strong-normal-order β-length lower bound (`D > 9.21 × 10^66004`):** Combining arbitrary-arity marked-gain chaining (`BetaLength.markedGain`, `BetaLength.chainGain`) with the Church–Klop $\lambda I$ normal-order maximality theorem (`NormalOrder.maximal : ∀ k, isLambdaI t = true → Long t k → ∃ u, Families.run k t = some u`) yields a formal Lean-verified pure-$\beta$ strong-normal-order reduction length lower bound exceeding **`9.21 × 10^66004`** steps for `273275001` (ruling out any shallow finite-step normal form).
- **Normalization-equivalence reduction (`NF(V) ⇔ NF(K)`):** Because $273275001$ is strictly $\lambda I$, normalization of the true Holdout 44 descendant $V = H\,(H\,A)$ reduces equivalently to normalization of the compressed core kernel $K$ ($\mathrm{NF}(V) \iff \mathrm{NF}(K)$), isolating the exact open core without confounding sibling $H\,(H\,J)$.

---

## 2. Pure-$\beta$ Closure of Lambweh Notes 68, 72, 73 & Minimal Cores

Using an offline verified Rust **Gonthier–Abadi–Lévy (1992)** optimal sharing-graph reducer (`gal_exact` full eager + `gal_demand` sound beta-demand-driven, `0/10` diverger FPs, `0` illegal equal-level pairs across billions of interactions; **offline discovery oracle only, NOT in the Lean TCB**) together with pure-$\beta$ higher-order word provers (`word_ho_v5` [49/49 canaries rejected] and zero-`X`-collapse `word_noxcut`), every previously open Lambweh Note 68/72/73 probe was proved **pure-$\beta$ normal**:

| Previously-Open Probe / Core | Proof Engine(s) | Exact Quantitative Witness |
|---|---|---|
| `H_A.blc`, `H_m.blc` (Note 73 #1–#2) | `gal_exact` (eager, 0 active pairs) + `gal_demand` | `292` opt $\beta$, `5.25M / 5.37M` eager inter, `0.26s`, `lvl = 116` |
| `V_D.blc`, `V_D2.blc` (Note 73 #3–#4) | `gal_exact` (eager, 0 active pairs) + `gal_demand` | `592 / 603` opt $\beta$, `11.25M / 11.16M` eager inter, `0.62s`, `lvl = 127` |
| `J.blc` (Note 73 Row 16) | `gal_exact` (eager, 0 active pairs) + `gal_demand` | `616` opt $\beta$, `11.72M` eager inter, `0.73s`, `lvl = 131` |
| **`Δ(r) = A<A<L(X p L(X W))>>`** (Notes 68 & 72) | `gal_demand` (4 encodings, incl. raw `F,B` 363b + `+2` vars) | `781` opt $\beta$, `29.29M` inter, `lvl = 267` — settles **all 6 Note 72 pairs** (incl. `HA-12 <D>/<D2>`) & **all `G(Z_n)∘A` ($n \ge 2$)** |
| **`J(Z_1) = p L(X p m) B^{1,2,3}`** | `gal_demand` (`+ <Y>` verified) | `877 / 884 / 891` opt $\beta$, `42.6M–42.9M` inter, `lvl = 345..347` (all $k \ge 0$) |
| **`A L(L(A A)) B B`**, `A L(L(A m)) B B` | `gal_exact` (eager) + `word_noxcut` + `word_ho_v5` | `86 / 92` opt $\beta$ (`0.004s` eager); `13,717` zero-collapse `word_noxcut` states |
| **`P L(P p L(P p)) B`**, **`P L(P p L(P p)) B B`** | `gal_exact` (eager) + `word_ho_v5` | `338` opt $\beta$ (`0.023s` eager); `176,158` `word_ho_v5` states for `B B` |
| `A L(P) B`, `p L(p) L(p) A` | `gal_exact` / `gal_demand` + `word_ho_v5` | `131` opt $\beta$ (`0.042s` eager); `1,862` opt $\beta$ (`5.49s` demand) |

**Sharpened irreducible open frontier:** Only `p L(p) B B`, `p L(p m) B`, `G<A><p>`, `F @ H = G<G<A>>`, and `273275001 = F F` remain open. On `273275001`, `120M` exact GAL interactions (`61,502` optimal $\beta$-steps) obey a clean power law (`alive ~ I^0.93`, `β ~ I^0.85`, `maxlvl ~ I^0.12` reaching `95`, with constant `L/β = 1.35, A/β = 2.15, F/β = 10.40`), confirming that oracle-free symmetric interaction combinators cannot soundly reduce these terms.

---

## 3. Exact Impossibility & Obstruction Theorems

1. **Sensible $\lambda$-Models (Theorem 1):** Because `273275001` (along with `F @ H`, `H H`, `44#12`, `44#13`, `W_22`, `A L(A A) B`, `(A A) @ (A A)`) is solvable, Wadsworth's Theorem guarantees $\llbracket M \rrbracket \neq \bot$ in **every sensible model** (Scott's $D_\infty$, finite projections $D_n$, Plotkin's $T^\omega$, Engeler's $D_A$, sensible filter models). Only strict full-$\beta$ $\lambda I$ semantics can refute it.
2. **System $F_\omega$ Forced Double-Arrow & 3-Shape Bottleneck:** By the Arity-Increase Lemma for $B$, every derivation $\vdash F\,F : R$ with right $F : \forall \vec{Z}.\, P(\vec{Z}) \to Q(\vec{Z})$ forces $P(\vec{Z}) =_{\beta\eta} \forall \vec{W}.\, (\forall \vec{U}.\, A_1 \to A_2) \to (\forall \vec{V}.\, B_1 \to B_2)$, and the single non-intersection schema $P(\vec{Z})$ must simultaneously type $B\,b$, $H = \lambda b.\, F\,(B\,b)$, and $F\,H$ while rejecting $H\,H$, $G\langle A\rangle\langle A\rangle$, and $G\langle A\rangle\langle G\rangle$.
3. **Coppo–Dezani System-D, System $F \land$, & Finite Relational Models:**
   - Z3 System-D UNSAT bounds for `F F`: **$M \le 8$** unconditional (zero preseed), **$M \le 10$** (`agentb_s0` `+4f`), **$M \le 12$** (`core8` `+4f`), and **$M \le 15$** (`ho12` `+3f`).
   - Z3 System $F \land$ UNSAT through **$M \le 10$** (`nat` `+3f`); 415-type stratified `EndoClasses` hits a sharp fixed point at Stratum 2→3 strictly before `G<A>`.
   - Finite relational models `FinInter-Mono` UNSAT through $n = 4$ (`|P_+(V)| = 15`) due to the Full-Set Collapse Lemma; syntactic `PreTrap` UNSAT through `m = 5` (`|D| = 6`, though `PreTrap` at `m = 5` broke through to prove solvable `(A A) @ (A A)` diverges!).
4. **Weak 3-Rule TRS `R_FHB` vs. Strong 8-Rule `R_SN`:**
   - Weak `R_FHB` (`B x y z -> x (y z)`, `H x y -> x (B y)`, `F x -> x (x (H x))`) is orthogonal and non-erasing, yet **terminates in 12 WHNF / 51 DAG steps on `F F`** AND **terminates in 2 WHNF steps on known diverger `G G`** (while diverging weakly on `F (B F) F`).
   - Exact 2-way pure-$\beta$ SN equivalence requires the 8-rule root-observer TRS `R_SN` (where `R_SN \ {R_F}` is globally SN via a Z3 2×2 matrix interpretation, and the defunctionalized core `R_AB \ {E}` is globally SN). RFC Match-Bounds is unsound on copying `R_SN`; semantic-labeled `R_SN` is UNSAT for `K <= 4`; partial-algebra quotient models on `R_AB` are UNSAT for `K <= 6`.

---

## 4. General Lean-Certified Engines Spun Out of the Hunt

Every structural attack on `273275001` produced general, reusable, zero-`sorry` Lean 4.37.0 certifiers integrated into `Limb v1.2.0` and extended in `v1.2.1-rc1`:

| Engine / Theory Module | Wire Tag | Core Mechanism | Frontier Impact |
|---|---|---|---|
| **Syntactic Preorder Trap (`PreTrap` v2)** | `BPT` | Full-$\beta$ $\lambda I$/$\lambda K$ finite preorder trap algebra (`m ≤ 9`, erasing `λK`, `S_{m-1}` sym-break, PO) | Closes solvable divergers (incl. `(A A) @ (A A)` at `m = 5`) & `[0, 1B)` / `BLC 45..46` survivors |
| **`BohmLoop` + `MultiHolePairLoop`** | `BBL` | 1-way pure-$\beta$ Böhm-tree & multi-hole context self-embedding via `SN.no_chain` | Closes `44#12`, `44#13`, `W_22`, `W_67`, `A L(L(m) m) B`, `u_3`, and `[0, 1B)` / `BLC 45..46` divergers |
| **Parametric Counter Loops & IndPeel (`CounterLoop` + `CounterLoopIndPeel`)** | `BCL` | Inductive counter / stack-machine & exponential peel (`S1`/`S2`/`S4C`/`S4D`/`S4E`) invariants over pure $\beta$ | Closes multi-scale & exponential counter divergers beyond fixed `BohmLoop` / `WordMachines` |
| **Stack-Polymorphic Krivine Return (`KrivineParam`)** | `BKP` | Parametric stack-polymorphic `KMove`/`Rep`/`TVar` inductive lemmas over full $\lambda K$+$\lambda I$ | Closes binary-ruler & growing-lambda relational counters across `[0, 1B)` and `BLC 45..46` |
| **Pure-$\beta$ Barendregt $\eta$-Postponement (`EtaPostpone`)** | `BEta` | Divergence-only pure-$\beta$ `ParEtas` postponement (`HasNormalForm t → HasNormalForm u`, 0 $\eta$ in eval/golf) | Reduces $\eta$-wrapped divergers (`LID 38567830545`, `46b → 37b`) to fast atomic divergers |
| **$\lambda I$ Lower-Bound Infrastructure (`BetaLength` + `NormalOrder`)** | *(theory)* | Generalized arity-`m` `markedGain`/`chainGain` + Church–Klop $\lambda I$ normal-order `maximal` theorem | Formalizes strong-normal-order β-length lower bounds (`273275001` $D > 9.21 \times 10^{66004}$) |
| **`EndoClasses` v4** | `BEndo` | Pure-$\beta$ semantic hierarchy (`ClsUnion`, `IterCycle`, `D <k>` `iterDev`, `ClsTop`/`ClsInter`/`S^(m)`, Sink-Collapse) | Closes hard super-growing normalizers across `[0, 1B)` and `BLC 44..46` (incl. `3703063497`, `3703063689`) |
| **`DemandNorm`** | `BDem` | Closure-interned eager demand normalization with compact fuel certificates | Closes deep normalizers (`open46#2/#7/#10`, `[0, 1B)`) in milliseconds |
| **`SystemF` (Girard–Tait $F_\omega$)** | `BSF` | Girard–Tait `CR` over impredicative `Prop` & arbitrary kinds (`Kind ::= * \| k1 → k2`) | Certifies Rank-N System F & $F_\omega$ normalizers (`Fc2_Fc2`, `421127865`, `H0_fomega`) |

See [`docs/DEAD_ENDS.md`](DEAD_ENDS.md) for verified walls and [`docs/ARCHITECTURE.md`](ARCHITECTURE.md) for the complete `v1.2.1-rc1` Lean/Rust architecture.
