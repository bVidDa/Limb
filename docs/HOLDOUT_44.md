# Holdout 44: Technical Dossier on `LID 273275001`

**Target:** BLC `01000110100001100110000111000000111100111010` (`44` bits, `LID 273275001`), the **sole remaining open term** in the exhaustive `BLC 4..=44` pure-$\beta$ census (`1,819,529,156` terms at `4..=43` with `0` open; `1,573,331,752` terms at `44` bits with `1` open, `99.99999994 %` closed).

$$\text{273275001} \equiv (\lambda a.\, a\,a)\,(\lambda a.\, a\,(a\,(\lambda b.\, a\,(\lambda c\,d.\, b\,(c\,d))))) = F\,F \to_\beta F\,(F\,H) \to_\beta F\,(H\,(H\,A))$$

where $B = \lambda b\,c\,d.\, b\,(c\,d)$, $F = \lambda a.\, a\,(a\,(\lambda b.\, a\,(B\,b)))$, $H =_\beta F \circ B$, and $A =_\beta F \circ B \circ B = \lambda a\,b\,c.\, a\,(a\,(\lambda d.\, a\,(b\,(c\,d))))$. Strictly **non-erasing** ($\lambda I$, so $\mathrm{WN} \iff \mathrm{SN}$) and **solvable** (HNF at `1,002,616` Krivine steps, `129,098` outer lambdas, head arity `15`).

**Current status:** **`273275001` remains open.** RC2 research collapsed the entire Codex 1 Rounds 9–11 refutation branch, stripped the core down to `eight` (149b let), `six (seven X)` (158b let), and `smallBase` (201b let) — all executing the same `F(8) = 7.55 × 10^47` `HeadChain.Walk` — refuted `Echo7` as a direct divergence route, and pushed `PreTrap` exact UNSAT to `m = 6` flat.

---

## 1. True Descendant `V = H (H A)` vs. Sibling `H (H J)` & `Tromp.exactOuter`

> [!IMPORTANT]
> **Erratum (`v1.2.1-rc1`, verified by Codex 1):** In `273275001 = F F →* F (H (H A))`, the true descendant is **`V = H (H A)`** (`3 (2 (1 0))`), not sibling **`H (H J)`** (`1 (2 (3 0))`), which diverges at Böhm depth `2`. Prior `U512` macro-clock data (`M = 4.832 × 10^28`, `L60`, `fv[0..2]` arity jump `11 → 11 → 19`, frozen bedrock `ch[0..3]`, period `L19 = 4·3^17`) characterizes sibling `H (H J)` only.

On the true descendant $V = H\,(H\,A)$ ($F\,F \to^9 F\,(F\,H) \to^8 F\,V$):
- **Strong-normal-order lower bound (`D > 9.21 × 10^66004`):** `BetaLength.markedGain`/`chainGain` + Church–Klop $\lambda I$ `NormalOrder.maximal` establish `> 9.21 × 10^66004` strong-normal-order $\beta$-steps.
- **Exact outer mechanism (`Tromp.exactOuter`):** `HasNormalForm M ↔ HasNormalForm (app Aj R)` where `Aj = λx. x (x (T x))`, `HasNormalForm R ↔ HasNormalForm V`, and `HasNormalForm R ↔ HasNormalForm (app S (ev six))`. Every proper subterm of `R` (`So`, `W`, `S`, `ev six`) is **SN**. Because `M` is $\lambda I$ (nothing discarded), the **only** possible divergence branch outside `R ↔ V ↔ S six` is the outer self-application **`Aj R = R (R (T R))`**.
- **Lean 4.37.0 minimal-core chain (`collapseXX` + `SmallBaseAndPredicates`):**
  $$\mathrm{NF}(M) \implies \mathrm{NF}(V) \iff \mathrm{NF}(K) \implies \mathrm{NF}(\text{eight}) \implies \mathrm{NF}(\text{six}\,(\text{seven}\,X))$$
  - **`eight = A₀ seven`:** `13` Tree nodes, `110` AST, **`280`b raw / `149`b let** (`LIMIT 150M` GAL, `β = 30,151`, `α = 0.502`).
  - **`six (seven X)`:** `23` Tree nodes, `168` AST, **`423`b raw / `158`b let** (`LIMIT 100M` GAL, `β = 27,775`, `α = 0.715`), reached via `collapseXX` (`twelve0 → six (seven (X (X X))) → six (seven X)`). Executes **`HeadChain.real` (`F(8) = 7.55 × 10^47`)** with zero `ten`/`G`.
  - **`smallBase = f₀ (six X X)`:** `19` Tree nodes (`10` DAG), **`289`b raw / `201`b let** (`LIMIT 600M` GAL, `β = 62,933`, `alive = 133.5M`, `α ≈ 0.46`). `smallBaseReach` (`8` steps, zero `Contact`/`seven`/`eight`/`ten`/`G`) reaches `P q0 (R q0 X X)` and **`smallBaseWalk` triggers `HeadChain.Walk` (`F(8) = 7.55 × 10^47`)** directly. `Split8`'s `b_sp` reduces to `seven [P ten X]` and `eight`; `Small8`'s `seed` runs the same `F(8)` tower.

---

## 2. Definitive GAL `VERIFY_NF=true` Closure of Codex 1 Rounds 9–11

Every single target in Codex 1 Rounds 9–11 independently normalized on Lamping GAL with exact `VERIFY_NF = true` (offline discovery oracle, NOT in the Lean TCB), ruling out every `Front11`/`Key11` loop (`D ↝ trunk`, `D ↝ B (z w)`, `D ↝ Q k`):

| Term | DAG | TreeSz | Raw / Let BLC | GAL Status | Interactions | β-steps | `VERIFY_NF` (apps) |
|---|---:|---:|---:|---|---:|---:|---|
| **`tiny = six X X (A₀ X)`** | 11 | 17 | `235 / 235` | **NORM** | `46,484,285` | `3,434` | `true` (`240,132`) |
| `q (A₀ X)` (`Min9.state ax`) | 14 | 23 | `247 / 247` | **NORM** | `46,484,285` | `3,434` | `true` (`240,135`) |
| `C(core) = q ((J₀ q) X)` | 16 | 45 | `492 / 288` | **NORM** | `46,596,321` | `3,597` | `true` (`241,111`) |
| **`B (A₀ X)`** (`Spine11`) | 21 | 162 | `2,722 / 439` | **NORM** | `20.02M / 17.50M` | `3,769 / 2,181` | `true` (`113,732 / 95,850`) |
| **`small (tail small)`** | 30 | 888 | `14,341 / 629` | **NORM** | `9.62M / 2.51M` | `7,466 / 1,129` | `true` (`67,668 / 17,449`) |
| `axis (tail axis)` | 31 | 1,653 | `29,046 / 695` | **NORM** | `19,545,095` (let) | `3,019` | `true` (`110,977`) |
| **`D = B (z X)`** | 33 | 657 | `11,471 / 812` | **NORM** | `48,962,551` (let) | `4,572` | `true` (`256,855`) |
| `trunk = (J₀ B) z` | 34 | 659 | `11,637 / 879` | **NORM** | `49,004,077` (let) | `4,578` | `true` (`256,858`) |
| `base` | 37 | 823 | `14,736 / 961` | **NORM** | `49,010,810` (let) | `4,589` | `true` (`256,963`) |
| `v25 = trunk base` | 38 | 1,483 | `26,373 / 955` | **NORM** | `49,011,125` (let) | `4,592` | `true` (`256,964`) |
| `U₀ = T h m0 v25` | 40 | 1,639 | `29,371 / 1,021` | **NORM** | `49,006,570` (let) | `4,618` | `true` (`257,138`) |
| `Q = r U₁` | 42 | 1,725 | `30,783 / 1,056` | **NORM** | `49,055,219` (let) | `4,659` | `true` (`257,427`) |
| **`smallBase = f₀ (six X X)`** | 10 | 19 | `289 / 201` | **LIMIT 600M** | `600,000,000` | `62,933` | `alive=133.5M, α≈0.46` |

- **By `Min9.separated`:** Since `tiny` normalizes, `smallBase` reduces entirely to `residue X i y j` (`x1`, `b2`, `i_res`, `y_res` hit `LIMIT 100M`).
- **`u241_dominated` (Lean-verified, zero reload at level 9):** `∀ d, Closure.One (P d (u189 X X d X)) → N (u241 X X d X) []`. GAL confirms `u189`/`u241` normalize with `VERIFY_NF = true` on both `ax` (`48.85M / 49.17M`) and rigid level-9 `t7` (`135,820 / 282,849`).
- **Exact `Sieve` arity `k = 4`:** On `frame Z = J (B (six Z))` (`48.47M` GAL, `β = 3,803`, `VERIFY_NF = true`), exact spine analysis gives `max_Z = 4`, `Z_leaf_arities = [(4, 1)]`, confirmed by substituting `Z_id3` (`β+3`), `Z_id4`/`Z_rev4` (`β+4`), and `Z_id5` (exact same `β+4`, 5th lambda dead).
- **Normalization obstruction (`Small11`/`Extra11`):** `N (P .A .H) []` is Lean-proved while `(P (P .A .H) X, [.H])` diverges, refuting `N j [] → Closure.U (P j X)`.

---

## 3. Razor-Sharp Phase-Transition Cliffs

1. **`bridge3` Slot-Alignment Cliff** (when `Contact` delivers `[u104, u140, u144, u156]` with 8-level bomb `u156 = R a X X`):
   - `six seven` (`2` args to `six`, slot 2 padded `X`): **NORM** (`1.26M` GAL, `β = 562`).
   - **`six (seven X)`** (`3` args to `six`, **`u4 = u156` lands in slot 2**, firing `bridge3`): **EXPLODES** (`≥ 7.55 × 10^47`).
   - `seven (seven X)` (`4` args to `six`, `u3 = u144` in slot 2, `u4` shifted inactive to slot 3): **NORM** (`48.71M` GAL, `β = 3,844`).
   - `eight = A seven` shares the 4-arg main trunk shift; its explosion enters via its `twelve0` subterm branch.
2. **`f₀ (six X^m)` Arity-Resonance Cliff** (plus `f₀ d₁` twin & `U₀`/`J₀` cliff):
   - `f₀ (six)` (`m = 0`): **NORM** (`153k`). `f₀ (six X)` (`m = 1`): **NORM** (`115k`). **`f₀ (six X X)` (`m = 2`, `smallBase`, 201b let): LIMIT 600M**. `f₀ (six X X X)` (`m = 3`): **NORM** (`120k`).
   - Same resonance on `seven` (`m = 0, 4` explode; `m = 1..3` normalize) and **`f₀ d₁`** (**`167`b let / `257`b raw twin, zero `six`**, `LIMIT 200M`, `β = 6,486`, `α = 0.295`; `f₀ (d₁ X)`, `f₀ (d₁ X X)` normalize in `2.9k`).
   - Inside `smallBase` (`s = six X X`, `J₀ = D A (E X s)`, `U₀ = A J₀`): `s (J₀ X)` (`46.60M`), `J₀ J₀` (`46.60M`), `U₀ (A X)` (`46.74M`), `A s` (`67.07M`) all normalize, while `s U₀` (`313`b let), `U₀ U₀`, `J₀ U₀`, `U₀ (T U₀ X X)` (`tenlike`), and `A (D A s)` all hit `LIMIT 80M–150M`.
   - Minimal exploding `H/A` cousins (all `unknown` in `limb --deep`, zero GAL plateaus): `H A H` (`118`b, `α = 0.710`), `H A A` (`121`b, `α = 0.926`), `H A (H A)` (`91`b let), `f₀ (H A)` (`181`b, `α = 0.556`), `A six` (`223`b, `α = 0.513`).

---

## 4. `Echo7` Refutation, `PreTrap m = 6` UNSAT & Impossibility Walls

1. **`Echo7` (`p = V Q₀`) refuted as direct divergence route:** `Feed` genuinely exhausts at step `8` (`M = X` rigid hole; `Feed ... 9` is false). Unfolding real `Q₀ = λx. V (λy z. x (y z))` **never recreates `p`** (`Q₀ x → V (B x)`), acting solely as a finite **`81 = 3^4`** base-3 multiplier (`M = V (V Q₀)` hits `X(ar=15)` at **`233,641` macros = `81 × ~2,884`**, `6,561 = 81²` `Q₀` fires, zero `scene`/`A_p` hits; `arg[6,7,5]` stop at `3^2, 3^4, 3^7`). Every `Valid` path back to `node p` crosses the root and drops outer `p`.
2. **New `PreTrap` exact UNSAT bounds:** On `273275001` (`M = F F`), **`PreTrap m = 6` flat (`shared`) is EXACT UNSAT** (`144,049` conflicts, `1.50s`), extending `m ≤ 5`; `F @ H` and `V` are exact UNSAT at `m = 5` flat (`shared` & `indep`). Siblings `p L(p) B B`, `p L(p m) B`, `G<A><p>` and `M` remain open through `m ≤ 9`.
3. **Model & TRS walls:** Solvability forbids $\llbracket M \rrbracket = \bot$ in every sensible $\lambda$-model (Wadsworth). System $F_\omega$ forces a double-arrow `P(Z)`; Z3 System-D is UNSAT for $M \le 8$ (unconditional) / $M \le 15$ (`ho12`), System $F\land$ for $M \le 10$, `FinInter-Mono` for $n \le 4$. Weak `R_FHB` terminates on `F F` (12 WHNF) and `G G` (2 WHNF); semantic-labeled `R_SN` is UNSAT for $K \le 4$, partial-algebra `R_AB` for $K \le 6$.

---

## 5. Pure-$\beta$ Closure of Notes 68/72/73 & Certified Engines

Offline `gal_exact`/`gal_demand` (`0/10` diverger FPs) and `word_ho_v5`/`word_noxcut` proved all previously open Note 68/72/73 probes normal: `H_A`/`H_m` (`292` opt $\beta$), `V_D`/`V_D2` (`592/603`), `J` (`616`), `Δ(r)` (`781`, settling all 6 Note 72 pairs & `G(Z_n)∘A`), `J(Z_1)` (`877/884/891`), `A L(L(A A)) B B` (`86`), and `P L(P p L(P p)) B` (`338`).

| Engine / Theory Module | Wire Tag | Core Mechanism | Frontier Impact |
|---|---|---|---|
| **Syntactic Preorder Trap (`PreTrap` v2)** | `BPT` | Full-$\beta$ $\lambda I$/$\lambda K$ finite preorder trap (`m ≤ 9`, PO, `S_{m-1}`) | Closes solvable divergers (incl. `(A A) @ (A A)` at `m = 5`) |
| **`BohmLoop` + `MultiHolePairLoop`** | `BBL` | 1-way pure-$\beta$ Böhm/multi-hole self-embedding (`SN.no_chain`) | Closes `44#12`, `44#13`, `W_22`, `W_67`, `u_3`, `[0, 1B)`/`BLC 45..46` |
| **`CounterLoop` + `IndPeel`** | `BCL` | Inductive counter & exponential peel (`S1`/`S2`/`S4C–E`) | Closes multi-scale & exponential counter divergers |
| **`KrivineParam`** | `BKP` | Stack-polymorphic `KMove`/`Rep`/`TVar` invariants | Closes binary-ruler & growing-lambda counters |
| **`EtaPostpone`** | `BEta` | Divergence-only pure-$\beta$ `ParEtas` postponement | Reduces $\eta$-wrapped divergers (`38567830545`, `46b → 37b`) |
| **`BetaLength` + `NormalOrder`** | *(theory)* | Arity-`m` `markedGain`/`chainGain` + Church–Klop `maximal` | Formalizes `273275001` $D > 9.21 \times 10^{66004}$ |
| **`EndoClasses` v4** | `BEndo` | `ClsUnion`, `IterCycle`, `D <k>`, `ClsTop`/`ClsInter`, Sink-Collapse | Closes super-growing normalizers (`3703063497`, `3703063689`) |
| **`DemandNorm`** | `BDem` | Closure-interned eager demand normalization | Closes deep normalizers (`open46#2/#7/#10`) in ms |
| **`SystemF` ($F_\omega$)** | `BSF` | Girard–Tait `CR` over arbitrary kinds | Certifies Rank-N System F & $F_\omega$ normalizers |
| **`KAlgebraNorm`** | `BKAlg` | Generalized `(mode, g, p, q, r)` affine `K`-algebra DAG verifier | Closes `LID 558284841` (`K^98171 W`) in pure kernel |

---

## 6. Rounds 12–16 Implication Ladder, GAL Cliff (`125` vs `159`) & `Bridge16.innerNF`

Final Codex 1 Rounds 12–16 (verified independently in Lean 4.37.0 with `0` warnings/`sorry` and standard axioms only) unified the `273275001` reduction around a single predicate `Check(b) = NF(b (cube b)) ⇔ NF(f₀ b) ⇔ NF(tail b)`:

- **Formal implication ladder (`Mini15.ladder`, `Bridge15.uniform`, `Outer14`):**
  $$\mathrm{NF}(M) \implies \mathrm{NF}(\texttt{121.blc}) \implies \mathrm{NF}(\texttt{159.blc}) \implies \mathrm{NF}(\texttt{125.blc})$$
  where `121.blc` corresponds to `smallBase` (`b = q₀ = six X X`), `159.blc` to `q₀ (J₀ q₀ (A X))` (both children proven SN in Round 14; `b = pivot = Cut15.a Cut15.m`), and `125.blc` to `tiny` (`b = Cycle9.big = J Orbit9.r Orbit9.m0`).
- **Live `gal_demand` (`VERIFY_NF = true`) phase-transition cliff trapped strictly between `159` and `125`:**
  - **`125.blc` (`tiny`):** **`STATUS=NORM`** at `229,724,726` interactions, `β = 3,423`, **`VERIFY_NF = (true, apps = 240,130)`** (`23.89 s`).
  - **`159.blc` (`q₀ (J₀ q₀ (A X))`):** **`STATUS=LIMIT`** at `500,000,000` interactions (`β = 21,569`, `alive = 45.25M`, `maxlvl = 274`, active bursts).
  - **`121.blc` (`smallBase`):** **`STATUS=LIMIT`** at `150,000,000` interactions (`β = 12,215`, `maxlvl = 173`).
- **Round 16 inversion & unconditional positive proof (`Desc16`, `Bridge16`, `Base16`):**
  - `Desc16.all` resolves the `159`-bit inversion for every tree `v`: `Check(a t) ⇔ Check(a (G t))`, collapsing `NF(159) ⇔ NF(V) ⇔ NF(W) ⇔ NF(t) ⇔ NF(m) ⇔ NF(b) ⇔ NF(pivot) ⇔ Check(b) ⇔ Check(pivot)`.
  - Stripped formulation (`θ = E f₀ k`, `c = θ (T θ X X)`): `NF(159) ⇔ NF(θ c) ⇔ Check(k c)` and `¬NF(159) ⇔ ¬NF(θ) ∨ First(c) ∨ First(θ c)`.
  - **`Bridge16.innerNF`** (first unconditional pure-Lean proof via `Form`/`Accept`/`Pays`/`Base16.criterion`): proves `NF(Route9.inner) ⇔ NF(tail Axis11.small) ⇔ Check(Axis11.small)`.
  - Remaining `125`-bit disjunction (`Bridge16.split`): `¬NF(125) ⇔ First(axis) ∨ First(f₀ axis) ∨ First(f₀ Cycle9.big)`, with `NF(axis) ⇔ NF(probe(key))`.
  - Negative controls: `Bad16` separates `NF(f₀ (D X))` from `¬NF(f₀ (D (f₀ (D X))))` for `D = λz. z H (A H)`, blocking unconditional `λI` generalization; `Audit12` / `Audit16` confirm strict boundary hygiene.

See [`docs/FRONTIER_44_46.md`](FRONTIER_44_46.md), [`docs/DEAD_ENDS.md`](DEAD_ENDS.md), and [`docs/ARCHITECTURE.md`](ARCHITECTURE.md).
