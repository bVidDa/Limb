import Theory.CounterMarks
/-!
Generalized Indexed Safe Marking Theories (`Tag I` and `Tag R`):
- Part 0: Multi-bad preorder-subsumed safe marking (`SafeB`, `PreSafeB`, `MarkedB`, `noNormalFormB`).
- Part 1 (`Tag I`): 2-variable indexed safe marking automata (`IExpr`, `IRule`, `IRel`, `IBad`, `IPre`, `isSafeI`,
  `unifyI`, `matchRhsI` using `pEnvExprs`, `checkSymI`, `verifyI`).
- Part 2 (`Tag R`): Generalized rate-guard evaluator `GR2` (`Policy2 := plainSub | sumShift δ | midClamp | parityClamp`,
  `PreU`, `gGuardSym2`, `evalGArg2`, `evalG2`, `verifyR`).
- Unified `verifyIndexedTerm`, `checkLine`, `verifyBlcIndexedLine`, strict `audit`, and `#guard` tests.
Zero `sorry`, zero warnings, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.IndexedMarks
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
open Limb.Theory.Rates (C C_pos C_inj stripLams stripLams_bad stripExtra)
open Limb.Theory.CounterMarks (enc enc_inj SExpr PEnv pEnvVars PEnvLt pEnvVars_lt pEnvSubst_lt
  PEnvMatches pEnvSubst_matches RLin LbsOk leRate leRate_sound)
-- ============================================================================
-- Part 0: Multi-Bad Preorder-Subsumed Safe Marking (`SafeB`, `PreSafeB`, `MarkedB`)
-- ============================================================================
structure SafeB (R : Rule) (Bad : Nat → Prop) : Prop where
  no_zero : ¬ Bad 0
  zero : ∀ a b, R 0 a b → b = 0 ∨ ∃ j, a = some j ∧ Bad j
  step_bad : ∀ b, Bad b → ∃ a r, R b a r ∧ (∀ x, a = some x → x = 0) ∧ Bad r
structure PreSafeB (R : Rule) (P : Nat → Nat → Prop) (Bad : Nat → Prop) : Prop where
  refl : ∀ m, P m m
  zero_l : ∀ m, P m 0 → m = 0
  zero_r : ∀ m, P 0 m → m = 0
  bad_down : ∀ m1 m2, P m1 m2 → Bad m2 → Bad m1
  compat : ∀ m1 m2 a b, P m1 m2 → R m2 a b → ∃ a' b', R m1 a' b' ∧ (∀ x, a' = some x → ∃ y, a = some y ∧ P y x) ∧ P b' b
inductive MarkedB (R : Rule) (P : Nat → Nat → Prop) : Env → Term → Nat → Prop where
  | ref : Γ i m → MarkedB R P Γ (var i) m | ap : MarkedB R P Γ f m → R m a r → (∀ j, a = some j → MarkedB R P Γ x j) → MarkedB R P Γ (app f x) r
  | abs : m ≠ 0 → (∀ a b, R m a b → MarkedB R P (push Γ a) t b) → MarkedB R P Γ (lam t) m | sub : MarkedB R P Γ t m1 → P m1 m2 → MarkedB R P Γ t m2
theorem MarkedB.up {R P Γ t m} (h : MarkedB R P Γ t m) : ∀ {Δ c}, (∀ i j, Γ i j → Δ (if i < c then i else i + 1) j) → MarkedB R P Δ (lift c t) m := by
  induction h with
  | ref h => intro _ _ sub; exact .ref (sub _ _ h) | ap _ r _ ihf iha => intro _ _ sub; exact .ap (ihf sub) r (fun j hj => iha j hj sub)
  | abs nz _ ih => intro Δ c sub; exact .abs nz fun a b r => ih a b r fun i j h => by cases i with | zero => exact h | succ i => have hs := sub i j h; by_cases hlt : i < c <;> simp [push, hlt, Nat.succ_lt_succ_iff] at hs ⊢ <;> exact hs
  | sub _ hp ih => intro _ _ sub; exact .sub (ih sub) hp
theorem MarkedB.subT {R P Γ t m} (h : MarkedB R P Γ t m) : ∀ {Δ d s}, (∀ j, Γ d j → MarkedB R P Δ s j) → (∀ i j, i < d → Γ i j → Δ i j) → (∀ i j, d < i → Γ i j → Δ (i - 1) j) → MarkedB R P Δ (subst d s t) m := by
  induction h with
  | ref h => intro _ _ _ hs lo hi; simp only [subst]; split; exact .ref (lo _ _ ‹_› h); split; subst ‹_›; exact hs _ h; exact .ref (hi _ _ (by omega) h)
  | ap _ r _ ihf iha => intro _ _ _ hs lo hi; exact .ap (ihf hs lo hi) r (fun j hj => iha j hj hs lo hi)
  | abs nz _ ih => intro _ _ _ hs lo hi; exact .abs nz fun a b r => ih a b r (fun j h => (hs j h).up fun _ _ hk => hk) (fun i j lt h => by cases i with | zero => exact h | succ i => exact lo i j (Nat.lt_of_succ_lt_succ lt) h) (fun i j gt h => by cases i with | zero => omega | succ i => cases i with | zero => omega | succ i' => exact hi (i' + 1) j (Nat.lt_of_succ_lt_succ gt) h)
  | sub _ hp ih => intro _ _ _ hs lo hi; exact .sub (ih hs lo hi) hp
theorem MarkedB.invAbs {R P Bad} (hP : PreSafeB R P Bad) {Γ t m} (h : MarkedB R P Γ (lam t) m) : m ≠ 0 ∧ ∀ a b, R m a b → MarkedB R P (push Γ a) t b := by
  have hweak : ∀ {Δ1 Δ2 u k}, MarkedB R P Δ1 u k → (∀ i x, Δ1 i x → ∃ y, Δ2 i y ∧ P y x) → MarkedB R P Δ2 u k := by
    intro Δ1 Δ2 u k hm hsub; induction hm generalizing Δ2 with
    | ref hx => obtain ⟨y, hy, hpy⟩ := hsub _ _ hx; exact .sub (.ref hy) hpy | ap _ r _ ihf iha => exact .ap (ihf hsub) r (fun j hj => iha j hj hsub)
    | abs nz _ ih => exact .abs nz fun c d hr => ih c d hr fun i x hx => by cases i with | zero => exact ⟨x, hx, hP.refl x⟩ | succ i => exact hsub i x hx
    | sub _ hp' ih => exact .sub (ih hsub) hp'
  generalize he : lam t = u at h; induction h with | ref | ap => cases he | abs nz body => cases he; exact ⟨nz, body⟩ | sub _ hp ih =>
    obtain ⟨nz1, body1⟩ := ih he; refine ⟨fun h0 => nz1 (hP.zero_l _ (h0 ▸ hp)), fun a b hr => ?_⟩
    obtain ⟨a', b', hr', harg, hpb⟩ := hP.compat _ _ a b hp hr
    exact .sub (hweak (body1 a' b' hr') fun i x hx => by cases i with | zero => exact harg x hx | succ i => exact ⟨x, hx, hP.refl x⟩) hpb
theorem MarkedB.beta {R P Bad} (hP : PreSafeB R P Bad) {Γ t u m} (b : Beta t u) (h : MarkedB R P Γ t m) : MarkedB R P Γ u m := by
  induction b generalizing Γ m with
  | root => generalize he : app (lam _) _ = w at h; induction h with | ref | abs => cases he | sub _ hp ih => exact .sub (ih he) hp | ap hf hr ha => cases he; exact ((hf.invAbs hP).2 _ _ hr).subT ha (fun _ _ lt => nomatch lt) (fun i _ gt h => by cases i with | zero => omega | succ i => exact h)
  | body _ ih => obtain ⟨nz, body⟩ := h.invAbs hP; exact .abs nz (fun a b r => ih (body a b r))
  | left _ ih => generalize he : app _ _ = w at h; induction h with | ref | abs => cases he | sub _ hp ihs => exact .sub (ihs he) hp | ap hf hr ha => cases he; exact .ap (ih hf) hr ha
  | right _ ih => generalize he : app _ _ = w at h; induction h with | ref | abs => cases he | sub _ hp ihs => exact .sub (ihs he) hp | ap hf hr ha => cases he; exact .ap hf hr (fun j hj => ih (ha j hj))
theorem MarkedB.steps {R P Bad} (hP : PreSafeB R P Bad) (p : Steps t u) (h : MarkedB R P Γ t m) : MarkedB R P Γ u m := by
  induction p with | refl => exact h | next b _ ih => exact ih (h.beta hP b)
theorem MarkedB.normal {R P Bad} (hS : SafeB R Bad) (hP : PreSafeB R P Bad) {Γ t b} (h : MarkedB R P Γ t b) (env : Ordinary Γ) (nf : Normal t) : (b = 0 ∨ ∃ M, t = lam M) ∧ ¬ Bad b := by
  induction h with
  | ref hi => have h0 := env _ _ hi; exact ⟨.inl h0, h0 ▸ hS.no_zero⟩
  | ap _ r _ il ir =>
    obtain ⟨hf, _⟩ := il env (by rintro ⟨_, p⟩; exact nf ⟨_, .left p⟩); rcases hf with eq | ⟨_, eq⟩
    · rw [eq] at r; rcases hS.zero _ _ r with z | ⟨j, hj, hbj⟩; exact ⟨.inl z, z ▸ hS.no_zero⟩; exact False.elim ((ir j hj env (by rintro ⟨_, p⟩; exact nf ⟨_, .right p⟩)).2 hbj)
    · rw [eq] at nf; exact False.elim (nf ⟨_, .root⟩)
  | abs _ _ ih =>
    refine ⟨.inr ⟨_, rfl⟩, fun hb => ?_⟩; obtain ⟨a, r, hr, ha0, hbr⟩ := hS.step_bad _ hb
    exact (ih a r hr (fun i x hx => by cases i with | zero => exact ha0 x hx | succ i => exact env i x hx) (by rintro ⟨_, p⟩; exact nf ⟨_, .body p⟩)).2 hbr
  | sub _ hp ih => obtain ⟨h1, hnb⟩ := ih env nf; refine ⟨?_, fun hb2 => hnb (hP.bad_down _ _ hp hb2)⟩; rcases h1 with h0 | hl; exact .inl (hP.zero_r _ (h0 ▸ hp)); exact .inr hl
theorem noNormalFormB {R P Bad} (hS : SafeB R Bad) (hP : PreSafeB R P Bad) {t b} (hb : Bad b) (h : MarkedB R P initial t b) : ¬ HasNormalForm t := by
  rintro ⟨u, p, nf⟩; exact ((h.steps hP p).normal hS hP (fun _ _ h => h) nf).2 hb
-- ============================================================================
-- Part 1 (`Tag I`): 2-Variable Indexed Safe Marking Automata
-- ============================================================================
inductive IExpr where | c (n : Nat) | v0 (n : Nat) | v1 (n : Nat) deriving DecidableEq
def IExpr.eval (n0 n1 : Nat) : IExpr → Nat | .c k => k | .v0 k => n0 + k | .v1 k => n1 + k
def IExpr.inst (e0 e1 : SExpr) : IExpr → SExpr
  | .c k => .c k
  | .v0 k => match e0 with | .c m => .c (m + k) | .v id o => .v id (o + k)
  | .v1 k => match e1 with | .c m => .c (m + k) | .v id o => .v id (o + k)
theorem IExpr.eval_inst (ie : IExpr) (e0 e1 : SExpr) (ρ : Nat → Nat) : (ie.inst e0 e1).eval ρ = ie.eval (e0.eval ρ) (e1.eval ρ) := by
  cases ie with | c _ => rfl | v0 _ => cases e0 <;> simp [inst, eval, SExpr.eval]; omega | v1 _ => cases e1 <;> simp [inst, eval, SExpr.eval]; omega
theorem IExpr.inst_lt {ie : IExpr} {e0 e1 : SExpr} {lim : Nat} (h0 : e0.lt lim) (h1 : e1.lt lim) : (ie.inst e0 e1).lt lim := by
  cases ie with | c _ => trivial | v0 _ => (cases e0 with | c _ => trivial | v _ _ => exact h0) | v1 _ => (cases e1 with | c _ => trivial | v _ _ => exact h1)
structure IRule where
  qf : Nat
  kf : IExpr
  arg : Option (Nat × IExpr)
  qb : Nat
  kb : IExpr
  deriving DecidableEq
def IRel (Q : Nat) (rules : List IRule) : Rule := fun m a r =>
  ∃ rl ∈ rules, ∃ n0 n1, m = enc Q rl.qf (rl.kf.eval n0 n1) ∧ a = rl.arg.map (fun p => enc Q p.1 (p.2.eval n0 n1)) ∧ r = enc Q rl.qb (rl.kb.eval n0 n1)
def IBad (Q : Nat) (badQs : List Nat) (m : Nat) : Prop := ∃ q ∈ badQs, m = enc Q q 0
def IPre (Q : Nat) (absQ : Option Nat) (nzQs : List Nat) (m1 m2 : Nat) : Prop :=
  m1 = m2 ∨ ∃ qa, absQ = some qa ∧ m1 = enc Q qa 0 ∧ ∃ q ∈ nzQs, ∃ k, m2 = enc Q q k
def IExpr.canZero : IExpr → Bool | .c 0 | .v0 0 | .v1 0 => true | _ => false
theorem IExpr.canZero_eval {e : IExpr} (h : e.canZero = true) : e.eval 0 0 = 0 := by
  cases e with | c k => (cases k <;> simp [canZero, eval] at h ⊢) | v0 k => (cases k <;> simp [canZero, eval] at h ⊢) | v1 k => (cases k <;> simp [canZero, eval] at h ⊢)
def IExpr.isZeroWhen : IExpr → IExpr → Bool | _, .c 0 | .v0 0, .v0 0 | .v1 0, .v1 0 => true | _, _ => false
theorem IExpr.isZeroWhen_sound {kf ke : IExpr} (h : kf.isZeroWhen ke = true) {n0 n1} (hz : kf.eval n0 n1 = 0) : ke.eval n0 n1 = 0 := by
  cases ke with
  | c k => cases k with | zero => rfl | succ _ => cases kf <;> simp [isZeroWhen] at h
  | v0 k => cases k with | succ _ => (cases kf <;> simp [isZeroWhen] at h) | zero => cases kf with | v0 j => (cases j with | zero => exact hz | succ _ => simp [isZeroWhen] at h) | c _ | v1 _ => simp [isZeroWhen] at h
  | v1 k => cases k with | succ _ => (cases kf <;> simp [isZeroWhen] at h) | zero => cases kf with | v1 j => (cases j with | zero => exact hz | succ _ => simp [isZeroWhen] at h) | c _ | v0 _ => simp [isZeroWhen] at h
def isSafeI (Q : Nat) (badQs : List Nat) (absQ : Option Nat) (nzQs : List Nat) (rules : List IRule) : Bool :=
  decide (2 ≤ Q) && !badQs.isEmpty && badQs.all (fun q => q != 0 && decide (q < Q)) &&
  badQs.all (fun q => rules.any fun rl => rl.qf == q && rl.kf.canZero && (match rl.arg with | none => true | some (qa, ka) => qa == 0 && ka.canZero) && badQs.contains rl.qb && rl.kb.canZero) &&
  rules.all (fun rl => decide (rl.qf < Q) && decide (rl.qb < Q) && (match rl.arg with | none => true | some (qa, _) => decide (qa < Q)) &&
    if rl.qf == 0 && rl.kf.canZero then (rl.qb == 0 && rl.kf.isZeroWhen rl.kb) || (match rl.arg with | none => false | some (qa, ka) => badQs.contains qa && rl.kf.isZeroWhen ka) else true) &&
  match absQ with
  | none => true
  | some qa => qa != 0 && decide (qa < Q) && badQs.contains qa &&
    rules.any (fun rl => rl.qf == qa && rl.kf.canZero && rl.arg.isNone && rl.qb == qa && rl.kb.canZero) &&
    nzQs.all (fun q => q != 0 && decide (q < Q)) &&
    rules.all (fun rl => !nzQs.contains rl.qf || nzQs.contains rl.qb || (rl.qb == qa && rl.kb == .c 0))
theorem safeB_IRel {Q badQs absQ nzQs rules} (h : isSafeI Q badQs absQ nzQs rules = true) : SafeB (IRel Q rules) (IBad Q badQs) := by
  unfold isSafeI at h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne, List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨hQ, _⟩, hbadB⟩, hstepB⟩, hrules⟩, _⟩ := h; refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, hqm, h0⟩; have hqb := hbadB q hqm; have := enc_inj (Q := Q) hqb.2 (by omega) (show enc Q q 0 = enc Q 0 0 by rw [← h0]; simp [enc]); exact hqb.1 this.1
  · intro a b ⟨rl, hmem, n0, n1, hm, ha, hb⟩; have hrl := hrules rl hmem
    have he0 : rl.qf = 0 ∧ rl.kf.eval n0 n1 = 0 := by have := enc_inj (Q := Q) (q1 := 0) (k1 := 0) (by omega) hrl.1.1.1 (by rw [enc, Nat.zero_mul, Nat.zero_add]; exact hm); exact ⟨this.1.symm, this.2.symm⟩
    have hcz : rl.kf.canZero = true := by
      cases hk : rl.kf with
      | c k => simp [hk, IExpr.eval] at he0; rw [he0.2]; rfl
      | v0 k => simp [hk, IExpr.eval] at he0; rw [he0.2.2]; rfl
      | v1 k => simp [hk, IExpr.eval] at he0; rw [he0.2.2]; rfl
    have h0 := hrl.2; simp only [he0.1, hcz, BEq.refl, and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨hq0, hkz⟩ | harg
    · left; rw [hb, hq0, IExpr.isZeroWhen_sound hkz he0.2]; simp [enc]
    · right; cases hra : rl.arg with | none => simp [hra] at harg | some p =>
        simp only [hra, Bool.and_eq_true, decide_eq_true_eq] at harg
        exact ⟨enc Q p.1 0, by rw [ha, hra]; simp [IExpr.isZeroWhen_sound harg.2 he0.2], ⟨p.1, harg.1, rfl⟩⟩
  · intro b ⟨q, hqm, hbEq⟩; subst hbEq; obtain ⟨rl, hmem, hrl⟩ := hstepB q hqm
    simp only [beq_iff_eq] at hrl; obtain ⟨⟨⟨⟨hqf, hkf⟩, harg⟩, hqb⟩, hkb⟩ := hrl
    refine ⟨rl.arg.map (fun p => enc Q p.1 (p.2.eval 0 0)), enc Q rl.qb 0,
      ⟨rl, hmem, 0, 0, by rw [hqf, IExpr.canZero_eval hkf], rfl, by rw [IExpr.canZero_eval hkb]⟩, ?_, ⟨rl.qb, hqb, rfl⟩⟩
    intro x hx; cases hra : rl.arg with | none => simp [hra] at hx | some p =>
      simp only [hra, Option.map_some, Option.some.injEq] at hx; simp only [hra, Bool.and_eq_true, beq_iff_eq] at harg; rw [← hx, harg.1, IExpr.canZero_eval harg.2]; simp [enc]
theorem preSafeB_IRel {Q badQs absQ nzQs rules} (h : isSafeI Q badQs absQ nzQs rules = true) : PreSafeB (IRel Q rules) (IPre Q absQ nzQs) (IBad Q badQs) := by
  unfold isSafeI at h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hQ, _⟩, _⟩, _⟩, hrules⟩, habs⟩ := h; refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · intro m hm; rcases hm with rfl | ⟨qa, _, _, q, hqm, k, h0⟩; rfl
    cases absQ with | none => contradiction | some qa' =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at habs
      have hqb := habs.1.2 q hqm; have := enc_inj (Q := Q) (by omega) hqb.2 (show enc Q 0 0 = enc Q q k by simpa [enc] using h0); exact absurd this.1.symm hqb.1
  · intro m hm; rcases hm with rfl | ⟨qa, hqa, h0, _⟩; rfl
    subst hqa; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at habs
    have := enc_inj (Q := Q) (by omega) habs.1.1.1.1.2 (show enc Q 0 0 = enc Q qa 0 by simpa [enc] using h0); exact absurd this.1.symm habs.1.1.1.1.1
  · intro m1 m2 hp hb2; rcases hp with rfl | ⟨qa, hqa, rfl, _⟩; exact hb2
    subst hqa; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at habs; exact ⟨qa, habs.1.1.1.2, rfl⟩
  · intro m1 m2 a b hp hr; rcases hp with rfl | ⟨qa, hqa, rfl, q, hqm, k, rfl⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · subst hqa; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.contains_eq_mem, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at habs
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨rabs, hrabs, ⟨⟨⟨⟨hqf, hkf⟩, harg⟩, hqb'⟩, hkb'⟩⟩⟩, hnzB⟩, hnzCl⟩ := habs
      obtain ⟨rl, hmem, n0, n1, hm, _, hb⟩ := hr; have hqeq : rl.qf = q := (enc_inj (hrules rl hmem).1.1.1 (hnzB q hqm).2 hm.symm).1
      have hcl := hnzCl rl hmem; rw [hqeq] at hcl
      have hqb : rl.qb ∈ nzQs ∨ (rl.qb = qa ∧ rl.kb = .c 0) := by rcases hcl with (hno | hmem') | heq; simp [hqm] at hno; exact Or.inl hmem'; exact Or.inr heq
      refine ⟨none, enc Q qa 0, ⟨rabs, hrabs, 0, 0, by rw [hqf, IExpr.canZero_eval hkf], by rw [harg]; rfl, by rw [hqb', IExpr.canZero_eval hkb']⟩, (fun _ hx => by cases hx), ?_⟩
      rcases hqb with hmem' | ⟨hqeq', hkeq⟩; exact Or.inr ⟨qa, rfl, rfl, rl.qb, hmem', rl.kb.eval n0 n1, hb⟩; left; rw [hb, hqeq', hkeq]; rfl
def unifyI (kf : IExpr) (sm : SExpr) (nvid : Nat) : Option (SExpr × SExpr × Option (Nat × SExpr) × Nat) := match kf, sm with
  | .c c1, .c c2 => if c1 == c2 then some (.v nvid 0, .v (nvid + 1) 0, none, nvid + 2) else none
  | .c c1, .v vid c2 => if c2 ≤ c1 then some (.v nvid 0, .v (nvid + 1) 0, some (vid, .c (c1 - c2)), nvid + 2) else none
  | .v0 c1, .c c2 => if c1 ≤ c2 then some (.c (c2 - c1), .v nvid 0, none, nvid + 1) else none
  | .v0 c1, .v vid c2 => if c1 ≤ c2 then some (.v vid (c2 - c1), .v nvid 0, none, nvid + 1) else some (.v nvid 0, .v (nvid + 1) 0, some (vid, .v nvid (c1 - c2)), nvid + 2)
  | .v1 c1, .c c2 => if c1 ≤ c2 then some (.v nvid 0, .c (c2 - c1), none, nvid + 1) else none
  | .v1 c1, .v vid c2 => if c1 ≤ c2 then some (.v nvid 0, .v vid (c2 - c1), none, nvid + 1) else some (.v (nvid + 1) 0, .v nvid 0, some (vid, .v nvid (c1 - c2)), nvid + 2)
theorem unifyI_complete (kf : IExpr) (sm : SExpr) (nvid : Nat) (ρ : Nat → Nat) (n0 n1 : Nat) (hsm : sm.lt nvid) (heq : kf.eval n0 n1 = sm.eval ρ) :
    ∃ e0 e1 vsub nv, unifyI kf sm nvid = some (e0, e1, vsub, nv) ∧ nvid ≤ nv ∧ e0.lt nv ∧ e1.lt nv ∧ (∀ v r, vsub = some (v, r) → r.lt nv) ∧
      ∃ ρ', (∀ i, i < nvid → (match vsub with | none => ρ' i | some (v, r) => if i = v then r.eval ρ' else ρ' i) = ρ i) ∧ e0.eval ρ' = n0 ∧ e1.eval ρ' = n1 := by
  cases kf with
  | c c1 => cases sm with
    | c c2 => simp only [IExpr.eval, SExpr.eval] at heq; exact ⟨.v nvid 0, .v (nvid + 1) 0, none, nvid + 2, by simp [unifyI, heq], by omega, by simp [SExpr.lt], by simp [SExpr.lt], (fun _ _ h => by cases h), fun i => if i = nvid then n0 else if i = nvid + 1 then n1 else ρ i, (fun i hi => by simp [show i ≠ nvid by omega, show i ≠ nvid + 1 by omega]), by simp [SExpr.eval], by simp [SExpr.eval]⟩
    | v vid c2 =>
      simp only [IExpr.eval, SExpr.eval] at heq
      refine ⟨.v nvid 0, .v (nvid + 1) 0, some (vid, .c (c1 - c2)), nvid + 2, by simp [unifyI, show c2 ≤ c1 by omega], by omega, by simp [SExpr.lt], by simp [SExpr.lt], (fun _ _ h => by cases h; trivial), fun i => if i = nvid then n0 else if i = nvid + 1 then n1 else ρ i, ?_, by simp [SExpr.eval], by simp [SExpr.eval]⟩
      intro i hi; by_cases hiv : i = vid; subst hiv; simp [SExpr.eval]; omega; simp [hiv, show i ≠ nvid by omega, show i ≠ nvid + 1 by omega]
  | v0 c1 => cases sm with
    | c c2 => simp only [IExpr.eval, SExpr.eval] at heq; exact ⟨.c (c2 - c1), .v nvid 0, none, nvid + 1, by simp [unifyI, show c1 ≤ c2 by omega], by omega, trivial, Nat.lt_succ_self _, (fun _ _ h => by cases h), fun i => if i = nvid then n1 else ρ i, (fun i hi => by simp [show i ≠ nvid by omega]), by simp [SExpr.eval]; omega, by simp [SExpr.eval]⟩
    | v vid c2 =>
      have hvn : vid < nvid := hsm; simp only [IExpr.eval, SExpr.eval] at heq; by_cases hle : c1 ≤ c2
      · exact ⟨.v vid (c2 - c1), .v nvid 0, none, nvid + 1, by simp [unifyI, hle], by omega, Nat.lt_succ_of_lt hvn, Nat.lt_succ_self _, (fun _ _ h => by cases h), fun i => if i = nvid then n1 else ρ i, (fun i hi => by simp [show i ≠ nvid by omega]), by simp [SExpr.eval, show vid ≠ nvid by omega]; omega, by simp [SExpr.eval]⟩
      · refine ⟨.v nvid 0, .v (nvid + 1) 0, some (vid, .v nvid (c1 - c2)), nvid + 2, by simp [unifyI, hle], by omega, by simp [SExpr.lt], by simp [SExpr.lt], (fun _ _ h => by cases h; simp [SExpr.lt]), fun i => if i = nvid then n0 else if i = nvid + 1 then n1 else ρ i, ?_, by simp [SExpr.eval], by simp [SExpr.eval]⟩
        intro i hi; by_cases hiv : i = vid; subst hiv; simp [SExpr.eval]; omega; simp [hiv, show i ≠ nvid by omega, show i ≠ nvid + 1 by omega]
  | v1 c1 => cases sm with
    | c c2 => simp only [IExpr.eval, SExpr.eval] at heq; exact ⟨.v nvid 0, .c (c2 - c1), none, nvid + 1, by simp [unifyI, show c1 ≤ c2 by omega], by omega, Nat.lt_succ_self _, trivial, (fun _ _ h => by cases h), fun i => if i = nvid then n0 else ρ i, (fun i hi => by simp [show i ≠ nvid by omega]), by simp [SExpr.eval], by simp [SExpr.eval]; omega⟩
    | v vid c2 =>
      have hvn : vid < nvid := hsm; simp only [IExpr.eval, SExpr.eval] at heq; by_cases hle : c1 ≤ c2
      · exact ⟨.v nvid 0, .v vid (c2 - c1), none, nvid + 1, by simp [unifyI, hle], by omega, Nat.lt_succ_self _, Nat.lt_succ_of_lt hvn, (fun _ _ h => by cases h), fun i => if i = nvid then n0 else ρ i, (fun i hi => by simp [show i ≠ nvid by omega]), by simp [SExpr.eval], by simp [SExpr.eval, show vid ≠ nvid by omega]; omega⟩
      · refine ⟨.v (nvid + 1) 0, .v nvid 0, some (vid, .v nvid (c1 - c2)), nvid + 2, by simp [unifyI, hle], by omega, by simp [SExpr.lt], by simp [SExpr.lt], (fun _ _ h => by cases h; simp [SExpr.lt]), fun i => if i = nvid then n1 else if i = nvid + 1 then n0 else ρ i, ?_, by simp [SExpr.eval], by simp [SExpr.eval]⟩
        intro i hi; by_cases hiv : i = vid; subst hiv; simp [SExpr.eval]; omega; simp [hiv, show i ≠ nvid by omega, show i ≠ nvid + 1 by omega]
def dedupSE : List SExpr → List SExpr | [] => [] | x :: xs => if xs.contains x then dedupSE xs else x :: dedupSE xs
theorem mem_dedupSE {e : SExpr} : ∀ {xs}, e ∈ dedupSE xs → e ∈ xs
  | [], h => h
  | x :: xs, h => by simp only [dedupSE] at h; split at h; exact List.mem_cons_of_mem x (mem_dedupSE h); rcases List.mem_cons.mp h with rfl | h2; exact List.mem_cons_self ..; exact List.mem_cons_of_mem x (mem_dedupSE h2)
def pEnvExprs (env : PEnv) (sm : SExpr) : List SExpr :=
  dedupSE ([.c 0, .c 1, .c 2, sm] ++ env.filterMap (Option.map Prod.snd) ++ (pEnvVars env sm).map (SExpr.v · 0))
theorem pEnvExprs_lt {env sm nvid} (he : PEnvLt env nvid) (hs : sm.lt nvid) : ∀ e ∈ pEnvExprs env sm, e.lt nvid := by
  intro e hm; have hm' := mem_dedupSE hm; rcases List.mem_append.mp hm' with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · simp at h1a; rcases h1a with rfl | rfl | rfl | rfl <;> first | trivial | exact hs
    · obtain ⟨o, ho, hm''⟩ := List.mem_filterMap.mp h1b; cases o with | none => cases hm'' | some p =>
        simp at hm''; subst hm''; obtain ⟨i, hget⟩ := List.getElem?_of_mem ho; exact he i p.1 p.2 hget
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2; exact pEnvVars_lt he hs v hv
def IExpr.isV0 : IExpr → Bool | .v0 _ => true | _ => false
def IExpr.isV1 : IExpr → Bool | .v1 _ => true | _ => false
def IRule.usesV0 (rl : IRule) : Bool := rl.kf.isV0 || rl.kb.isV0 || (match rl.arg with | some (_, k) => k.isV0 | none => false)
def IRule.usesV1 (rl : IRule) : Bool := rl.kf.isV1 || rl.kb.isV1 || (match rl.arg with | some (_, k) => k.isV1 | none => false)
def matchRhsI (rl : IRule) (sm : SExpr) (env : PEnv) : List (SExpr × SExpr) :=
  let cs := pEnvExprs env sm; let c0 := if rl.usesV0 then cs else [.c 0]; let c1 := if rl.usesV1 then cs else [.c 0]
  match rl.kb with
  | .c k => if sm == .c k then c0.flatMap (fun e0 => c1.map (e0, ·)) else []
  | .v0 k => match sm with | .c c2 => if k ≤ c2 then c1.map (.c (c2 - k), ·) else [] | .v id c2 => if k ≤ c2 then c1.map (.v id (c2 - k), ·) else []
  | .v1 k => match sm with | .c c2 => if k ≤ c2 then c0.map (·, .c (c2 - k)) else [] | .v id c2 => if k ≤ c2 then c0.map (·, .v id (c2 - k)) else []
theorem matchRhsI_sound {rl sm env e0 e1} (h : (e0, e1) ∈ matchRhsI rl sm env) (ρ : Nat → Nat) : rl.kb.eval (e0.eval ρ) (e1.eval ρ) = sm.eval ρ := by
  unfold matchRhsI at h; cases hk : rl.kb with
  | c k => simp only [hk] at h; split at h; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; rfl; cases h
  | v0 k => simp only [hk] at h; cases sm with
    | c c2 => dsimp only at h; split at h; obtain ⟨_, _, hmk⟩ := List.mem_map.mp h; cases hmk; simp [IExpr.eval, SExpr.eval]; omega; cases h
    | v id c2 => dsimp only at h; split at h; obtain ⟨_, _, hmk⟩ := List.mem_map.mp h; cases hmk; simp [IExpr.eval, SExpr.eval]; omega; cases h
  | v1 k => simp only [hk] at h; cases sm with
    | c c2 => dsimp only at h; split at h; obtain ⟨_, _, hmk⟩ := List.mem_map.mp h; cases hmk; simp [IExpr.eval, SExpr.eval]; omega; cases h
    | v id c2 => dsimp only at h; split at h; obtain ⟨_, _, hmk⟩ := List.mem_map.mp h; cases hmk; simp [IExpr.eval, SExpr.eval]; omega; cases h
theorem matchRhsI_lt {rl sm env e0 e1 nvid} (h : (e0, e1) ∈ matchRhsI rl sm env) (he : PEnvLt env nvid) (hs : sm.lt nvid) : e0.lt nvid ∧ e1.lt nvid := by
  have hcLt : ∀ (b : Bool) (e : SExpr), e ∈ (if b then pEnvExprs env sm else [.c 0]) → e.lt nvid := fun b e hm => by split at hm; exact pEnvExprs_lt he hs e hm; simp at hm; subst hm; trivial
  unfold matchRhsI at h; cases hk : rl.kb with
  | c k => simp only [hk] at h; split at h <;> try (cases h; done)
           obtain ⟨_, hx, h2⟩ := List.mem_flatMap.mp h; obtain ⟨_, hy, hmk⟩ := List.mem_map.mp h2; cases hmk; exact ⟨hcLt _ e0 hx, hcLt _ e1 hy⟩
  | v0 k => simp only [hk] at h; cases sm with
    | c c2 => dsimp only at h; split at h; obtain ⟨_, hy, hmk⟩ := List.mem_map.mp h; cases hmk; exact ⟨trivial, hcLt _ e1 hy⟩; cases h
    | v id c2 => dsimp only at h; split at h; obtain ⟨_, hy, hmk⟩ := List.mem_map.mp h; cases hmk; exact ⟨hs, hcLt _ e1 hy⟩; cases h
  | v1 k => simp only [hk] at h; cases sm with
    | c c2 => dsimp only at h; split at h; obtain ⟨_, hx, hmk⟩ := List.mem_map.mp h; cases hmk; exact ⟨hcLt _ e0 hx, trivial⟩; cases h
    | v id c2 => dsimp only at h; split at h; obtain ⟨_, hx, hmk⟩ := List.mem_map.mp h; cases hmk; exact ⟨hcLt _ e0 hx, hs⟩; cases h
def canSubAbs (absQ : Option Nat) (nzQs : List Nat) (qm : Nat) (sm : SExpr) : Option Nat :=
  match absQ with | some qa => if nzQs.contains qm && !(qm == qa && sm == .c 0) then some qa else none | none => none
def checkSymI (Q : Nat) (absQ : Option Nat) (nzQs : List Nat) (rules : List IRule) : Nat → Nat → PEnv → Term → Nat → SExpr → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, sb, env, t, qm, sm, nvid =>
    let tryAbs : Bool := match canSubAbs absQ nzQs qm sm with | some qa => checkSymI Q absQ nzQs rules fuel sb env t qa (.c 0) nvid | none => false
    match t with
    | var i => match env[i]? with
      | some (some (qv, sv)) => (qv == qm && sv == sm) || match absQ with | some qa => qv == qa && sv == .c 0 && nzQs.contains qm | none => false
      | _ => false
    | lam body =>
      let dir := !(qm == 0 && match sm with | .c 0 | .v _ 0 => true | _ => false) && rules.all fun rl =>
        if rl.qf != qm then true else match unifyI rl.kf sm nvid with
          | none => true
          | some (e0, e1, vsub, nv) =>
            let env2 := match vsub with | none => env | some (v, r) => env.subst v r
            checkSymI Q absQ nzQs rules fuel sb ((rl.arg.map fun p => (p.1, p.2.inst e0 e1)) :: env2) body rl.qb (rl.kb.inst e0 e1) nv
      dir || tryAbs
    | app f a =>
      let dir := rules.any fun rl => if rl.qb != qm then false else (matchRhsI rl sm env).any fun (e0, e1) =>
        checkSymI Q absQ nzQs rules fuel sb env f rl.qf (rl.kf.inst e0 e1) nvid &&
        match rl.arg with | none => true | some (qa, ka) => checkSymI Q absQ nzQs rules fuel sb env a qa (ka.inst e0 e1) nvid
      if dir then true else if tryAbs then true else match sb with
        | 0 => false
        | sb' + 1 => (pEnvVars env sm).any fun v =>
          checkSymI Q absQ nzQs rules fuel sb' (env.subst v (.c 0)) (app f a) qm (sm.subst v (.c 0)) nvid &&
          checkSymI Q absQ nzQs rules fuel sb' (env.subst v (.v v 1)) (app f a) qm (sm.subst v (.v v 1)) nvid
theorem checkSymI_sound {Q badQs absQ nzQs rules} (hsafe : isSafeI Q badQs absQ nzQs rules = true) :
    ∀ fuel sb env t qm sm nvid, checkSymI Q absQ nzQs rules fuel sb env t qm sm nvid = true → qm < Q → PEnvLt env nvid → sm.lt nvid →
      ∀ ρ Γ, PEnvMatches Q env ρ Γ → MarkedB (IRel Q rules) (IPre Q absQ nzQs) Γ t (enc Q qm (sm.eval ρ)) := by
  have hall : (2 ≤ Q) ∧ (∀ rl ∈ rules, rl.qf < Q ∧ rl.qb < Q ∧ (∀ qa ka, rl.arg = some (qa, ka) → qa < Q)) ∧ (∀ qa, absQ = some qa → qa < Q) := by
    unfold isSafeI at hsafe; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsafe
    refine ⟨hsafe.1.1.1.1.1, fun rl hmem => ?_, fun qa hqa => ?_⟩
    · have h := hsafe.1.2 rl hmem; exact ⟨h.1.1.1, h.1.1.2, fun qa ka ha => by rw [ha] at h; exact of_decide_eq_true h.1.2⟩
    · rw [hqa] at hsafe; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe; exact hsafe.2.1.1.1.1.2
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro sb env t qm sm nvid h hqm henvLt hsmLt ρ Γ henv
    have htryAbs : ∀ {u}, (match canSubAbs absQ nzQs qm sm with | some qa => checkSymI Q absQ nzQs rules fuel sb env u qa (.c 0) nvid | none => false) = true →
        MarkedB (IRel Q rules) (IPre Q absQ nzQs) Γ u (enc Q qm (sm.eval ρ)) := by
      intro u hta; cases hcan : canSubAbs absQ nzQs qm sm with | none => simp [hcan] at hta | some qa =>
        simp only [hcan] at hta; unfold canSubAbs at hcan; cases habs : absQ with | none => simp [habs] at hcan | some qa' =>
          simp only [habs] at hcan; split at hcan <;> try (cases hcan; done)
          rename_i hcond; cases Option.some.inj hcan; simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
          have hm := ih sb env u qa (.c 0) nvid hta (hall.2.2 qa habs) henvLt trivial ρ Γ henv
          rw [habs] at hm; exact .sub hm (Or.inr ⟨qa, rfl, rfl, qm, hcond.1, sm.eval ρ, rfl⟩)
    cases t with
    | var i =>
      simp only [checkSymI] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some p =>
        cases p with | mk qv sv =>
          simp only [hi, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩ | hsub
          · exact .ref (henv i qv sv hi)
          · cases habs : absQ with | none => simp [habs] at hsub | some qa => simp only [habs, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hsub; obtain ⟨⟨rfl, rfl⟩, hnz⟩ := hsub; exact .sub (.ref (henv i qv (.c 0) hi)) (Or.inr ⟨qv, rfl, rfl, qm, hnz, sm.eval ρ, rfl⟩)
    | lam body =>
      simp only [checkSymI] at h; rcases Bool.or_eq_true_iff.mp h with hdir | hta
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdir; obtain ⟨hnz, hrules⟩ := hdir
        have hne0 : enc Q qm (sm.eval ρ) ≠ 0 := fun hz => by have h0 := enc_inj (Q := Q) hqm (by omega) (show enc Q qm (sm.eval ρ) = enc Q 0 0 by rw [hz]; simp [enc]); rw [h0.1] at hnz; cases sm with | c k => simp [SExpr.eval] at h0; rw [h0.2] at hnz; simp at hnz | v _ k => simp [SExpr.eval] at h0; rw [h0.2.2] at hnz; simp at hnz
        apply MarkedB.abs hne0; intro a b ⟨rl, hmem, n0, n1, hm, ha, hb⟩; have hrlB := hall.2.1 rl hmem; have ⟨hqe, hke⟩ := enc_inj hqm hrlB.1 hm
        have hrule := List.all_eq_true.mp hrules rl hmem; simp only [show (rl.qf != qm) = false by simp [hqe], Bool.false_eq_true, ↓reduceIte] at hrule
        obtain ⟨e0, e1, vsub, nv, hun, hnv, he0Lt, he1Lt, hvsubLt, ρ', hρ', he0E, he1E⟩ := unifyI_complete rl.kf sm nvid ρ n0 n1 hsmLt hke.symm; simp only [hun] at hrule
        have hbody := ih sb _ body rl.qb (rl.kb.inst e0 e1) nv hrule hrlB.2.1
          (fun i q e hi => by cases i with | zero => (cases harg : rl.arg with | none => simp [harg] at hi | some p => simp [harg] at hi; obtain ⟨rfl, rfl⟩ := hi; exact IExpr.inst_lt he0Lt he1Lt) | succ i => (cases hv : vsub with | none => simp [hv] at hi; exact (match e, henvLt i q e hi with | .c _, _ => trivial | .v _ _, h => Nat.lt_of_lt_of_le h hnv) | some vr => simp only [hv] at hi; exact pEnvSubst_lt (fun j q' e' hj => match e', henvLt j q' e' hj with | .c _, _ => trivial | .v _ _, h => Nat.lt_of_lt_of_le h hnv) (hvsubLt vr.1 vr.2 hv) i q e hi))
          (IExpr.inst_lt he0Lt he1Lt) ρ' (push Γ a)
          (fun i q e hi => by cases i with | zero => (cases harg : rl.arg with | none => simp [harg] at hi | some p => simp [harg] at hi; obtain ⟨rfl, rfl⟩ := hi; rw [ha, harg]; simp [push, IExpr.eval_inst, he0E, he1E]) | succ i => (rw [push]; cases hv : vsub with | none => (simp only [hv] at hi; have := henv i q e hi; cases e with | c _ => exact this | v id _ => have heq := hρ' id (henvLt i q _ hi); simp only [hv] at heq; simpa [SExpr.eval, heq] using this) | some vr => simp only [hv] at hi; exact pEnvSubst_matches henv (fun j q' e' hj => by rw [SExpr.eval_subst]; cases e' with | c _ => rfl | v id off => have heq := hρ' id (henvLt j q' _ hj); simp only [hv] at heq; show (if id = vr.1 then vr.2.eval ρ' else ρ' id) + off = ρ id + off; rw [heq]) i q e hi))
        rwa [hb, ← he0E, ← he1E, ← IExpr.eval_inst]
      · exact htryAbs hta
    | app f a =>
      simp only [checkSymI] at h
      by_cases hdir : (rules.any fun rl => if rl.qb != qm then false else (matchRhsI rl sm env).any fun p => checkSymI Q absQ nzQs rules fuel sb env f rl.qf (rl.kf.inst p.1 p.2) nvid && match rl.arg with | none => true | some (qa, ka) => checkSymI Q absQ nzQs rules fuel sb env a qa (ka.inst p.1 p.2) nvid) = true
      · obtain ⟨rl, hmem, hrl⟩ := List.any_eq_true.mp hdir; have hrlB := hall.2.1 rl hmem; (split at hrl <;> try (cases hrl; done))
        rename_i hqb; have hqbEq : rl.qb = qm := (by simpa using hqb); obtain ⟨⟨e0, e1⟩, hneMem, hboth⟩ := List.any_eq_true.mp hrl; simp only [Bool.and_eq_true] at hboth
        have ⟨he0Lt, he1Lt⟩ := matchRhsI_lt hneMem henvLt hsmLt; have hmf := ih sb env f rl.qf (rl.kf.inst e0 e1) nvid hboth.1 hrlB.1 henvLt (IExpr.inst_lt he0Lt he1Lt) ρ Γ henv; rw [IExpr.eval_inst] at hmf
        refine .ap hmf ⟨rl, hmem, e0.eval ρ, e1.eval ρ, rfl, rfl, by rw [hqbEq, matchRhsI_sound hneMem ρ]⟩ fun m hm => ?_
        cases harg : rl.arg with | none => simp [harg] at hm | some p => simp only [harg, Option.map_some, Option.some.injEq] at hm; subst hm; have haCheck := hboth.2; simp only [harg] at haCheck; simpa [IExpr.eval_inst] using ih sb env a p.1 (p.2.inst e0 e1) nvid haCheck (hrlB.2.2 p.1 p.2 harg) henvLt (IExpr.inst_lt he0Lt he1Lt) ρ Γ henv
      · by_cases hta : (match canSubAbs absQ nzQs qm sm with | some qa => checkSymI Q absQ nzQs rules fuel sb env (app f a) qa (.c 0) nvid | none => false) = true
        · exact htryAbs hta
        · rw [ite_eq_right hdir, ite_eq_right hta] at h; cases sb with | zero => cases h | succ sb' =>
            obtain ⟨v, hvMem, hsplit⟩ := List.any_eq_true.mp h; simp only [Bool.and_eq_true] at hsplit; have hvLt : v < nvid := pEnvVars_lt henvLt hsmLt v hvMem
            by_cases hv0 : ρ v = 0
            · have hsubEq : ∀ e : SExpr, (e.subst v (.c 0)).eval ρ = e.eval ρ := fun e => by rw [SExpr.eval_subst]; cases e with | c _ => rfl | v id _ => by_cases h : id = v <;> simp [h, hv0, SExpr.eval]
              have hres := ih sb' (env.subst v (.c 0)) (app f a) qm (sm.subst v (.c 0)) nvid hsplit.1 hqm (pEnvSubst_lt henvLt trivial) (SExpr.subst_lt hsmLt trivial) ρ Γ (pEnvSubst_matches henv fun _ _ e _ => hsubEq e); rwa [hsubEq sm] at hres
            · let ρ1 : Nat → Nat := fun j => if j = v then ρ v - 1 else ρ j
              have hsubEq : ∀ e : SExpr, (e.subst v (.v v 1)).eval ρ1 = e.eval ρ := fun e => by rw [SExpr.eval_subst]; cases e with | c _ => rfl | v id _ => by_cases h : id = v; subst h; simp [ρ1, SExpr.eval]; omega; simp [ρ1, h, SExpr.eval]
              have hres := ih sb' (env.subst v (.v v 1)) (app f a) qm (sm.subst v (.v v 1)) nvid hsplit.2 hqm (pEnvSubst_lt henvLt hvLt) (SExpr.subst_lt hsmLt hvLt) ρ1 Γ (pEnvSubst_matches henv fun _ _ e _ => hsubEq e); rwa [hsubEq sm] at hres
def verifyI (t : Term) (pre : List Path) (lams extra Q : Nat) (badQs : List Nat) (absQ : Option Nat) (nzQs : List Nat) (targetQ : Nat) (rules : List IRule) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hsafe : isSafeI Q badQs absQ nzQs rules then
        if htb : badQs.contains targetQ then
          if hex : extra == 0 || rules.any (fun rl => rl.qf == targetQ && rl.kf.canZero && rl.arg.isNone && rl.qb == targetQ && rl.kb.canZero) then
            let initEnv : PEnv := List.replicate lams (some (0, .c 0))
            if hchk : checkSymI Q absQ nzQs rules 48 4 initEnv w targetQ (.c 0) 0 then
              have htMem : targetQ ∈ badQs := by simpa [List.contains_eq_mem] using htb
              have htLt : targetQ < Q := by unfold isSafeI at hsafe; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsafe; exact (hsafe.1.1.1.2 targetQ htMem).2
              have hw1 : MarkedB (IRel Q rules) (IPre Q absQ nzQs) initial w (enc Q targetQ 0) := by
                simpa [SExpr.eval] using checkSymI_sound hsafe 48 4 initEnv w targetQ (.c 0) 0 hchk htLt (fun i q e hi => by simp only [initEnv, List.getElem?_replicate] at hi; split at hi; cases hi; trivial; cases hi) trivial (fun _ => 0) initial (fun i q e hi => by simp only [initEnv, List.getElem?_replicate] at hi; split at hi; cases hi; simp [initial, enc, SExpr.eval]; cases hi)
              have hu1 : MarkedB (IRel Q rules) (IPre Q absQ nzQs) initial u (enc Q targetQ 0) := by
                cases hx : extra with | zero => rw [hx] at he; cases he; exact hw1 | succ _ =>
                  rw [hx] at hex; simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hex
                  rcases hex with hbad | ⟨rabs, hrabs, ⟨⟨⟨⟨hqf, hkf⟩, harg⟩, hqb⟩, hkb⟩⟩; omega
                  have hs : ∀ n u, stripExtra n u = some w → MarkedB (IRel Q rules) (IPre Q absQ nzQs) initial u (enc Q targetQ 0) := fun n => by
                    induction n with | zero => intro u hu; cases hu; exact hw1 | succ _ ih => intro u hu; cases u with | app _ _ => exact .ap (ih _ hu) ⟨rabs, hrabs, 0, 0, by rw [hqf, IExpr.canZero_eval hkf], by rw [harg], by rw [hqb, IExpr.canZero_eval hkb]⟩ (fun _ hm => by cases hm) | _ => cases hu
                  exact hs extra u he
              return ⟨backwards hw (stripLams_bad hl (noNormalFormB (safeB_IRel hsafe) (preSafeB_IRel hsafe) ⟨targetQ, htMem, rfl⟩ hu1))⟩
            else none
          else none
        else none
      else none
-- ============================================================================
-- Part 2 (`Tag R`): Generalized Rate-Guard Evaluator `GR2` + `PreU`
-- ============================================================================
inductive Policy2 where | plainSub | sumShift (δ : Nat) | sum1_2 | midClamp | midClamp2 | parityClamp deriving DecidableEq
def Policy2.isSub : Policy2 → Bool | .plainSub | .sumShift _ | .sum1_2 => true | _ => false
def subConst (e : RLin) (k : Nat) : RLin := ⟨e.c - k, e.vs⟩
def gGuard2 (pol : Policy2) (rate s k : Nat) : Bool := match pol with
  | .plainSub => true
  | .sumShift δ => (s == 0) || decide (rate + δ ≤ s + k)
  | .sum1_2 => (s == 0) || decide (rate + 2 ≤ s + k + if rate == 1 then 1 else 0)
  | .midClamp | .parityClamp => (k == 0) || (s == 0) || decide (rate ≤ k) || decide (k < s)
  | .midClamp2 => (s == 0) || decide (rate ≤ k) || (decide (k != 1) && decide (k < s) && decide (2 ≤ s))
def gDrop2 (pol : Policy2) (rate s k : Nat) : Nat :=
  if rate ≤ k then C s (k - rate) else match pol with
  | .midClamp | .midClamp2 => if k > 0 && s > 0 then C s 0 else 1
  | .parityClamp => if k > 0 && s > 0 then C s (if (s - k) % 2 == 1 then (rate - k) % 2 else 0) else 1 | _ => 1
inductive GR2 (pol : Policy2) : Rule where
  | base : GR2 pol 1 (some 0) 1 | absorb : GR2 pol 1 none 1 | unwrap : GR2 pol (C r (k + 1)) none (C r k)
  | call : gGuard2 pol (r + 1) s k = true → GR2 pol (C (r + 1) 0) (some (C s k)) (gDrop2 pol (r + 1) s k)
def PreU (m1 m2 : Nat) : Prop := m1 = m2 ∨ (m1 = 1 ∧ m2 ≠ 0)
theorem gSafeB2 (pol : Policy2) : SafeB (GR2 pol) (· = 1) where
  no_zero := by decide
  zero := by intro a b h; generalize he : (0 : Nat) = z at h; cases h with | @unwrap r k => have := C_pos r (k + 1); omega | @call r _ _ _ => have := C_pos (r + 1) 0; omega | _ => contradiction
  step_bad := fun b hb => by subst hb; exact ⟨some 0, 1, .base, (fun _ hx => Option.some.inj hx.symm), rfl⟩
theorem gPreSafeB2 (pol : Policy2) : PreSafeB (GR2 pol) PreU (· = 1) where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, h0⟩; rfl; exact absurd rfl h0
  zero_r _ h := by rcases h with rfl | ⟨h1, _⟩; rfl; omega
  bad_down _ _ h hb := by rcases h with rfl | ⟨rfl, _⟩; exact hb; rfl
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨rfl, _⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by
        cases hr with
        | base | absorb => decide
        | unwrap => exact Nat.ne_of_gt (C_pos _ _)
        | call _ =>
          unfold gDrop2; split; exact Nat.ne_of_gt (C_pos _ _)
          cases pol with
          | plainSub | sumShift _ | sum1_2 => dsimp only; decide
          | midClamp | midClamp2 | parityClamp => dsimp only; split; exact Nat.ne_of_gt (C_pos _ _); decide
      exact ⟨none, 1, .absorb, (fun _ hx => by cases hx), Or.inr ⟨rfl, hb0⟩⟩
abbrev GM2 (pol : Policy2) := MarkedB (GR2 pol) PreU
theorem gWrap2 {pol Γ t r k} (h : GM2 pol (push Γ none) t (C r k)) : GM2 pol Γ (lam t) (C r (k + 1)) := by
  apply MarkedB.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C r (k + 1) = z at rel
  cases rel with | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | call _ => have := C_inj he; omega | unwrap => obtain ⟨rfl, e⟩ := C_inj he; cases Nat.succ.inj e; exact h
theorem gQuiet2 {pol Γ t} (h : GM2 pol (push Γ none) t 1) : GM2 pol Γ (lam t) 1 := by
  have hwk : ∀ {Δ1 Δ2 u k}, GM2 pol Δ1 u k → (∀ i x, Δ1 i x → Δ2 i x) → GM2 pol Δ2 u k := by
    intro Δ1 Δ2 u k hm hs; induction hm generalizing Δ2 with
    | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
    | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
    | sub _ hp ih => exact .sub (ih hs) hp
  apply MarkedB.abs (by decide); intro a b rel; generalize he : (1 : Nat) = z at rel
  cases rel with | base | absorb => exact hwk h (fun i j hi => by cases i with | zero => cases hi | succ i => exact hi) | unwrap | call _ => have := C_inj (r := 0) (k := 0) he; omega
theorem gFunc2 {pol Γ t r} (h : ∀ s k, gGuard2 pol (r + 1) s k = true → GM2 pol (push Γ (some (C s k))) t (gDrop2 pol (r + 1) s k)) : GM2 pol Γ (lam t) (C (r + 1) 0) := by
  apply MarkedB.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C (r + 1) 0 = z at rel
  cases rel with | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | unwrap => have := C_inj he; omega | call hg => obtain ⟨e1, _⟩ := C_inj he; cases Nat.succ.inj e1; exact h _ _ hg
theorem gPeel2 {pol Γ f a r k} (hf : GM2 pol Γ f (C r (k + 1))) : GM2 pol Γ (app f a) (C r k) := .ap hf .unwrap (fun _ h => by cases h)
theorem gIgnore2 {pol Γ f a} (hf : GM2 pol Γ f 1) : GM2 pol Γ (app f a) 1 := .ap hf .absorb (fun _ h => by cases h)
theorem gCall2 {pol Γ f a r s k} (hf : GM2 pol Γ f (C (r + 1) 0)) (ha : GM2 pol Γ a (C s k)) (hg : gGuard2 pol (r + 1) s k = true) : GM2 pol Γ (app f a) (gDrop2 pol (r + 1) s k) := .ap hf (.call hg) (fun _ h => by cases h; exact ha)
theorem gSub1 {pol Γ t r k} (h : GM2 pol Γ t 1) : GM2 pol Γ t (C r k) := .sub h (Or.inr ⟨rfl, Nat.ne_of_gt (C_pos r k)⟩)
theorem gDrop2_chain {pol Γ f a r' m s k R} (hsub : pol.isSub = true) (hg : gGuard2 pol R s k = true) (hle : pol = .plainSub ∨ m + (r' + 1) ≤ R)
    (hf : GM2 pol Γ f (C (r' + 1) 0)) (ha : GM2 pol Γ a (if m == 0 then C s k else gDrop2 pol m s k)) : GM2 pol Γ (app f a) (gDrop2 pol (m + (r' + 1)) s k) := by
  have hmk_g : ∀ d, d ≤ m → d ≤ k → gGuard2 pol (r' + 1) s (k - d) = true := fun d _ _ => by
    cases pol with
    | plainSub => rfl | midClamp | midClamp2 | parityClamp => cases hsub
    | sumShift δ =>
      have hle' : m + (r' + 1) ≤ R := hle.resolve_left (fun h => by cases h)
      simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; exact Or.inr (by omega)
    | sum1_2 =>
      have hle' : m + (r' + 1) ≤ R := hle.resolve_left (fun h => by cases h)
      simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; right; split at hR <;> split <;> simp_all <;> omega
  by_cases hm0 : m = 0
  · subst hm0; simp only [BEq.refl, ↓reduceIte, Nat.zero_add] at ha ⊢; exact gCall2 hf ha (by simpa using hmk_g 0 (Nat.le_refl 0) (Nat.zero_le k))
  · have hmB : (m == 0) = false := beq_false_of_ne hm0; simp only [hmB, Bool.false_eq_true, ↓reduceIte] at ha
    cases pol with | midClamp | midClamp2 | parityClamp => cases hsub | plainSub | sumShift δ | sum1_2 =>
      unfold gDrop2 at ha ⊢; by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte] at ha; have hres := gCall2 hf ha (hmk_g m (Nat.le_refl m) hmk); unfold gDrop2 at hres
        by_cases hmr : m + (r' + 1) ≤ k
        · simp only [hmr, ↓reduceIte]; simp only [show r' + 1 ≤ k - m by omega, ↓reduceIte] at hres; simpa [show k - m - (r' + 1) = k - (m + (r' + 1)) by omega] using hres
        · simp only [hmr, ↓reduceIte]; simpa [show ¬ (r' + 1 ≤ k - m) by omega] using hres
      · simp only [hmk, ↓reduceIte] at ha; simp only [show ¬ (m + (r' + 1) ≤ k) by omega, ↓reduceIte]
        simpa [gDrop2] using gCall2 hf (by simpa [C] using ha) (by simp [gGuard2] : gGuard2 _ (r' + 1) 0 0 = true)
theorem gDrop2_midStep {pol Γ f a m s k R} (hpol : pol = .midClamp ∨ pol = .midClamp2) (hk : 1 ≤ k) (_hm1 : 1 ≤ m) (hle : m + 1 ≤ R) (hg : gGuard2 pol R s k = true)
    (hf : GM2 pol Γ f (gDrop2 pol m s k)) (ha : GM2 pol Γ a (C s (k + 1))) : GM2 pol Γ (app f a) (gDrop2 pol (m + 1) s k) := by
  have hd : ∀ r, gDrop2 pol r s k = if r ≤ k then C s (k - r) else if k > 0 && s > 0 then C s 0 else 1 := fun r => by rcases hpol with rfl | rfl <;> rfl
  rw [hd m] at hf; rw [hd (m + 1)]; by_cases hgt : m + 1 ≤ k
  · simp only [show m ≤ k by omega, ↓reduceIte] at hf; simp only [hgt, ↓reduceIte]; rw [show k - m = (k - (m + 1)) + 1 by omega] at hf; exact gPeel2 hf
  · simp only [hgt, ↓reduceIte]
    have hks : s = 0 ∨ k < s := by rcases hpol with rfl | rfl <;> simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hg; rcases hg with ((h1 | h2) | h3) | h4; omega; exact Or.inl h2; omega; exact Or.inr h4; rcases hg with (h1 | h2) | ⟨⟨_, h4⟩, _⟩; exact Or.inl h1; omega; exact Or.inr h4
    rcases hks with rfl | hks
    · simp only [Nat.lt_irrefl, decide_false, Bool.and_false]; by_cases hmk : m ≤ k; simp only [hmk, ↓reduceIte] at hf; rw [show k - m = 0 by omega] at hf; exact gIgnore2 hf; simp only [hmk, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.and_false] at hf; exact gIgnore2 hf
    · have hkpos : k > 0 ∧ s > 0 := ⟨by omega, by omega⟩; simp only [decide_eq_true hkpos.1, decide_eq_true hkpos.2, Bool.and_self, ↓reduceIte]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hmf0 : GM2 pol Γ f (C (s' + 1) 0) := by by_cases hmk : m ≤ k; simp only [hmk, ↓reduceIte] at hf; rwa [show k - m = 0 by omega] at hf; simpa [hmk, decide_eq_true hkpos.1, decide_eq_true hkpos.2] using hf
      have hgr : gGuard2 pol (s' + 1) (s' + 1) (k + 1) = true := by rcases hpol with rfl | rfl <;> (simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]; by_cases he : k + 1 = s' + 1); exact Or.inl (Or.inr (by omega)); exact Or.inr (by omega); exact Or.inl (Or.inr (by omega)); exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
      have hc := gCall2 hmf0 ha hgr; have hd1 : gDrop2 pol (s' + 1) (s' + 1) (k + 1) = if s' + 1 ≤ k + 1 then C (s' + 1) (k + 1 - (s' + 1)) else if k + 1 > 0 && s' + 1 > 0 then C (s' + 1) 0 else 1 := by rcases hpol with rfl | rfl <;> rfl
      rw [hd1] at hc; by_cases he : s' + 1 ≤ k + 1
      · simp only [he, ↓reduceIte] at hc; simpa [show k + 1 - (s' + 1) = 0 by omega] using hc
      · have hk1 : k + 1 > 0 ∧ s' + 1 > 0 := ⟨by omega, by omega⟩; simpa [he, decide_eq_true hk1.1, decide_eq_true hk1.2] using hc
theorem gDrop2_parityStep {Γ f a m s k R} (hk : 1 ≤ k) (_hm1 : 1 ≤ m) (hle : m + 1 ≤ R) (hg : gGuard2 .parityClamp R s k = true)
    (hf : GM2 .parityClamp Γ f (gDrop2 .parityClamp m s k)) (ha : GM2 .parityClamp Γ a (C s (k + 2))) : GM2 .parityClamp Γ (app f a) (gDrop2 .parityClamp (m + 1) s k) := by
  unfold gDrop2 at hf ⊢; by_cases hgt : m + 1 ≤ k
  · simp only [show m ≤ k by omega, ↓reduceIte] at hf; simp only [hgt, ↓reduceIte]; rw [show k - m = (k - (m + 1)) + 1 by omega] at hf; exact gPeel2 hf
  · simp only [hgt, ↓reduceIte]
    have hks : s = 0 ∨ k < s := by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg; rcases hg with ((h1 | h2) | h3) | h4; omega; exact Or.inl h2; omega; exact Or.inr h4
    rcases hks with rfl | hks
    · simp only [Nat.lt_irrefl, decide_false, Bool.and_false]; by_cases hmk : m ≤ k; simp only [hmk, ↓reduceIte] at hf; rw [show k - m = 0 by omega] at hf; exact gIgnore2 hf; simp only [hmk, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.and_false] at hf; exact gIgnore2 hf
    · have hkpos : k > 0 ∧ s > 0 := ⟨by omega, by omega⟩; simp only [decide_eq_true hkpos.1, decide_eq_true hkpos.2, Bool.and_self, ↓reduceIte]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      by_cases hparS : (s' + 1 - k) % 2 = 1
      · simp only [hparS, BEq.refl, ↓reduceIte]; by_cases hparM : (m - k) % 2 = 1
        · have hlt : ¬ (m ≤ k) := by omega
          simp only [hlt, ↓reduceIte, decide_eq_true hkpos.1, decide_eq_true hkpos.2, Bool.and_self, hparS, BEq.refl, hparM] at hf; rw [show (m + 1 - k) % 2 = 0 by omega]; exact gPeel2 hf
        · have hmf0 : GM2 .parityClamp Γ f (C (s' + 1) 0) := by
            by_cases hmk : m ≤ k; simp only [hmk, ↓reduceIte] at hf; rwa [show k - m = 0 by omega] at hf
            simp only [hmk, ↓reduceIte, decide_eq_true hkpos.1, decide_eq_true hkpos.2, Bool.and_self, hparS, BEq.refl] at hf; rwa [show (m - k) % 2 = 0 by omega] at hf
          rw [show (m + 1 - k) % 2 = 1 by omega]
          have hgr : gGuard2 .parityClamp (s' + 1) (s' + 1) (k + 2) = true := by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; by_cases hle' : s' + 1 ≤ k + 2; exact Or.inl (Or.inr hle'); exact Or.inr (by omega)
          have hc := gCall2 hmf0 ha hgr; unfold gDrop2 at hc; by_cases hle' : s' + 1 ≤ k + 2
          · simp only [hle', ↓reduceIte] at hc; rwa [show k + 2 - (s' + 1) = 1 by omega] at hc
          · have hk2 : k + 2 > 0 ∧ s' + 1 > 0 := ⟨by omega, by omega⟩; simp only [hle', ↓reduceIte, decide_eq_true hk2.1, decide_eq_true hk2.2, Bool.and_self, show (s' + 1 - (k + 2)) % 2 = 1 by omega, BEq.refl] at hc; exact hc
      · have hp0 : ((s' + 1 - k) % 2 == 1) = false := by cases hq : (s' + 1 - k) % 2 with | zero => rfl | succ n => cases n with | zero => exact absurd hq hparS | succ _ => omega
        simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        have hmf0 : GM2 .parityClamp Γ f (C (s' + 1) 0) := by by_cases hmk : m ≤ k; simp only [hmk, ↓reduceIte] at hf; rwa [show k - m = 0 by omega] at hf; simpa [hmk, decide_eq_true hkpos.1, decide_eq_true hkpos.2, hp0] using hf
        have hgr : gGuard2 .parityClamp (s' + 1) (s' + 1) (k + 2) = true := by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; by_cases hle' : s' + 1 ≤ k + 2; exact Or.inl (Or.inr hle'); exact Or.inr (by omega)
        have hc := gCall2 hmf0 ha hgr; unfold gDrop2 at hc; by_cases hle' : s' + 1 ≤ k + 2
        · simp only [hle', ↓reduceIte] at hc; rwa [show k + 2 - (s' + 1) = 0 by omega] at hc
        · have hk2 : k + 2 > 0 ∧ s' + 1 > 0 := ⟨by omega, by omega⟩
          have hp2 : ((s' + 1 - (k + 2)) % 2 == 1) = false := by have h0 : (s' + 1 - (k + 2)) % 2 = 0 := (by omega); rw [h0]; rfl
          simp only [hle', ↓reduceIte, decide_eq_true hk2.1, decide_eq_true hk2.2, Bool.and_self, hp2, Bool.false_eq_true] at hc; exact hc
def gGuardSym2 (pol : Policy2) (lbs : List RLin) (rf ra : RLin) (ka : Nat) : Bool := match pol with
  | .plainSub => true
  | .sumShift δ => (ra == RLin.const 0) || leRate lbs (rf.addConst δ) (ra.addConst ka)
  | .sum1_2 => (ra == RLin.const 0) || leRate lbs (rf.addConst 2) (ra.addConst ka) || (rf == RLin.const 1 && leRate lbs (RLin.const 2) (ra.addConst ka))
  | .midClamp | .parityClamp => (ka == 0) || (ra == RLin.const 0) || leRate lbs rf (RLin.const ka) || leRate lbs (RLin.const (ka + 1)) ra || leRate lbs rf ra
  | .midClamp2 => (ra == RLin.const 0) || leRate lbs rf (RLin.const ka) || (ka != 1 && leRate lbs (RLin.const 2) ra && (leRate lbs (RLin.const (ka + 1)) ra || leRate lbs rf ra))
theorem gGuardSym2_sound {pol lbs rf ra ka} (h : gGuardSym2 pol lbs rf ra ka = true) (ρ) (hlb : LbsOk lbs ρ) : gGuard2 pol (rf.eval ρ) (ra.eval ρ) ka = true := by
  cases pol with
  | plainSub => rfl
  | sumShift δ => simp only [gGuardSym2, Bool.or_eq_true, beq_iff_eq] at h; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; rcases h with h0 | hle; left; rw [h0]; rfl; right; have := leRate_sound hle ρ hlb; rw [RLin.eval_addConst, RLin.eval_addConst] at this; omega
  | sum1_2 =>
    simp only [gGuardSym2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with (h0 | hle) | ⟨hr1, hle⟩
    · left; rw [h0]; rfl
    · right; have := leRate_sound hle ρ hlb; rw [RLin.eval_addConst, RLin.eval_addConst] at this; split <;> omega
    · right; rw [hr1, RLin.eval_const]; have := leRate_sound hle ρ hlb; rw [RLin.eval_const, RLin.eval_addConst] at this; simp only [↓reduceIte]; omega
  | midClamp | parityClamp =>
    simp only [gGuardSym2, Bool.or_eq_true, beq_iff_eq] at h; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with (((h0 | h1) | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr (by rw [h1]; rfl)))
    · exact Or.inl (Or.inr (by have := leRate_sound h2 ρ hlb; rw [RLin.eval_const] at this; omega))
    · exact Or.inr (by have := leRate_sound h3 ρ hlb; rw [RLin.eval_const] at this; omega)
    · have := leRate_sound h4 ρ hlb; by_cases hle : rf.eval ρ ≤ ka; exact Or.inl (Or.inr hle); exact Or.inr (by omega)
  | midClamp2 =>
    simp only [gGuardSym2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    rcases h with (h0 | h1) | ⟨⟨hkne1, hra2⟩, h3⟩
    · exact Or.inl (Or.inl (by rw [h0]; rfl))
    · exact Or.inl (Or.inr (by have := leRate_sound h1 ρ hlb; rw [RLin.eval_const] at this; omega))
    · have h2 := leRate_sound hra2 ρ hlb; rw [RLin.eval_const] at h2
      rcases h3 with hlt | hle
      · have := leRate_sound hlt ρ hlb; rw [RLin.eval_const] at this; exact Or.inr ⟨⟨hkne1, by omega⟩, h2⟩
      · have := leRate_sound hle ρ hlb; by_cases hle' : rf.eval ρ ≤ ka; exact Or.inl (Or.inr hle'); exact Or.inr ⟨⟨hkne1, by omega⟩, h2⟩
def applyFixed2 (pol : Policy2) (lbs : List RLin) (rf ra : RLin) (ka : Nat) : Option (RLin × Nat) :=
  if ra == RLin.const 0 && ka == 0 then some (RLin.const 0, 0)
  else if !gGuardSym2 pol lbs rf ra ka then none
  else if ka == 0 then some (RLin.const 0, 0)
  else if leRate lbs (RLin.const (ka + 1)) rf then match pol with
    | .midClamp | .midClamp2 => if leRate lbs (RLin.const 1) ra then some (ra, 0) else if ra == RLin.const 0 then some (RLin.const 0, 0) else none
    | .parityClamp => if ra == RLin.const 0 then some (RLin.const 0, 0) else if ka == 1 && leRate lbs (RLin.const 1) ra && (ra == rf.addConst 1 || rf == ra.addConst 1) then some (ra, 0) else none
    | _ => some (RLin.const 0, 0)
  else if (pol == .midClamp || pol == .midClamp2) && leRate lbs (RLin.const ka) rf && leRate lbs (RLin.const 1) ra then some (ra, 0)
  else if pol == .parityClamp && ka == 1 && leRate lbs (RLin.const 1) ra && (ra == rf.addConst 1 || rf == ra.addConst 1) then some (ra, 0)
  else if pol.isSub && leRate lbs (RLin.const ka) rf then some (ra, 0)
  else match rf with | ⟨c, []⟩ => if c ≤ ka then some (ra, ka - c) else none | _ => none
theorem applyFixed2_sound {pol lbs rf ra ka res Γ f a ρ} (h : applyFixed2 pol lbs rf ra ka = some res) (hlb : LbsOk lbs ρ) (hrf : 1 ≤ rf.eval ρ)
    (hf : GM2 pol Γ f (C (rf.eval ρ) 0)) (ha : GM2 pol Γ a (C (ra.eval ρ) ka)) : GM2 pol Γ (app f a) (C (res.1.eval ρ) res.2) := by
  obtain ⟨rf', hrf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rf.eval ρ ≠ 0); rw [Nat.succ_eq_add_one] at hrf'; rw [hrf'] at hf
  have hpar1 : ∀ (rfv rav : Nat), 1 ≤ rfv → 1 ≤ rav → (rav = rfv + 1 ∨ rfv = rav + 1) → gDrop2 .parityClamp rfv rav 1 = C rav 0 := by
    intro rfv rav h1 h2 hdiff; unfold gDrop2; by_cases hle : rfv ≤ 1; simp only [hle, ↓reduceIte, show 1 - rfv = 0 by omega]
    simp only [hle, ↓reduceIte, show (1 > 0) = True by decide, decide_true, decide_eq_true (by omega : rav > 0), Bool.true_and]
    by_cases hp : (rav - 1) % 2 = 1; simp only [hp, BEq.refl, ↓reduceIte, show (rfv - 1) % 2 = 0 by omega]
    have hp0 : ((rav - 1) % 2 == 1) = false := by cases hq : (rav - 1) % 2 with | zero => rfl | succ n => cases n with | zero => exact absurd hq hp | succ _ => omega
    simp only [hp0, Bool.false_eq_true, ↓reduceIte]
  unfold applyFixed2 at h; split at h
  · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at ha
    have hg0 : gGuard2 pol (rf' + 1) 0 0 = true := by cases pol <;> simp [gGuard2]
    have hd0 : gDrop2 pol (rf' + 1) 0 0 = 1 := by cases pol <;> simp [gDrop2]
    simpa [RLin.const, RLin.eval, C, hd0] using gCall2 hf (by simpa [RLin.const, RLin.eval, C] using ha) hg0
  · split at h <;> try (cases h; done)
    rename_i hgdB; have hgd : gGuard2 pol (rf' + 1) (ra.eval ρ) ka = true := hrf' ▸ gGuardSym2_sound (by simpa using hgdB) ρ hlb
    have hcall := gCall2 hf ha hgd; split at h
    · rename_i hka0; cases Option.some.inj h; have hka := (beq_iff_eq ..).mp hka0; rw [show gDrop2 pol (rf' + 1) (ra.eval ρ) ka = 1 by rw [hka]; cases pol <;> simp [gDrop2]] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
    · split at h
      · rename_i hka0 hgt; have hka_pos : 0 < ka := by have : ka ≠ 0 := fun e => hka0 ((beq_iff_eq ..).mpr e); omega
        have hrf_gt : ka + 1 ≤ rf' + 1 := by have := leRate_sound hgt ρ hlb; rw [hrf', RLin.eval_const] at this; omega
        cases pol with
        | plainSub | sumShift _ | sum1_2 => cases Option.some.inj h; unfold gDrop2 at hcall; simp only [show ¬ (rf' + 1 ≤ ka) by omega, ↓reduceIte] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
        | midClamp | midClamp2 =>
          dsimp only at h; split at h
          · rename_i hra1; cases Option.some.inj h; have hra_pos : 0 < ra.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
            unfold gDrop2 at hcall; simp only [show ¬ (rf' + 1 ≤ ka) by omega, ↓reduceIte] at hcall; simpa [decide_eq_true hka_pos, decide_eq_true hra_pos] using hcall
          · split at h <;> try (cases h; done)
            rename_i _ hra0; cases Option.some.inj h; have hz := (beq_iff_eq ..).mp hra0; unfold gDrop2 at hcall; simp only [show ¬ (rf' + 1 ≤ ka) by omega, ↓reduceIte, hz] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
        | parityClamp =>
          dsimp only at h; split at h
          · rename_i hra0; cases Option.some.inj h; have hz := (beq_iff_eq ..).mp hra0; unfold gDrop2 at hcall; simp only [show ¬ (rf' + 1 ≤ ka) by omega, ↓reduceIte, hz] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
          · split at h <;> try (cases h; done)
            rename_i _ hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; obtain ⟨⟨rfl, hra1⟩, hdiff⟩ := hcond
            have hra_pos : 1 ≤ ra.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
            have hd : ra.eval ρ = (rf' + 1) + 1 ∨ (rf' + 1) = ra.eval ρ + 1 := by rcases hdiff with he | he; left; rw [he, RLin.eval_addConst, hrf']; right; rw [← hrf', he, RLin.eval_addConst]
            rwa [hpar1 (rf' + 1) (ra.eval ρ) (by omega) hra_pos hd] at hcall
      · split at h
        · rename_i hka0 _ hmc1; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmc1; obtain ⟨⟨hpol, hrfk⟩, hra1⟩ := hmc1
          have hka_pos : 0 < ka := by have : ka ≠ 0 := fun e => hka0 ((beq_iff_eq ..).mpr e); omega
          have hge : ka ≤ rf' + 1 := by have := leRate_sound hrfk ρ hlb; rw [hrf', RLin.eval_const] at this; omega
          have hra_pos : 0 < ra.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
          rcases hpol with rfl | rfl <;> (unfold gDrop2 at hcall; by_cases hle : rf' + 1 ≤ ka; simp only [hle, ↓reduceIte] at hcall; simpa [show ka - (rf' + 1) = 0 by omega] using hcall; simp only [hle, ↓reduceIte, decide_eq_true hra_pos, decide_eq_true hka_pos, Bool.and_self] at hcall; exact hcall)
        · split at h
          · rename_i hpc1; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpc1; obtain ⟨⟨⟨hpol, rfl⟩, hra1⟩, hdiff⟩ := hpc1; subst hpol
            have hra_pos : 1 ≤ ra.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
            have hd : ra.eval ρ = (rf' + 1) + 1 ∨ (rf' + 1) = ra.eval ρ + 1 := by rcases hdiff with he | he; left; rw [he, RLin.eval_addConst, hrf']; right; rw [← hrf', he, RLin.eval_addConst]
            rwa [hpar1 (rf' + 1) (ra.eval ρ) (by omega) hra_pos hd] at hcall
          · split at h
            · rename_i hsub1; cases Option.some.inj h; simp only [Bool.and_eq_true] at hsub1; have hge : ka ≤ rf' + 1 := by have := leRate_sound hsub1.2 ρ hlb; rw [hrf', RLin.eval_const] at this; omega
              cases pol with | midClamp | midClamp2 | parityClamp => cases hsub1.1 | plainSub | sumShift _ | sum1_2 => unfold gDrop2 at hcall; by_cases hle : rf' + 1 ≤ ka; simp only [hle, ↓reduceIte] at hcall; rwa [show ka - (rf' + 1) = 0 by omega] at hcall; simp only [hle, ↓reduceIte] at hcall; exact gSub1 hcall
            · cases hpf : rf with | mk c vs => cases vs with | cons _ _ => simp [hpf] at h | nil =>
              simp only [hpf] at h; (split at h <;> try (cases h; done)); rename_i hcle; cases Option.some.inj h; have hceq : rf' + 1 = c := by rw [← hrf', hpf]; simp [RLin.eval]
              unfold gDrop2 at hcall; simp only [hceq, hcle, ↓reduceIte] at hcall; exact hcall
inductive GArgVal2 where | quiet | fixed (r : RLin) (k : Nat) | sym (plus : Nat) (minus : RLin) | symLe (minus cap : RLin) deriving DecidableEq
def GArgVal2.Holds (pol : Policy2) (ρ : Nat → Nat) (s k : Nat) (Γ : Env) (t : Term) : GArgVal2 → Prop
  | .quiet => GM2 pol Γ t 1 | .fixed r j => GM2 pol Γ t (C (r.eval ρ) j)
  | .sym p m => GM2 pol Γ t (if m.eval ρ == 0 then C s (k + p) else gDrop2 pol (m.eval ρ) s (k + p))
  | .symLe m cap => if m.eval ρ ≤ k then GM2 pol Γ t (C s (k - m.eval ρ)) else GM2 pol Γ t 1 ∨ (1 ≤ s ∧ ∃ k', s + k' < cap.eval ρ ∧ GM2 pol Γ t (C s k'))
def Policy2.isSumShift : Policy2 → Bool | .sumShift _ => true | _ => false
def evalGArg2 (pol : Policy2) (lbs : List RLin) (ev : List (Option (RLin × Nat)) → Term → Option (RLin × Nat)) (R : RLin) (d : Nat) (env : List (Option (RLin × Nat))) : Term → Option GArgVal2
  | var i => if i == d then some (.sym 0 (RLin.const 0)) else if i < d then none else match env[i - d - 1]? with | some (some (r, k)) => if r == RLin.const 0 && k == 0 then some .quiet else some (.fixed r k) | _ => none
  | lam b => match evalGArg2 pol lbs ev R (d + 1) env b with
    | some .quiet => some .quiet | some (.fixed r k) => some (.fixed r (k + 1))
    | some (.sym p m) => if m == RLin.const 0 then some (.sym (p + 1) (RLin.const 0)) else if p == 0 && m == RLin.const 1 then some (.sym 0 (RLin.const 0)) else if pol.isSub && p == 0 && 1 ≤ m.c then some (.sym 0 m.pred) else none
    | _ => match ev (List.replicate (d + 1) none ++ env) (lam b) with
      | some (r, k) => if r == RLin.const 0 && k == 0 then some .quiet else some (.fixed r k) | none => none
  | app f a => match evalGArg2 pol lbs ev R d env f with
    | some .quiet => some .quiet | some (.fixed r (k + 1)) => some (.fixed r k)
    | some (.sym (p + 1) m) => if m == RLin.const 0 then some (.sym p (RLin.const 0)) else none
    | some (.sym 0 m) =>
      if m == RLin.const 0 then if pol == .plainSub || leRate lbs (RLin.const 1) R then some (.sym 0 (RLin.const 1)) else none
      else if pol == .midClamp2 && m == RLin.const 1 && leRate lbs (RLin.const 2) R then some (.sym 0 (RLin.const 2))
      else if pol == .midClamp || pol == .midClamp2 then match evalGArg2 pol lbs ev R d env a with | some (.sym 1 ma) => if ma == RLin.const 0 && leRate lbs (RLin.const 1) m && leRate lbs (m.addConst 1) R then some (.sym 0 (m.addConst 1)) else none | _ => none
      else if pol == .parityClamp then match evalGArg2 pol lbs ev R d env a with | some (.sym 2 ma) => if ma == RLin.const 0 && leRate lbs (RLin.const 1) m && leRate lbs (m.addConst 1) R then some (.sym 0 (m.addConst 1)) else none | _ => none
      else if pol == .plainSub || pol == .sumShift 0 || pol == .sumShift 1 then match evalGArg2 pol lbs ev R d env a with | some (.sym 0 ma) => if ma == RLin.const 0 then some (.symLe (m.addConst 1) (m.addConst 1)) else none | _ => none
      else none
    | some (.fixed r 0) =>
      if leRate lbs (RLin.const 1) r then match evalGArg2 pol lbs ev R d env a with
        | some .quiet => some .quiet
        | some (.fixed ra ka) => match applyFixed2 pol lbs r ra ka with | none => none | some (r', k') => if r' == RLin.const 0 && k' == 0 then some .quiet else some (.fixed r' k')
        | some (.symLe m cap) =>
          if (pol == .plainSub && leRate lbs cap (r.addConst 1)) || (pol.isSumShift && leRate lbs (RLin.add m r) R && leRate lbs cap (RLin.scale2 r)) then some (.sym 0 (RLin.add m r)) else none
        | some (.sym p m) =>
          if m == RLin.const 0 then
            if p == 0 && (pol == .plainSub || leRate lbs r R) then some (.sym 0 r)
            else if 1 ≤ p && p ≤ r.c && (pol == .plainSub || (pol.isSub && leRate lbs r (R.addConst p) && (pol != .sum1_2 || leRate lbs (RLin.const 2) R || leRate lbs r (RLin.const p)))) then some (.sym 0 (subConst r p)) else none
          else if p == 0 && (pol == .plainSub || (pol.isSub && leRate lbs (RLin.add m r) R)) then some (.sym 0 (RLin.add m r)) else none
        | none => none
      else none
    | _ => none
theorem evalGArg2_sound {pol lbs ev R d env t v} (h : evalGArg2 pol lbs ev R d env t = some v) (ρ : Nat → Nat) (hlb : LbsOk lbs ρ)
    (hev : ∀ env' u p, ev env' u = some p → (∀ (i : Nat) (r : RLin) j, env'[i]? = some (some (r, j)) → ∀ x ∈ r.vs, x < lbs.length) → ∀ Γ', (∀ (i : Nat) (r : RLin) j, env'[i]? = some (some (r, j)) → Γ' i (C (r.eval ρ) j)) → GM2 pol Γ' u (C (p.1.eval ρ) p.2))
    (henvV : ∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → ∀ x ∈ r.vs, x < lbs.length) (s k : Nat) (hk : 1 ≤ k) (_hRpos : 1 ≤ R.eval ρ) (hg : gGuard2 pol (R.eval ρ) s k = true) (Γ : Env) (hd : Γ d (C s k))
    (he : ∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → Γ (d + 1 + i) (C (r.eval ρ) j)) : v.Holds pol ρ s k Γ t := by
  have hevFall : ∀ {d' : Nat} {Γ' : Env} {u : Term} {v' : GArgVal2}, (∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → Γ' (d' + 1 + i) (C (r.eval ρ) j)) →
      (match ev (List.replicate (d' + 1) none ++ env) u with | some (r, k) => if r == RLin.const 0 && k == 0 then some .quiet else some (.fixed r k) | none => none) = some v' → v'.Holds pol ρ s k Γ' u := by
    intro d' Γ' u v' he' hm; cases hEv : ev (List.replicate (d' + 1) none ++ env) u with | none => simp [hEv] at hm | some p =>
      simp only [hEv] at hm; have hgm := hev _ u p hEv (fun i r j hi => by by_cases hlt : i < d' + 1; rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hi; simp [hlt] at hi; rw [List.getElem?_append_right (by simp; omega)] at hi; simp only [List.length_replicate] at hi; exact henvV _ r j hi) Γ' (fun i r j hi => by by_cases hlt : i < d' + 1; rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hi; simp [hlt] at hi; rw [List.getElem?_append_right (by simp; omega)] at hi; simp only [List.length_replicate] at hi; rw [show i = d' + 1 + (i - (d' + 1)) by omega]; exact he' _ r j hi)
      split at hm; rename_i hz; cases Option.some.inj hm; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hgm; simpa [GArgVal2.Holds, RLin.const, RLin.eval, C] using hgm; cases Option.some.inj hm; exact hgm
  induction t generalizing d Γ v with
  | var i =>
    simp only [evalGArg2] at h; split at h
    · rename_i eq; cases Option.some.inj h; simpa [GArgVal2.Holds, RLin.const, RLin.eval] using MarkedB.ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _; cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some p =>
        simp only [hl] at h; have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
        split at h; rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; have h1 := he (i - d - 1) p.1 p.2 hl; rw [hz.1, hz.2, eq] at h1; simpa [GArgVal2.Holds, RLin.const, RLin.eval, C] using MarkedB.ref h1; cases Option.some.inj h; exact MarkedB.ref (eq ▸ he _ _ _ hl)
  | lam b ih =>
    simp only [evalGArg2] at h; cases hb : evalGArg2 pol lbs ev R (d + 1) env b with | none => simp only [hb] at h; exact hevFall he h | some bv =>
      have sub := ih hb (push Γ none) hd (fun i r j hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i r j hi)
      cases bv with | quiet => simp [hb] at h; subst h; exact gQuiet2 sub | fixed _ _ => simp [hb] at h; subst h; exact gWrap2 sub | symLe _ _ => simp only [hb] at h; exact hevFall he h | sym p m =>
        simp only [hb] at h; split at h
        · rename_i hm0; cases Option.some.inj h; have hm := (beq_iff_eq ..).mp hm0; subst hm; simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at sub ⊢; exact gWrap2 sub
        · split at h
          · rename_i _ h01; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at h01; rcases h01 with ⟨rfl, rfl⟩; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, gDrop2, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, show 1 ≤ k' + 1 by omega, Nat.add_sub_cancel] at sub ⊢; simpa using gWrap2 sub
          · (split at h <;> try (cases h; done)); rename_i _ _ hps; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hps; obtain ⟨⟨hpol, rfl⟩, hmc⟩ := hps
            have hmp : m.pred.eval ρ + 1 = m.eval ρ := by cases m with | mk c vs => simp [RLin.pred, RLin.eval] at hmc ⊢; omega
            have hmne : (m.eval ρ == 0) = false := beq_false_of_ne (by omega); simp only [GArgVal2.Holds, Nat.add_zero, hmne, Bool.false_eq_true, ↓reduceIte] at sub ⊢
            cases pol with
            | midClamp | midClamp2 | parityClamp => cases hpol
            | plainSub | sumShift _ | sum1_2 =>
              simp only [gDrop2] at sub ⊢; by_cases hle : m.eval ρ ≤ k
              · simp only [hle, ↓reduceIte] at sub; by_cases hmp0 : m.pred.eval ρ = 0; simp only [hmp0, BEq.refl, ↓reduceIte]; simpa [show k - m.eval ρ + 1 = k by omega] using gWrap2 sub; simp only [beq_false_of_ne hmp0, Bool.false_eq_true, ↓reduceIte, show m.pred.eval ρ ≤ k by omega]; simpa [show k - m.eval ρ + 1 = k - m.pred.eval ρ by omega] using gWrap2 sub
              · simp only [hle, ↓reduceIte] at sub; have hq := gQuiet2 sub; by_cases hmp0 : m.pred.eval ρ = 0; simp only [hmp0, BEq.refl, ↓reduceIte]; exact gSub1 hq; simp only [beq_false_of_ne hmp0, Bool.false_eq_true, ↓reduceIte]; by_cases hle2 : m.pred.eval ρ ≤ k; simp only [hle2, ↓reduceIte]; exact gSub1 hq; simp only [hle2, ↓reduceIte]; exact hq
  | app f a il ir =>
    simp only [evalGArg2] at h; cases hf : evalGArg2 pol lbs ev R d env f with | none => simp [hf] at h | some fv =>
      have mf := il hf Γ hd he
      cases fv with
      | quiet => simp [hf] at h; subst h; exact gIgnore2 mf
      | symLe _ _ => simp [hf] at h
      | fixed r j => cases j with | succ _ => simp [hf] at h; subst h; exact gPeel2 mf | zero =>
          simp only [GArgVal2.Holds] at mf; simp only [hf] at h; split at h <;> try (cases h; done)
          rename_i hr1; have hrpos : 1 ≤ r.eval ρ := by have := leRate_sound hr1 ρ hlb; simpa [RLin.const, RLin.eval] using this
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0); rw [Nat.succ_eq_add_one] at hr'
          cases ha : evalGArg2 pol lbs ev R d env a with | none => simp [ha] at h | some av =>
            have ma := ir ha Γ hd he; cases av with
            | quiet => simp [ha] at h; subst h; rw [hr'] at mf; have hg0 : gGuard2 pol (r' + 1) 0 0 = true := (by cases pol <;> simp [gGuard2]); have hd0 : gDrop2 pol (r' + 1) 0 0 = 1 := (by cases pol <;> simp [gDrop2]); simpa [GArgVal2.Holds, hd0] using gCall2 mf (by simpa [GArgVal2.Holds, C] using ma) hg0
            | fixed ra ka => simp only [ha] at h; cases hap : applyFixed2 pol lbs r ra ka with | none => simp [hap] at h | some p => simp only [hap] at h; have hres := applyFixed2_sound hap hlb hrpos mf ma; split at h; rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hres; simpa [GArgVal2.Holds, RLin.const, RLin.eval, C] using hres; cases Option.some.inj h; exact hres
            | symLe m cap =>
              simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond; rw [hr'] at mf
              simp only [GArgVal2.Holds, Nat.add_zero, RLin.eval_add, hr', beq_false_of_ne (by omega : m.eval ρ + (r' + 1) ≠ 0), Bool.false_eq_true, ↓reduceIte] at ma ⊢
              rcases hcond with ⟨hpol, hcap⟩ | ⟨⟨hss, hmrR⟩, hcap⟩
              · subst hpol; have hcap' := leRate_sound hcap ρ hlb; rw [RLin.eval_addConst, hr'] at hcap'; simp only [gDrop2]
                by_cases hmk : m.eval ρ ≤ k
                · simp only [hmk, ↓reduceIte] at ma; have hc := gCall2 mf ma rfl; unfold gDrop2 at hc; by_cases hmr : m.eval ρ + (r' + 1) ≤ k; simp only [hmr, ↓reduceIte]; simp only [show r' + 1 ≤ k - m.eval ρ by omega, ↓reduceIte] at hc; simpa [show k - m.eval ρ - (r' + 1) = k - (m.eval ρ + (r' + 1)) by omega] using hc; simp only [hmr, ↓reduceIte]; simpa [show ¬ (r' + 1 ≤ k - m.eval ρ) by omega] using hc
                · simp only [hmk, ↓reduceIte] at ma; simp only [show ¬ (m.eval ρ + (r' + 1) ≤ k) by omega, ↓reduceIte]; rcases ma with ma1 | ⟨hs1, k', hk', mak⟩; have ma0 : GM2 .plainSub Γ a (C 0 0) := (by simpa [C] using ma1); simpa [gDrop2] using gCall2 mf ma0 rfl; have hc := gCall2 mf mak rfl; unfold gDrop2 at hc; simpa [show ¬ (r' + 1 ≤ k') by omega] using hc
              · cases pol with
                | plainSub | sum1_2 | midClamp | midClamp2 | parityClamp => cases hss
                | sumShift δ =>
                  have hmr' := leRate_sound hmrR ρ hlb; rw [RLin.eval_add, hr'] at hmr'
                  have hcap' := leRate_sound hcap ρ hlb; have hsc : (RLin.scale2 r).eval ρ = 2 * (r' + 1) := by cases r with | mk c vs => simp [RLin.scale2, RLin.eval, List.map_append, List.sum_append] at hr' ⊢; omega
                  rw [hsc] at hcap'; simp only [gDrop2]; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
                  by_cases hmk : m.eval ρ ≤ k
                  · simp only [hmk, ↓reduceIte] at ma
                    have hgr : gGuard2 (.sumShift δ) (r' + 1) s (k - m.eval ρ) = true := by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; rcases hg with h0 | hR; exact Or.inl h0; exact Or.inr (by omega)
                    have hc := gCall2 mf ma hgr; unfold gDrop2 at hc; by_cases hmr : m.eval ρ + (r' + 1) ≤ k; simp only [hmr, ↓reduceIte]; simp only [show r' + 1 ≤ k - m.eval ρ by omega, ↓reduceIte] at hc; simpa [show k - m.eval ρ - (r' + 1) = k - (m.eval ρ + (r' + 1)) by omega] using hc; simp only [hmr, ↓reduceIte]; simpa [show ¬ (r' + 1 ≤ k - m.eval ρ) by omega] using hc
                  · simp only [hmk, ↓reduceIte] at ma; simp only [show ¬ (m.eval ρ + (r' + 1) ≤ k) by omega, ↓reduceIte]
                    rcases ma with ma1 | ⟨hs1, k', hk', mak⟩
                    · have ma0 : GM2 (.sumShift δ) Γ a (C 0 0) := (by simpa [C] using ma1); simpa [gDrop2] using gCall2 mf ma0 (by simp [gGuard2])
                    · have hsR : R.eval ρ + δ ≤ s + k := hg.resolve_left (by omega)
                      have hgr : gGuard2 (.sumShift δ) (r' + 1) s k' = true := by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact Or.inr (by omega)
                      have hc := gCall2 mf mak hgr; unfold gDrop2 at hc; simpa [show ¬ (r' + 1 ≤ k') by omega] using hc
            | sym p m =>
              rw [hr'] at mf; simp only [ha] at h; split at h
              · rename_i hm0; have hm := (beq_iff_eq ..).mp hm0; subst hm; simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma; split at h
                · rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hok⟩ := hcond
                  have hgr : gGuard2 pol (r' + 1) s k = true := by
                    rcases hok with rfl | hle; rfl; have := leRate_sound hle ρ hlb
                    cases pol with
                    | plainSub => rfl
                    | sumShift δ => simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; exact Or.inr (by omega)
                    | sum1_2 => simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; right; split at hR <;> split <;> simp_all <;> omega
                    | midClamp | parityClamp => simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with ((h1 | h2) | h3) | h4; exact Or.inl (Or.inl (Or.inl h1)); exact Or.inl (Or.inl (Or.inr h2)); exact Or.inl (Or.inr (by omega)); exact Or.inr h4
                    | midClamp2 => simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hg ⊢; rcases hg with (h0 | hle') | h3; exact Or.inl (Or.inl h0); exact Or.inl (Or.inr (by omega)); exact Or.inr h3
                  simp only [GArgVal2.Holds, Nat.add_zero, hr']; exact gCall2 mf ma hgr
                · (split at h <;> try (cases h; done)); rename_i _ hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond; obtain ⟨⟨hp1, hrc⟩, hok⟩ := hcond
                  have hprEq : (subConst r p).eval ρ = (r' + 1) - p := by cases r with | mk c vs => simp [subConst, RLin.eval] at hr' hrc ⊢; omega
                  have hgr : gGuard2 pol (r' + 1) s (k + p) = true := by
                    rcases hok with rfl | ⟨⟨hsub, hle⟩, h12⟩; rfl; have := leRate_sound hle ρ hlb; rw [RLin.eval_addConst] at this
                    cases pol with
                    | plainSub => rfl | midClamp | midClamp2 | parityClamp => cases hsub
                    | sumShift δ => simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; exact Or.inr (by omega)
                    | sum1_2 =>
                      simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hR; exact Or.inl h0; right
                      rcases h12 with (hne | hR2) | hrp
                      · exact absurd rfl hne
                      · have := leRate_sound hR2 ρ hlb; rw [RLin.eval_const] at this; split at hR <;> split <;> simp_all <;> omega
                      · have := leRate_sound hrp ρ hlb; rw [RLin.eval_const] at this; split at hR <;> split <;> simp_all <;> omega
                  have hc := gCall2 mf ma hgr; simp only [GArgVal2.Holds, Nat.add_zero, hprEq]; have hsub : pol.isSub = true := by rcases hok with rfl | ⟨⟨hsub, _⟩, _⟩; rfl; exact hsub
                  have hple : p ≤ r' + 1 := by cases r with | mk c vs => simp only [RLin.eval] at hr'; dsimp only at hrc; omega
                  cases pol with
                  | midClamp | midClamp2 | parityClamp => cases hsub
                  | plainSub | sumShift _ | sum1_2 =>
                    unfold gDrop2 at hc ⊢; by_cases hr0 : r' + 1 - p = 0
                    · simp only [hr0, BEq.refl, ↓reduceIte]; simp only [show r' + 1 ≤ k + p by omega, ↓reduceIte, show k + p - (r' + 1) = k by omega] at hc; exact hc
                    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]; by_cases hle : r' + 1 - p ≤ k; simp only [hle, ↓reduceIte]; simp only [show r' + 1 ≤ k + p by omega, ↓reduceIte, show k + p - (r' + 1) = k - (r' + 1 - p) by omega] at hc; exact hc; simp only [hle, ↓reduceIte]; simpa [show ¬ (r' + 1 ≤ k + p) by omega] using hc
              · (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hok⟩ := hcond
                have hsub : pol.isSub = true := by rcases hok with rfl | ⟨hsub, _⟩; rfl; exact hsub
                have hle : pol = .plainSub ∨ m.eval ρ + (r' + 1) ≤ R.eval ρ := by rcases hok with rfl | ⟨_, hle⟩; exact Or.inl rfl; exact Or.inr (by have := leRate_sound hle ρ hlb; rw [RLin.eval_add, hr'] at this; exact this)
                simp only [GArgVal2.Holds, Nat.add_zero, RLin.eval_add, hr']; exact gDrop2_chain hsub hg hle mf (by simpa [GArgVal2.Holds] using ma)
      | sym p m => cases p with
        | succ _ => simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hm0; cases Option.some.inj h; have hm := (beq_iff_eq ..).mp hm0; subst hm; simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at mf ⊢; exact gPeel2 mf
        | zero =>
          simp only [hf] at h; split at h
          · rename_i hm0; have hm := (beq_iff_eq ..).mp hm0; subst hm; (split at h <;> try (cases h; done)); cases Option.some.inj h; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte, gDrop2, show 1 ≤ k' + 1 by omega, Nat.add_sub_cancel] at mf ⊢; exact gPeel2 mf
          · split at h
            · rename_i _ hm2; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hm2; obtain ⟨⟨rfl, rfl⟩, hR2⟩ := hm2
              have hRge2 : 2 ≤ R.eval ρ := by have := leRate_sound hR2 ρ hlb; simpa [RLin.const, RLin.eval] using this
              simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, gDrop2] at mf ⊢
              by_cases hk2 : 2 ≤ k
              · simp only [show 1 ≤ k by omega, hk2, ↓reduceIte] at mf ⊢; rw [show k - 1 = (k - 2) + 1 by omega] at mf; exact gPeel2 mf
              · have hk1 : k = 1 := by omega
                subst hk1; simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hg
                have hs0 : s = 0 := by rcases hg with (h0 | hle) | ⟨⟨hne, _⟩, _⟩; exact h0; omega; exact absurd rfl hne
                subst hs0; simp only [show 1 ≤ 1 by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte, Nat.sub_self, Nat.lt_irrefl, decide_false, Bool.and_false] at mf ⊢; exact gIgnore2 (by simpa [C] using mf)
            · split at h
              · rename_i _ _ hmc; have hpol : pol = .midClamp ∨ pol = .midClamp2 := by simpa [Bool.or_eq_true, beq_iff_eq] using hmc
                cases ha : evalGArg2 pol lbs ev R d env a with | none => simp [ha] at h | some av => cases av with | quiet | fixed _ _ | symLe _ _ => simp [ha] at h | sym pa ma => cases pa with | zero => simp [ha] at h | succ pa' => cases pa' with | succ _ => simp [ha] at h | zero =>
                  simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨⟨rfl, hm1⟩, hleR⟩ := hcond; have ma := ir ha Γ hd he
                  have hmpos : 1 ≤ m.eval ρ := by have := leRate_sound hm1 ρ hlb; simpa [RLin.const, RLin.eval] using this
                  have hmleR : m.eval ρ + 1 ≤ R.eval ρ := by have := leRate_sound hleR ρ hlb; rwa [RLin.eval_addConst] at this
                  simp only [GArgVal2.Holds, beq_false_of_ne (by omega : m.eval ρ ≠ 0), Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at mf; simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma; simp only [GArgVal2.Holds, Nat.add_zero, RLin.eval_addConst]; exact gDrop2_midStep hpol hk hmpos hmleR hg mf ma
              · split at h
                · rename_i _ _ _ hpc; have hpol := (beq_iff_eq ..).mp hpc; subst hpol
                  cases ha : evalGArg2 .parityClamp lbs ev R d env a with | none => simp [ha] at h | some av => cases av with | quiet | fixed _ _ | symLe _ _ => simp [ha] at h | sym pa ma => cases pa with | zero => simp [ha] at h | succ pa' => cases pa' with | zero => simp [ha] at h | succ pa'' => cases pa'' with | succ _ => simp [ha] at h | zero =>
                    simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨⟨rfl, hm1⟩, hleR⟩ := hcond; have ma := ir ha Γ hd he
                    have hmpos : 1 ≤ m.eval ρ := by have := leRate_sound hm1 ρ hlb; simpa [RLin.const, RLin.eval] using this
                    have hmleR : m.eval ρ + 1 ≤ R.eval ρ := by have := leRate_sound hleR ρ hlb; rwa [RLin.eval_addConst] at this
                    simp only [GArgVal2.Holds, beq_false_of_ne (by omega : m.eval ρ ≠ 0), Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at mf; simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma; simp only [GArgVal2.Holds, Nat.add_zero, RLin.eval_addConst]; exact gDrop2_parityStep hk hmpos hmleR hg mf ma
                · (split at h <;> try (cases h; done)); rename_i _ _ _ _ hps
                  have hpol : (pol = .plainSub ∨ pol = .sumShift 0) ∨ pol = .sumShift 1 := by simpa [Bool.or_eq_true, beq_iff_eq] using hps
                  cases ha : evalGArg2 pol lbs ev R d env a with | none => simp [ha] at h | some av => cases av with | quiet | fixed _ _ | symLe _ _ => simp [ha] at h | sym pa ma => cases pa with | succ _ => simp [ha] at h | zero =>
                    simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hma; cases Option.some.inj h; have hma' := (beq_iff_eq ..).mp hma; subst hma'; have ma := ir ha Γ hd he
                    simp only [GArgVal2.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma; simp only [GArgVal2.Holds, Nat.add_zero, RLin.eval_addConst] at mf ⊢
                    by_cases hm0 : m.eval ρ = 0
                    · simp only [hm0, BEq.refl, ↓reduceIte] at mf; simp only [hm0, Nat.zero_add, hk, ↓reduceIte]; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact gPeel2 mf
                    · rcases hpol with (rfl | rfl) | rfl <;> (
                        simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, gDrop2] at mf; by_cases hgt : m.eval ρ + 1 ≤ k; simp only [hgt, ↓reduceIte]; simp only [show m.eval ρ ≤ k by omega, ↓reduceIte] at mf; rw [show k - m.eval ρ = (k - (m.eval ρ + 1)) + 1 by omega] at mf; exact gPeel2 mf
                        simp only [hgt, ↓reduceIte]; by_cases hmk : m.eval ρ ≤ k; (simp only [hmk, ↓reduceIte] at mf; rw [show k - m.eval ρ = 0 by omega] at mf; cases s with | zero => exact Or.inl (gIgnore2 mf) | succ s' => have hc := gCall2 mf ma (by simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; try (first | rfl | exact Or.inr (by omega))); unfold gDrop2 at hc; by_cases hsle : s' + 1 ≤ k; simp only [hsle, ↓reduceIte] at hc; exact Or.inr ⟨by omega, k - (s' + 1), by omega, hc⟩; simp only [hsle, ↓reduceIte] at hc; exact Or.inl hc); simp only [hmk, ↓reduceIte] at mf; exact Or.inl (gIgnore2 mf))
def rateShift2 (pol : Policy2) (R : RLin) : Nat := match pol with
  | .sumShift δ => R.c + δ | .sum1_2 => if 2 ≤ R.c then R.c + 2 else R.c + 1 | .midClamp2 => 2 | _ => if 1 ≤ R.c then 1 else 0
def rateXExpr2 (pol : Policy2) (n : Nat) (R : RLin) : RLin := ⟨rateShift2 pol R, [n]⟩
def rateLbNew2 (pol : Policy2) (R : RLin) : RLin := match pol with
  | .sumShift _ | .sum1_2 => ⟨0, R.vs⟩ | .midClamp2 => RLin.const 0 | _ => if 1 ≤ R.c then RLin.const 0 else RLin.const 1
def isSymEq2 (R : RLin) : Option GArgVal2 → Bool | some (.sym 0 m) => m == R | _ => false
def evalG2 (pol : Policy2) : Nat → List RLin → List (Option (RLin × Nat)) → Term → Option (RLin × Nat)
  | 0, _, _, _ => none
  | fuel + 1, lbs, env, t => match t with
    | var i => match env[i]? with | some (some p) => some p | _ => none
    | lam body => match evalG2 pol fuel lbs (none :: env) body with
      | some (r, k) => if r == RLin.const 0 && k == 0 then some (RLin.const 0, 0) else some (r, k + 1)
      | none =>
        if evalG2 pol fuel lbs (some (RLin.const 0, 0) :: env) body != some (RLin.const 0, 0) then none else
        let auto := if pol == .plainSub then match evalGArg2 .plainSub lbs (evalG2 pol fuel lbs) (RLin.const 0) 0 env body with | some (.sym 0 m) => [m] | _ => [] else []
        let rs := env.filterMap (Option.map Prod.fst)
        let unary := rs.flatMap fun r => [r, r.addConst 1, r.scale2, RLin.add r.scale2 r, r.pred, subConst r 2, subConst r 3]
        let pairs := rs.flatMap fun r1 => rs.flatMap fun r2 => let s := RLin.add r1 r2; [s, subConst s 1, subConst s 2, subConst s 3]
        let cands : List RLin := (auto ++ [RLin.const 1, RLin.const 2, RLin.const 3] ++ unary ++ pairs).eraseDups
        let rec tryRates : List RLin → Option (RLin × Nat)
          | [] => none
          | R :: rs =>
            let ok := R.vs.all (· < lbs.length) && leRate lbs (RLin.const 1) R &&
              isSymEq2 R (evalGArg2 pol lbs (evalG2 pol fuel lbs) R 0 env body) &&
              (evalG2 pol fuel (lbs ++ [rateLbNew2 pol R]) (some (rateXExpr2 pol lbs.length R, 0) :: env) body == some (RLin.const 0, 0))
            if ok then some (R, 0) else tryRates rs
        tryRates cands
    | app f a => match evalG2 pol fuel lbs env f with
      | none => none
      | some (rf, kf) =>
        if rf == RLin.const 0 && kf == 0 then some (RLin.const 0, 0) else match kf with
        | k' + 1 => some (rf, k')
        | 0 => if !leRate lbs (RLin.const 1) rf then none else match evalG2 pol fuel lbs env a with | none => none | some (ra, ka) => applyFixed2 pol lbs rf ra ka
theorem evalG2_sound {pol} : ∀ fuel lbs env t res, evalG2 pol fuel lbs env t = some res →
    (∀ (i : Nat) (lb : RLin), lbs[i]? = some lb → ∀ x ∈ lb.vs, x < lbs.length) → (∀ (i : Nat) (r : RLin) k, env[i]? = some (some (r, k)) → ∀ x ∈ r.vs, x < lbs.length) →
    ∀ ρ Γ, LbsOk lbs ρ → (∀ (i : Nat) (r : RLin) k, env[i]? = some (some (r, k)) → Γ i (C (r.eval ρ) k)) → GM2 pol Γ t (C (res.1.eval ρ) res.2) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; simp [evalG2] at h | succ fuel ih =>
  intro lbs env t res h hlbV henvV ρ Γ hlb henv; cases t with
  | var i => simp only [evalG2] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some p => simp [hi] at h; subst h; exact .ref (henv i p.1 p.2 hi)
  | lam body =>
    simp only [evalG2] at h; cases hb : evalG2 pol fuel lbs (none :: env) body with
    | some p =>
      simp only [hb] at h; have hsub := ih lbs (none :: env) body p hb hlbV (fun i r k hi => by cases i with | zero => cases hi | succ i => exact henvV i r k hi) ρ (push Γ none) hlb (fun i r k hi => by cases i with | zero => cases hi | succ i => exact henv i r k hi)
      split at h; rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hsub; simpa [RLin.const, RLin.eval, C] using gQuiet2 (by simpa [RLin.const, RLin.eval, C] using hsub); cases Option.some.inj h; exact gWrap2 hsub
    | none =>
      simp only [hb] at h; (split at h <;> try (cases h; done)); rename_i hok0B
      have hok0 : evalG2 pol fuel lbs (some (RLin.const 0, 0) :: env) body = some (RLin.const 0, 0) := by simpa using hok0B
      suffices ∀ rs, evalG2.tryRates pol fuel lbs env body rs = some res → GM2 pol Γ (lam body) (C (res.1.eval ρ) res.2) from this _ h
      intro rs; induction rs with | nil => intro ht; simp [evalG2.tryRates] at ht | cons R rs' ihr =>
      intro ht; simp only [evalG2.tryRates] at ht; split at ht
      · rename_i hok; cases Option.some.inj ht; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨hokV, hokPos⟩, hokK⟩, hokS⟩ := hok; have hRpos : 1 ≤ R.eval ρ := by have := leRate_sound hokPos ρ hlb; simpa [RLin.const, RLin.eval] using this
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.eval ρ ≠ 0); rw [Nat.succ_eq_add_one] at hr'; rw [hr']; apply gFunc2; intro s k hgd
        cases k with
        | zero => cases s with
          | zero => rw [show gDrop2 pol (r' + 1) 0 0 = 1 by cases pol <;> simp [gDrop2]]; simpa [RLin.const, RLin.eval, C] using ih lbs (some (RLin.const 0, 0) :: env) body (RLin.const 0, 0) hok0 hlbV (fun i r j hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvV i r j hi) ρ (push Γ (some (C 0 0))) hlb (fun i r j hi => by cases i with | zero => cases hi; simp [push, RLin.const, RLin.eval] | succ i => exact henv i r j hi)
          | succ s' =>
            rw [show gDrop2 pol (r' + 1) (s' + 1) 0 = 1 by cases pol <;> simp [gDrop2]]
            let vNew := lbs.length; let sh := rateShift2 pol R; let xExpr := rateXExpr2 pol vNew R; let lbNew := rateLbNew2 pol R
            let ρ' : Nat → Nat := fun i => if i = vNew then (s' + 1) - sh else ρ i
            have hagree : ∀ e : RLin, (∀ x ∈ e.vs, x < vNew) → e.eval ρ' = e.eval ρ := fun e he => RLin.eval_agree ρ' ρ e fun x hx => by have := he x hx; simp [ρ', show x ≠ vNew by omega]
            have hshLe : sh ≤ s' + 1 := by
              unfold sh rateShift2; cases pol with
              | sumShift δ => dsimp only; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd; have : R.c ≤ R.eval ρ := Nat.le_add_right _ _; rcases hgd with h0 | hle <;> omega
              | sum1_2 => dsimp only; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd; have : R.c ≤ R.eval ρ := Nat.le_add_right _ _; rcases hgd with h0 | hle; omega; split at hle <;> split <;> simp_all <;> omega
              | midClamp2 => dsimp only; simp only [gGuard2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hgd; rcases hgd with (h0 | hle) | ⟨⟨_, _⟩, h2⟩ <;> omega
              | plainSub | midClamp | parityClamp => dsimp only; split <;> omega
            have hlbNewV : ∀ x ∈ lbNew.vs, x < vNew := by cases pol with | sumShift _ | sum1_2 => exact hokV | midClamp2 => intro _ hx; cases hx | plainSub | midClamp | parityClamp => simp only [lbNew, rateLbNew2]; split <;> (intro _ hx; cases hx)
            have hlbV' : ∀ (i : Nat) (lb : RLin), (lbs ++ [lbNew])[i]? = some lb → ∀ x ∈ lb.vs, x < (lbs ++ [lbNew]).length := fun i lb hi x hx => by
              rw [List.length_append, List.length_singleton]; by_cases hlt : i < lbs.length; rw [List.getElem?_append_left hlt] at hi; exact Nat.lt_succ_of_lt (hlbV i lb hi x hx)
              rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; cases hidx : i - lbs.length with | zero => rw [hidx] at hi; simp at hi; subst hi; exact Nat.lt_succ_of_lt (hlbNewV x hx) | succ _ => rw [hidx] at hi; simp at hi
            have henvV' : ∀ (i : Nat) (r : RLin) j, (some (xExpr, 0) :: env)[i]? = some (some (r, j)) → ∀ x ∈ r.vs, x < (lbs ++ [lbNew]).length := fun i r j hi x hx => by
              rw [List.length_append, List.length_singleton]; cases i with | zero => cases hi; simp [xExpr, rateXExpr2] at hx; omega | succ i => exact Nat.lt_succ_of_lt (henvV i r j hi x hx)
            have hlb' : LbsOk (lbs ++ [lbNew]) ρ' := fun i lb hi => by
              by_cases hlt : i < lbs.length; rw [List.getElem?_append_left hlt] at hi; rw [hagree lb (hlbV i lb hi)]; simp only [ρ', show i ≠ vNew by omega, ↓reduceIte]; exact hlb i lb hi
              rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; cases hidx : i - lbs.length with | succ _ => rw [hidx] at hi; simp at hi | zero =>
                rw [hidx] at hi; simp at hi; subst hi; rw [show i = vNew by omega]; simp only [ρ', ↓reduceIte]; unfold lbNew rateLbNew2; cases pol with
                | sumShift δ =>
                  have hag : RLin.eval ρ' ⟨0, R.vs⟩ = (R.vs.map ρ).sum := by rw [hagree ⟨0, R.vs⟩ hokV]; simp [RLin.eval]
                  dsimp only; rw [hag]; unfold sh rateShift2; dsimp only; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd; have hev : R.eval ρ = R.c + (R.vs.map ρ).sum := rfl; rcases hgd with h0 | hle <;> omega
                | sum1_2 =>
                  have hag : RLin.eval ρ' ⟨0, R.vs⟩ = (R.vs.map ρ).sum := by rw [hagree ⟨0, R.vs⟩ hokV]; simp [RLin.eval]
                  dsimp only; rw [hag]; unfold sh rateShift2; dsimp only; simp only [gGuard2, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd; have hev : R.eval ρ = R.c + (R.vs.map ρ).sum := rfl; rcases hgd with h0 | hle; omega; by_cases hrc2 : 2 ≤ R.c <;> by_cases hr1 : r' + 1 = 1 <;> simp only [hrc2, hr1, ↓reduceIte] at hle ⊢ <;> omega
                | midClamp2 => simp [RLin.const, RLin.eval]
                | plainSub | midClamp | parityClamp => unfold sh rateShift2; by_cases hrc : 1 ≤ R.c <;> simp [hrc, RLin.const, RLin.eval]
            have henv' : ∀ (i : Nat) (r : RLin) j, (some (xExpr, 0) :: env)[i]? = some (some (r, j)) → push Γ (some (C (s' + 1) 0)) i (C (r.eval ρ') j) := fun i r j hi => by
              cases i with | zero => cases hi; simp only [push, xExpr, rateXExpr2, RLin.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ρ', ↓reduceIte]; rw [show sh + (s' + 1 - sh) = s' + 1 by omega] | succ i => rw [push, hagree r (henvV i r j hi)]; exact henv i r j hi
            simpa [RLin.const, RLin.eval, C] using ih (lbs ++ [lbNew]) (some (xExpr, 0) :: env) body (RLin.const 0, 0) hokS hlbV' henvV' ρ' _ hlb' henv'
        | succ k' =>
          cases hka : evalGArg2 pol lbs (evalG2 pol fuel lbs) R 0 env body with | none => simp [hka, isSymEq2] at hokK | some av => cases av with | quiet | fixed _ _ | symLe _ _ => simp [hka, isSymEq2] at hokK | sym p m => cases p with | succ _ => simp [hka, isSymEq2] at hokK | zero =>
            simp only [hka, isSymEq2, beq_iff_eq] at hokK; subst m
            have harg := evalGArg2_sound hka ρ hlb (fun env' u p hp henv' Γ' hΓ' => ih lbs env' u p hp hlbV henv' ρ Γ' hlb hΓ') henvV s (k' + 1) (by omega) hRpos (hr' ▸ hgd) (push Γ (some (C s (k' + 1)))) rfl (fun i r j hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i r j hi)
            simpa [GArgVal2.Holds, beq_false_of_ne (by omega : R.eval ρ ≠ 0), hr'] using harg
      · exact ihr ht
  | app f a =>
    simp only [evalG2] at h; cases hf : evalG2 pol fuel lbs env f with | none => simp [hf] at h | some pf =>
      have mf := ih lbs env f pf hf hlbV henvV ρ Γ hlb henv; simp only [hf] at h; split at h
      · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at mf; simpa [RLin.const, RLin.eval, C] using gIgnore2 (by simpa [RLin.const, RLin.eval, C] using mf)
      · cases hkf : pf.2 with | succ _ => simp [hkf] at h; subst h; rw [hkf] at mf; exact gPeel2 mf | zero =>
        simp only [hkf] at h; rw [hkf] at mf; (split at h <;> try (cases h; done)); rename_i hrf1
        have hrfpos : 1 ≤ pf.1.eval ρ := by have := leRate_sound (by simpa using hrf1) ρ hlb; simpa [RLin.const, RLin.eval] using this
        cases ha : evalG2 pol fuel lbs env a with | none => simp [ha] at h | some pa => simp only [ha] at h; exact applyFixed2_sound h hlb hrfpos mf (ih lbs env a pa ha hlbV henvV ρ Γ hlb henv)
theorem gStripExtra2 {pol Γ t u n} (h : stripExtra n t = some u) (hu : GM2 pol Γ u 1) : GM2 pol Γ t 1 := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact gIgnore2 (ih h) | _ => cases h
def verifyR (t : Term) (pre : List Path) (lams extra : Nat) (pol : Policy2) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hg : evalG2 pol 32 [] [] w = some (RLin.const 0, 0) then
        have hw1 : GM2 pol initial w 1 := by simpa [RLin.const, RLin.eval, C] using evalG2_sound 32 [] [] w (RLin.const 0, 0) hg (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
        return ⟨backwards hw (stripLams_bad hl (noNormalFormB (gSafeB2 pol) (gPreSafeB2 pol) rfl (gStripExtra2 he hw1)))⟩
      else none
-- ============================================================================
-- Parsers, `verifyIndexedTerm`, `checkLine`, `verifyBlcIndexedLine`, `audit`
-- ============================================================================
def parseIExpr (s : String) : Option IExpr := match s.toList with | 'c' :: cs => (String.ofList cs).toNat?.map .c | 'x' :: cs => (String.ofList cs).toNat?.map .v0 | 'y' :: cs => (String.ofList cs).toNat?.map .v1 | _ => none
def parseIArg (s : String) : Option (Option (Nat × IExpr)) := if s == "-" then some none else match s.splitOn ":" with | [qs, ks] => do return some (← qs.toNat?, ← parseIExpr ks) | _ => none
def parseIRule (s : String) : Option IRule := match s.splitOn "," with | [qfs, kfs, as, qbs, kbs] => do return ⟨← qfs.toNat?, ← parseIExpr kfs, ← parseIArg as, ← qbs.toNat?, ← parseIExpr kbs⟩ | _ => none
def parseIRules (s : String) : Option (List IRule) := if s == "-" then some [] else (s.splitOn ";").mapM parseIRule
def parseNatList (s : String) : Option (List Nat) := if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?
def parseOptNat (s : String) : Option (Option Nat) := if s == "-" then some none else s.toNat?.map some
def parsePolicy2 : String → Option Policy2 | "plain" => some .plainSub | "mid" => some .midClamp | "mid2" => some .midClamp2 | "parity" => some .parityClamp | "sum0" => some (.sumShift 0) | "sum1" => some (.sumShift 1) | "sum2" => some (.sumShift 2) | "sum1_2" => some .sum1_2 | _ => none
/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BIx`. -/
def verifyIndexedTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | ["I", pre, ls, es, qs, bads, abss, nzs, tgts, rs] => do verifyI t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← qs.toNat?) (← parseNatList bads) (← parseOptNat abss) (← parseNatList nzs) (← tgts.toNat?) (← parseIRules rs)
  | ["R", pre, ls, es, ps] => do verifyR t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← parsePolicy2 ps) | _ => none
/-- Verify `I <lid> <pre|-> <lams> <extra> <Q> <badQs> <absQ|-> <nzQs|-> <targetQ> <rules>` or `R <lid> <pre|-> <lams> <extra> <plain|mid|parity|sum0|sum1|sum2>`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest => let n ← ns.toNat?; match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyIndexedTerm t (tag :: rest); return ⟨n, t, dec, h⟩
  | _ => none
/-- BLC line verifier for `BIx <I|R> <bits> ...` parameterized by a BLC parser (e.g. `BlcVerify.parseBlc`). -/
def verifyBlcIndexedLine (parseBlc : String → Option Term) (line : String) : Option (PLift (∃ bits t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match line.trimAscii.toString.splitOn " " with
  | "BIx" :: tag :: bits :: rest => match dec : parseBlc bits with | none => none | some t => let ⟨h⟩ ← verifyIndexedTerm t (tag :: rest); return ⟨bits, t, dec, h⟩
  | _ => none
#guard (checkLine "R 113554665 - 0 0 mid").isSome
#guard (checkLine "R 151269561 - 0 0 parity").isSome
#guard (checkLine "R 148085289 r,r 0 0 sum1").isSome
#guard (checkLine "R 278224425 - 0 0 sum0").isSome
#guard (checkLine "R 258269481 - 0 0 mid2").isSome
#guard (checkLine "R 197623593 r,r 0 0 sum1_2").isSome
#guard (checkLine "R 28228617 - 0 0 plain").isSome
#guard (checkLine "R 99145737 - 0 0 plain").isSome
#guard (checkLine "R 169372089 - 0 0 plain").isSome
#guard (checkLine "I 28228617 - 0 0 3 1 1 1,2 1 1,c0,0:c0,1,c0;1,c0,-,1,c0;2,x1,-,2,x0;2,c0,2:c0,1,c0;2,c0,1:c0,1,c0;2,c0,2:x1,2,x0").isSome
#guard (checkLine "I 99145737 - 0 0 3 1 1 1,2 1 1,c0,0:c0,1,c0;1,c0,-,1,c0;2,x1,-,2,x0;2,c0,2:c0,1,c0;2,c0,1:c0,1,c0;2,c0,2:x1,2,x0").isSome
#guard (checkLine "I 157172841 r 0 0 5 1 - - 1 1,c0,0:c0,1,c0;1,c0,-,1,c0;3,x0,-,2,x0;4,c0,3:x0,2,x0;2,y0,3:x0,2,x0;2,c0,1:c0,1,c0;2,c0,2:c0,1,c0;2,c0,2:x1,2,x0;2,x1,4:c0,2,x0;2,x1,2:x0,2,x0").isSome
#guard (checkLine "R 0 - 0 0 plain").isNone
#guard (checkLine "R 21185 - 0 0 mid").isNone
#guard (checkLine "R 21185 - 0 0 parity").isNone
#guard (checkLine "R 21185 - 0 0 sum1").isNone
#guard (checkLine "I 21185 - 0 0 3 1 1 1,2 1 1,c0,0:c0,1,c0;1,c0,-,1,c0;2,x1,-,2,x0;2,c0,2:c0,1,c0;2,c0,1:c0,1,c0;2,c0,2:x1,2,x0").isNone
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  if expected == 0 then throw (IO.userError "Indexed-mark audit requires expected > 0")
  let mut prev : Option Nat := none
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"Indexed-mark certificate rejected at line {count}")
    if let some p := prev then
      if lid == p then throw (IO.userError s!"Duplicate indexed-mark LID {lid} at line {count}")
      if lid < p then throw (IO.userError s!"Unsorted indexed-mark LID {lid} after {p} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"Indexed-mark count exceeded {expected} at line {count}")
    prev := some lid
  unless count == expected do throw (IO.userError s!"Expected {expected} indexed-mark certs, read {count}")
  IO.println s!"Verified {count} indexed-mark divergences"
end Limb.Theory.IndexedMarks
