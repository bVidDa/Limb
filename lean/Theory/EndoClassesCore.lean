import Verify
import Theory.SimpleTypes
import Theory.DecoratedChurch

/-!
Core pure-beta (zero eta) semantic hierarchy & value-table theory for `EndoClasses` v3.
Proves variable-substitution beta isomorphism, capture-extraction (`Early` policy) lemmas,
Sink-Collapse (`sink_collapse`), higher-order arrows (`ClsArr A B`: `E`, `S^(m)`, `F`, `E2`),
unrestricted `ClsTop`, intersection `ClsInter`, iterate widening (`cls_P_widen`), and
DAG value-table semantics (`ValSpec`, `sem`).
Zero Mathlib, zero `sorry`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.EndoClasses
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Church Limb.Theory.SimpleTypes Limb.Theory.DecoratedChurch

-- ============================================================================
-- 1. Variable-Substitution Beta Isomorphism, Lifting, and Early-Capture Lemmas
-- ============================================================================

theorem beta_subst_var {d k : Nat} {t u : Term} (h : Beta t u) :
    Beta (subst d (var k) t) (subst d (var k) u) := beta_subst_left h

theorem steps_subst_var {d k : Nat} {t u : Term} (h : Steps t u) :
    Steps (subst d (var k) t) (subst d (var k) u) := by
  induction h with
  | refl => exact .refl
  | next s _ ih => exact .next (beta_subst_var s) ih

theorem beta_of_subst_var {d k : Nat} {t w : Term} (h : Beta (subst d (var k) t) w) :
    ∃ t', Beta t t' ∧ w = subst d (var k) t' := by
  generalize heq : subst d (var k) t = s at h
  induction h generalizing d k t with
  | @root b' a' =>
    cases t with
    | var _ => simp only [subst] at heq; split at heq; cases heq; split at heq <;> cases heq
    | lam _ => cases heq
    | app f a =>
      simp only [subst] at heq; injection heq with hf ha
      cases f with
      | var _ => simp only [subst] at hf; split at hf; cases hf; split at hf <;> cases hf
      | app _ _ => cases hf
      | lam b =>
        simp only [subst, lift] at hf; injection hf with hb; subst hb ha
        refine ⟨subst 0 a b, .root, ?_⟩
        simpa only [lift] using (sub_sub b (var k) a (Nat.zero_le d)).symm
  | @body c c' _ ih =>
    cases t with
    | var _ => simp only [subst] at heq; split at heq; cases heq; split at heq <;> cases heq
    | app _ _ => cases heq
    | lam b =>
      simp only [subst, lift] at heq; injection heq with hbc
      obtain ⟨b', hbb', hcb'⟩ := ih hbc
      exact ⟨lam b', .body hbb', by simp only [subst, lift, hcb']⟩
  | @left f' f'' a' _ ih =>
    cases t with
    | var _ => simp only [subst] at heq; split at heq; cases heq; split at heq <;> cases heq
    | lam _ => cases heq
    | app f a =>
      simp only [subst] at heq; injection heq with hff haa; subst haa
      obtain ⟨f1, hbf1, hfeq⟩ := ih hff
      exact ⟨app f1 a, .left hbf1, by simp only [subst, hfeq]⟩
  | @right f' a' a'' _ ih =>
    cases t with
    | var _ => simp only [subst] at heq; split at heq; cases heq; split at heq <;> cases heq
    | lam _ => cases heq
    | app f a =>
      simp only [subst] at heq; injection heq with hff haa; subst hff
      obtain ⟨a1, hba1, haeq⟩ := ih haa
      exact ⟨app f a1, .right hba1, by simp only [subst, haeq]⟩

theorem steps_of_subst_var {d k : Nat} {t w : Term} (h : Steps (subst d (var k) t) w) :
    ∃ t', Steps t t' ∧ w = subst d (var k) t' := by
  generalize heq : subst d (var k) t = s at h
  induction h generalizing t with
  | refl => exact ⟨t, .refl, heq.symm⟩
  | next hb _ ih =>
    subst heq; obtain ⟨t1, hbt1, hteq⟩ := beta_of_subst_var hb
    obtain ⟨t2, hst2, hweq⟩ := ih hteq.symm; exact ⟨t2, .next hbt1 hst2, hweq⟩

theorem normal_subst_var_iff (d k : Nat) (t : Term) : Normal (subst d (var k) t) ↔ Normal t :=
  ⟨fun hn ⟨u, hu⟩ => hn ⟨subst d (var k) u, beta_subst_var hu⟩,
   fun hn ⟨_, hw⟩ => let ⟨t', ht', _⟩ := beta_of_subst_var hw; hn ⟨t', ht'⟩⟩

theorem hasNF_subst_var_iff (d k : Nat) (t : Term) :
    HasNormalForm (subst d (var k) t) ↔ HasNormalForm t :=
  ⟨fun ⟨_, sw, nw⟩ => let ⟨t', st', eq⟩ := steps_of_subst_var sw
     ⟨t', st', (normal_subst_var_iff d k t').mp (eq ▸ nw)⟩,
   fun ⟨nf, st, nnf⟩ => ⟨subst d (var k) nf, steps_subst_var st, (normal_subst_var_iff d k nf).mpr nnf⟩⟩

theorem hasNF_lift_iff (d : Nat) (t : Term) : HasNormalForm (lift d t) ↔ HasNormalForm t := by
  have h := hasNF_subst_var_iff d 0 (lift d t); rw [sub_lift] at h; exact h.symm

theorem betaConv_subst_var (d k : Nat) {t u : Term} (h : BetaConv t u) :
    BetaConv (subst d (var k) t) (subst d (var k) u) := by
  obtain ⟨v, pt, pu⟩ := h; exact ⟨subst d (var k) v, steps_subst_var pt, steps_subst_var pu⟩

def hasFreeAt (target : Nat) : Term → Bool
  | var i => i == target
  | lam b => hasFreeAt (target + 1) b
  | app f a => hasFreeAt target f || hasFreeAt target a

def dropVar (k : Nat) : Term → Term
  | var i => var (if i < k then i else i - 1)
  | lam b => lam (dropVar (k + 1) b)
  | app f a => app (dropVar k f) (dropVar k a)

theorem lift_dropVar (k : Nat) (t : Term) (h : hasFreeAt k t = false) :
    lift k (dropVar k t) = t := by
  induction t generalizing k with
  | var i =>
    simp only [hasFreeAt, beq_eq_false_iff_ne] at h; simp only [dropVar, lift]
    by_cases hlt : i < k
    · simp [hlt]
    · have hgt : ¬(i - 1 < k) := by omega
      simp [hlt, hgt]; omega
  | lam b ih => simp only [hasFreeAt] at h; simp only [dropVar, lift, ih (k + 1) h]
  | app f a ihf iha =>
    simp only [hasFreeAt, Bool.or_eq_false_iff] at h
    simp only [dropVar, lift, ihf k h.1, iha k h.2]

theorem psub_lift_zero (σ : Nat → Term) (u : Term) :
    psub (shiftSub σ) (lift 0 u) = lift 0 (psub σ u) := by
  suffices ∀ k (τ1 τ2 : Nat → Term),
      (∀ i, τ1 (if i < k then i else i + 1) = lift k (τ2 i)) →
      ∀ t, psub τ1 (lift k t) = lift k (psub τ2 t) from
    this 0 (shiftSub σ) σ (fun i => by simp [shiftSub]) u
  intro k τ1 τ2 hτ t
  induction t generalizing k τ1 τ2 with
  | var i => simp only [lift, psub]; exact hτ i
  | lam b ih =>
    simp only [lift, psub]; congr 1
    refine ih (k + 1) (shiftSub τ1) (shiftSub τ2) (fun i => ?_)
    cases i with
    | zero => simp [shiftSub, lift]
    | succ j =>
      by_cases hj : j < k
      · have h1 : j + 1 < k + 1 := Nat.succ_lt_succ hj
        simp only [h1, ↓reduceIte, shiftSub]
        have h2 := hτ j; simp only [hj, ↓reduceIte] at h2
        rw [h2]; exact lift_lift (τ2 j) (Nat.zero_le k)
      · have h1 : ¬(j + 1 < k + 1) := mt Nat.lt_of_succ_lt_succ hj
        simp only [h1, ↓reduceIte, shiftSub]
        have h2 := hτ j; simp only [hj, ↓reduceIte] at h2
        rw [h2]; exact lift_lift (τ2 j) (Nat.zero_le k)
  | app f a ihf iha => simp only [lift, psub, ihf k τ1 τ2 hτ, iha k τ1 τ2 hτ]

def hasFreeRange (c d : Nat) : Term → Bool
  | var i => decide (c ≤ i ∧ i < c + d)
  | lam b => hasFreeRange (c + 1) d b
  | app f a => hasFreeRange c d f || hasFreeRange c d a

def dropBelow (d c : Nat) : Term → Term
  | var i => var (if i < c then i else i - d)
  | lam b => lam (dropBelow d (c + 1) b)
  | app f a => app (dropBelow d c f) (dropBelow d c a)

def liftAt (c d : Nat) : Term → Term
  | var i => var (if i < c then i else i + d)
  | lam b => lam (liftAt (c + 1) d b)
  | app f a => app (liftAt c d f) (liftAt c d a)

def shiftSubN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | d + 1, σ => shiftSub (shiftSubN d σ)

def liftN : Nat → Term → Term
  | 0, t => t
  | d + 1, t => lift 0 (liftN d t)

theorem lift_liftAt (c d : Nat) (t : Term) : lift c (liftAt c d t) = liftAt c (d + 1) t := by
  induction t generalizing c with
  | var i =>
    simp only [liftAt, lift]
    by_cases h : i < c
    · simp [h]
    · have h2 : ¬(i + d < c) := by omega
      simp [h, h2]; omega
  | lam _ ih => simp only [liftAt, lift, ih (c + 1)]
  | app _ _ ihf iha => simp only [liftAt, lift, ihf c, iha c]

theorem liftAt_zero_eq_liftN (d : Nat) (t : Term) : liftAt 0 d t = liftN d t := by
  induction d with
  | zero =>
    suffices ∀ c u, liftAt c 0 u = u from this 0 t
    intro c u; induction u generalizing c with
    | var i => simp only [liftAt, Nat.add_zero]; split <;> rfl
    | lam _ ih => simp only [liftAt, ih (c + 1)]
    | app _ _ ihf iha => simp only [liftAt, ihf c, iha c]
  | succ d ih => rw [liftN, ← ih, lift_liftAt]

theorem liftAt_dropBelow (d c : Nat) (t : Term) (h : hasFreeRange c d t = false) :
    liftAt c d (dropBelow d c t) = t := by
  induction t generalizing c with
  | var i =>
    simp only [hasFreeRange, decide_eq_false_iff_not] at h
    simp only [dropBelow, liftAt]
    by_cases hlt : i < c
    · simp [hlt]
    · have hge : ¬(i - d < c) := by omega
      simp [hlt, hge]; omega
  | lam _ ih => simp only [hasFreeRange] at h; simp only [dropBelow, liftAt, ih (c + 1) h]
  | app _ _ ihf iha =>
    simp only [hasFreeRange, Bool.or_eq_false_iff] at h
    simp only [dropBelow, liftAt, ihf c h.1, iha c h.2]

theorem psub_shiftSubN_liftN (d : Nat) (σ : Nat → Term) (w : Term) :
    psub (shiftSubN d σ) (liftN d w) = liftN d (psub σ w) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [shiftSubN, liftN, psub_lift_zero, ih, liftN]

theorem shiftSubN_lt (d : Nat) (σ : Nat → Term) {i : Nat} (hi : i < d) :
    shiftSubN d σ i = var i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [shiftSubN, shiftSub, ih (Nat.lt_of_succ_lt_succ hi), lift]
      simp [Nat.not_lt_zero]

theorem shiftSubN_ge (d : Nat) (σ : Nat → Term) (j : Nat) :
    shiftSubN d σ (d + j) = liftN d (σ j) := by
  induction d generalizing j with
  | zero => simp [shiftSubN, liftN]
  | succ d ih => rw [Nat.succ_add, shiftSubN, shiftSub, ih j, liftN]

-- ============================================================================
-- 2. Unified Pure-Beta Semantic Hierarchy (ClsAny, ClsN, ClsS, ClsArr, ClsConst, ClsLam, ClsP)
-- ============================================================================

def ClsAny : Cls := HasNormalForm
def ClsTop : Cls := fun _ => True
def ClsInter (A B : Cls) : Cls := fun t => A t ∧ B t
def ClsUnion (A B : Cls) : Cls := fun t => A t ∨ B t
def ClsS : Cls := fun t =>
  HasNormalForm t ∧ ∀ xs : List Term, (∀ x ∈ xs, HasNormalForm x) → HasNormalForm (appList t xs)
def ClsArr (A B : Cls) : Cls := fun t => HasNormalForm t ∧ ∀ x, A x → B (app t x)
def ClsLam (body : Term) (env : List Cls) : Cls := fun t =>
  ∃ σ : Nat → Term, (∀ i (C : Cls), env[i]? = some C → C (σ i)) ∧
    BetaConv t (lam (psub (shiftSub σ) body))
def RenInv (C : Cls) : Prop :=
  (∀ d t, C t → C (lift d t)) ∧ (∀ d k t, C t → C (subst d (var k) t))
def SubstRefl (C : Cls) : Prop := ∀ d k t, C (subst d (var k) t) → C t
def SubCls (A B : Cls) : Prop := ∀ t, A t → B t

theorem closed_ClsAny : ClosedCls ClsAny := fun _ _ h ht => h.hasNormalForm_iff.mp ht
theorem closed_ClsTop : ClosedCls ClsTop := fun _ _ _ _ => trivial
theorem closed_ClsInter {A B : Cls} (hA : ClosedCls A) (hB : ClosedCls B) :
    ClosedCls (ClsInter A B) := fun t u h ⟨ha, hb⟩ => ⟨hA t u h ha, hB t u h hb⟩
theorem closed_ClsUnion {A B : Cls} (hA : ClosedCls A) (hB : ClosedCls B) :
    ClosedCls (ClsUnion A B) := fun t u h ht => ht.elim (fun ha => .inl (hA t u h ha)) (fun hb => .inr (hB t u h hb))
theorem closed_ClsS : ClosedCls ClsS := by
  intro t u h ⟨ht, hxs⟩
  refine ⟨h.hasNormalForm_iff.mp ht, fun xs hxn => ?_⟩
  obtain ⟨v, pt, pu⟩ := h
  have hc : BetaConv (appList t xs) (appList u xs) := ⟨appList v xs, steps_appList pt xs, steps_appList pu xs⟩
  exact hc.hasNormalForm_iff.mp (hxs xs hxn)
theorem closed_ClsArr {A B : Cls} (hB : ClosedCls B) : ClosedCls (ClsArr A B) :=
  fun _ _ h ⟨ht, happ⟩ => ⟨h.hasNormalForm_iff.mp ht, fun x hx => hB _ _ (h.app_congr (.refl x)) (happ x hx)⟩
theorem closed_ClsLam (body : Term) (env : List Cls) : ClosedCls (ClsLam body env) :=
  fun _ _ h ⟨σ, hσ, hc⟩ => ⟨σ, hσ, h.symm.trans hc⟩

theorem renInv_ClsAny : RenInv ClsAny :=
  ⟨fun d t h => (hasNF_lift_iff d t).mpr h, fun d k t h => (hasNF_subst_var_iff d k t).mpr h⟩
theorem renInv_ClsTop : RenInv ClsTop := ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
theorem renInv_ClsInter {A B : Cls} (hA : RenInv A) (hB : RenInv B) : RenInv (ClsInter A B) :=
  ⟨fun d t ⟨ha, hb⟩ => ⟨hA.1 d t ha, hB.1 d t hb⟩, fun d k t ⟨ha, hb⟩ => ⟨hA.2 d k t ha, hB.2 d k t hb⟩⟩
theorem renInv_ClsUnion {A B : Cls} (hA : RenInv A) (hB : RenInv B) : RenInv (ClsUnion A B) :=
  ⟨fun d t h => h.elim (fun ha => .inl (hA.1 d t ha)) (fun hb => .inr (hB.1 d t hb)),
   fun d k t h => h.elim (fun ha => .inl (hA.2 d k t ha)) (fun hb => .inr (hB.2 d k t hb))⟩
theorem renInv_ClsN : RenInv ClsN :=
  ⟨fun d _ ⟨n, hn, hc⟩ => ⟨n, hn, lift_num d n ▸ hc.lift_congr d⟩,
   fun d k _ ⟨n, hn, hc⟩ => ⟨n, hn, subst_num d n (var k) ▸ betaConv_subst_var d k hc⟩⟩
theorem renInv_ClsS : RenInv ClsS := by
  constructor
  · intro d t ⟨ht, hxs⟩
    refine ⟨(hasNF_lift_iff d t).mpr ht, fun xs hxn => ?_⟩
    have h1 := hxs (xs.map (subst d (var 0))) (fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact (hasNF_subst_var_iff d 0 x).mpr (hxn x hx))
    have heq : subst d (var 0) (appList (lift d t) xs) = appList t (xs.map (subst d (var 0))) := by
      rw [subst_appList, sub_lift]
    exact (hasNF_subst_var_iff d 0 _).mp (heq ▸ h1)
  · intro d k t ⟨ht, hxs⟩
    refine ⟨(hasNF_subst_var_iff d k t).mpr ht, fun xs hxn => ?_⟩
    have h1 := hxs (xs.map (lift d)) (fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact (hasNF_lift_iff d x).mpr (hxn x hx))
    have heq : subst d (var k) (appList t (xs.map (lift d))) = appList (subst d (var k) t) xs := by
      rw [subst_appList, List.map_map]
      have hmap : ∀ ys : List Term, List.map (subst d (var k) ∘ lift d) ys = ys := fun ys => by
        induction ys with
        | nil => rfl
        | cons x xt ih =>
          rw [List.map_cons]; change subst d (var k) (lift d x) :: _ = x :: xt; rw [sub_lift, ih]
      rw [hmap]
    exact heq ▸ (hasNF_subst_var_iff d k _).mpr h1

theorem renInv_ClsConst {C : Cls} (hC : RenInv C) : RenInv (ClsConst C) := by
  constructor
  · intro d _ ⟨b, hb, hc⟩
    refine ⟨lift d b, hC.1 d b hb, ?_⟩
    have hl : lift d (lam (lift 0 b)) = lam (lift 0 (lift d b)) := by
      simp only [lift]; rw [lift_lift b (Nat.zero_le d)]
    exact hl ▸ hc.lift_congr d
  · intro d k _ ⟨b, hb, hc⟩
    refine ⟨subst d (var k) b, hC.2 d k b hb, ?_⟩
    have hs : subst d (var k) (lam (lift 0 b)) = lam (lift 0 (subst d (var k) b)) := by
      simp only [subst]; rw [lift_sub_lo b (var k) (Nat.zero_le d)]
    exact hs ▸ betaConv_subst_var d k hc

theorem renInv_ClsP {A : Cls} (hA : RenInv A) : RenInv (ClsP A) := by
  constructor
  · intro d _ ⟨a, m, hm, ha, hc⟩
    refine ⟨lift d a, m, hm, hA.1 d a ha, ?_⟩
    have hl : lift d (lam (iter m (lift 0 a) (var 0))) = lam (iter m (lift 0 (lift d a)) (var 0)) := by
      simp only [lift, lift_iter, Nat.zero_lt_succ, ↓reduceIte]; rw [lift_lift a (Nat.zero_le d)]
    exact hl ▸ hc.lift_congr d
  · intro d k _ ⟨a, m, hm, ha, hc⟩
    refine ⟨subst d (var k) a, m, hm, hA.2 d k a ha, ?_⟩
    have hs : subst d (var k) (lam (iter m (lift 0 a) (var 0))) =
        lam (iter m (lift 0 (subst d (var k) a)) (var 0)) := by
      simp only [subst, subst_iter, Nat.zero_lt_succ, ↓reduceIte]; rw [lift_sub_lo a (var k) (Nat.zero_le d)]
    exact hs ▸ betaConv_subst_var d k hc

theorem renInv_ClsLam (body : Term) (env : List Cls) (hEnv : ∀ C ∈ env, RenInv C) :
    RenInv (ClsLam body env) := by
  constructor
  · intro d _ ⟨σ, hσ, hc⟩
    refine ⟨fun i => lift d (σ i),
      fun i C hi => (hEnv C (List.mem_of_getElem? hi)).1 d _ (hσ i C hi), ?_⟩
    have hl : lift d (lam (psub (shiftSub σ) body)) =
        lam (psub (shiftSub (fun i => lift d (σ i))) body) := by
      simp only [lift, lift_psub]; congr 1; congr 1; funext i; cases i with
      | zero => simp [shiftSub, lift]
      | succ j => simp only [shiftSub]; exact (lift_lift (σ j) (Nat.zero_le d)).symm
    exact hl ▸ hc.lift_congr d
  · intro d k _ ⟨σ, hσ, hc⟩
    refine ⟨fun i => subst d (var k) (σ i),
      fun i C hi => (hEnv C (List.mem_of_getElem? hi)).2 d k _ (hσ i C hi), ?_⟩
    have hs : subst d (var k) (lam (psub (shiftSub σ) body)) =
        lam (psub (shiftSub (fun i => subst d (var k) (σ i))) body) := by
      simp only [subst, subst_psub]; congr 1; congr 1; funext i; cases i with
      | zero => simp [shiftSub, subst]
      | succ j => simp only [shiftSub]; exact (lift_sub_lo (σ j) (var k) (Nat.zero_le d)).symm
    exact hs ▸ betaConv_subst_var d k hc

theorem substRefl_ClsAny : SubstRefl ClsAny := fun d k t h => (hasNF_subst_var_iff d k t).mp h
theorem substRefl_ClsTop : SubstRefl ClsTop := fun _ _ _ _ => trivial
theorem substRefl_ClsInter {A B : Cls} (hA : SubstRefl A) (hB : SubstRefl B) :
    SubstRefl (ClsInter A B) := fun d k t ⟨ha, hb⟩ => ⟨hA d k t ha, hB d k t hb⟩
theorem substRefl_ClsUnion {A B : Cls} (hA : SubstRefl A) (hB : SubstRefl B) :
    SubstRefl (ClsUnion A B) :=
  fun d k t h => h.elim (fun ha => .inl (hA d k t ha)) (fun hb => .inr (hB d k t hb))
theorem substRefl_ClsS : SubstRefl ClsS := by
  intro d k t ⟨ht, hxs⟩
  refine ⟨(hasNF_subst_var_iff d k t).mp ht, fun xs hxn => ?_⟩
  have h1 := hxs (xs.map (subst d (var k))) (fun y hy => by
    rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    exact (hasNF_subst_var_iff d k x).mpr (hxn x hx))
  rw [← subst_appList] at h1; exact (hasNF_subst_var_iff d k _).mp h1
theorem substRefl_ClsArr {A B : Cls} (hA : RenInv A) (hB : SubstRefl B) :
    SubstRefl (ClsArr A B) := by
  intro d k t ⟨ht, happ⟩
  refine ⟨(hasNF_subst_var_iff d k t).mp ht, fun x hx => ?_⟩
  exact hB d k (app t x) (by simpa only [subst] using happ (subst d (var k) x) (hA.2 d k x hx))
theorem renInv_ClsArr {A B : Cls} (hA : RenInv A) (hB : RenInv B) (hBr : SubstRefl B) :
    RenInv (ClsArr A B) := by
  constructor
  · intro d t ⟨ht, happ⟩
    refine ⟨(hasNF_lift_iff d t).mpr ht, fun x hx => ?_⟩
    have heq : subst d (var 0) (app (lift d t) x) = app t (subst d (var 0) x) := by
      simp only [subst, sub_lift]
    exact hBr d 0 _ (heq ▸ happ (subst d (var 0) x) (hA.2 d 0 x hx))
  · intro d k t ⟨ht, happ⟩
    refine ⟨(hasNF_subst_var_iff d k t).mpr ht, fun x hx => ?_⟩
    simpa only [subst, sub_lift] using hB.2 d k _ (happ (lift d x) (hA.1 d x hx))

-- ============================================================================
-- 3. Core Pure-Beta Soundness Theorems (Sink-Collapse, Arrow-Intro, Iterate-Widen)
-- ============================================================================

theorem var_in_ClsS (i : Nat) : ClsS (var i) := by
  refine ⟨⟨var i, .refl, normal_var i⟩, fun xs hxn => ?_⟩
  suffices ∀ h, Normal h ∧ (∀ b, h ≠ lam b) → HasNormalForm (appList h xs) from
    this (var i) ⟨normal_var i, fun _ eq => nomatch eq⟩
  induction xs with
  | nil => intro h hh; exact ⟨h, .refl, hh.1⟩
  | cons a rest ih =>
    intro h hh; obtain ⟨na, sa, hna⟩ := hxn a (List.mem_cons_self ..)
    obtain ⟨nf, snf, hnf⟩ := ih (fun x hx => hxn x (List.mem_cons_of_mem _ hx)) (app h na)
      ⟨neutral_app hh.1 hh.2 hna, fun _ eq => nomatch eq⟩
    exact ⟨nf, (steps_appList (sa.context (app h) Beta.right) rest).trans snf, hnf⟩

theorem cls_norm_Any : ClsNorm ClsAny := fun _ h => h
theorem cls_norm_S : ClsNorm ClsS := fun _ h => h.1
theorem cls_norm_Arr (A B : Cls) : ClsNorm (ClsArr A B) := fun _ h => h.1
theorem norm_inter_l {A B : Cls} (hA : ClsNorm A) : ClsNorm (ClsInter A B) := fun t h => hA t h.1
theorem sub_to_top (A : Cls) : SubCls A ClsTop := fun _ _ => trivial
theorem sub_inter_l (A B : Cls) : SubCls (ClsInter A B) A := fun _ h => h.1
theorem sub_inter_r (A B : Cls) : SubCls (ClsInter A B) B := fun _ h => h.2
theorem sub_inter_intro {C A B : Cls} (h1 : SubCls C A) (h2 : SubCls C B) :
    SubCls C (ClsInter A B) := fun t ht => ⟨h1 t ht, h2 t ht⟩
theorem norm_union {A B : Cls} (hA : ClsNorm A) (hB : ClsNorm B) : ClsNorm (ClsUnion A B) :=
  fun t h => h.elim (hA t) (hB t)
theorem sub_union_l (A B : Cls) : SubCls A (ClsUnion A B) := fun _ => Or.inl
theorem sub_union_r (A B : Cls) : SubCls B (ClsUnion A B) := fun _ => Or.inr
theorem sub_union_elim {A B C : Cls} (h1 : SubCls A C) (h2 : SubCls B C) :
    SubCls (ClsUnion A B) C := fun t h => h.elim (h1 t) (h2 t)
theorem app_union_l {A B X Y : Cls} (h1 : ClsApp A X Y) (h2 : ClsApp B X Y) :
    ClsApp (ClsUnion A B) X Y := fun f x hf hx => hf.elim (fun ha => h1 f x ha hx) (fun hb => h2 f x hb hx)
theorem app_union_r {F A B Y : Cls} (h1 : ClsApp F A Y) (h2 : ClsApp F B Y) :
    ClsApp F (ClsUnion A B) Y := fun f x hf hx => hx.elim (fun ha => h1 f x hf ha) (fun hb => h2 f x hf hb)

theorem cls_S_app {X : Cls} (hX : ClsNorm X) : ClsApp ClsS X ClsS := by
  intro f x ⟨_, hf⟩ hx; have hnx := hX x hx
  refine ⟨hf [x] (fun y hy => by simp at hy; subst hy; exact hnx), fun xs hxs => ?_⟩
  exact hf (x :: xs) (fun y hy => by rcases List.mem_cons.mp hy with rfl | hm; exact hnx; exact hxs y hm)

theorem cls_norm_lam_var0 {C Y : Cls} (hL : IsLamCls C) (hApp : ClsApp C ClsS Y) (hY : ClsNorm Y) :
    ClsNorm C := by
  intro t ht; obtain ⟨b, htb⟩ := hL t ht
  have happ := hY _ (hApp t (var 0) ht (var_in_ClsS 0))
  have hconv : BetaConv (app t (var 0)) (subst 0 (var 0) b) :=
    (htb.app_congr (.refl (var 0))).trans (.of_steps (.next .root .refl))
  obtain ⟨nf, s, hnf⟩ := (hasNF_subst_var_iff 0 0 b).mp (hconv.hasNormalForm_iff.mp happ)
  refine htb.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, ?_⟩
  rintro ⟨_, st⟩; cases st with | body st' => exact hnf ⟨_, st'⟩

theorem sink_collapse {C : Cls} (hL : IsLamCls C) (hApp : ClsApp C ClsAny ClsS) : SubCls C ClsS := by
  intro t ht
  have hnorm := cls_norm_lam_var0 hL (fun f x hf hx => hApp f x hf hx.1) cls_norm_S t ht
  refine ⟨hnorm, fun xs hxs => ?_⟩
  cases xs with
  | nil => exact hnorm
  | cons a rest =>
    exact (hApp t a ht (hxs a (List.mem_cons_self ..))).2 rest
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

theorem arr_intro {C A B : Cls} (hL : IsLamCls C) (hA0 : A (var 0))
    (hB : ClsNorm B) (hApp : ClsApp C A B) : SubCls C (ClsArr A B) := by
  intro t ht; obtain ⟨b, htb⟩ := hL t ht
  have happ := hB _ (hApp t (var 0) ht hA0)
  have hconv : BetaConv (app t (var 0)) (subst 0 (var 0) b) :=
    (htb.app_congr (.refl (var 0))).trans (.of_steps (.next .root .refl))
  obtain ⟨nf, s, hnf⟩ := (hasNF_subst_var_iff 0 0 b).mp (hconv.hasNormalForm_iff.mp happ)
  refine ⟨htb.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, ?_⟩, fun x hx => hApp t x ht hx⟩
  rintro ⟨_, st⟩; cases st with | body st' => exact hnf ⟨_, st'⟩

theorem sink_sub_arr {A : Cls} (hA : ClsNorm A) : SubCls ClsS (ClsArr A ClsS) :=
  fun t ht => ⟨ht.1, fun x hx => cls_S_app hA t x ht hx⟩
theorem arr_sub_congr {A1 A2 B1 B2 : Cls} (hA : SubCls A2 A1) (hB : SubCls B1 B2) :
    SubCls (ClsArr A1 B1) (ClsArr A2 B2) :=
  fun _ ⟨hnt, happ⟩ => ⟨hnt, fun x hx => hB _ (happ x (hA x hx))⟩
theorem cls_P_widen {A X Y Z : Cls} (hZ : ClosedCls Z)
    (h1 : ClsApp A X Y) (hSub : SubCls Y Z) (h2 : ClsApp A Z Z) : ClsApp (ClsP A) X Z :=
  cls_P_ind hZ (fun f x hf hx => hSub _ (h1 f x hf hx)) h2
theorem isLam_ClsConst (C : Cls) : IsLamCls (ClsConst C) := fun _ ⟨b, _, hc⟩ => ⟨lift 0 b, hc⟩
theorem isLam_ClsLam (body : Term) (env : List Cls) : IsLamCls (ClsLam body env) :=
  fun _ ⟨σ, _, hc⟩ => ⟨psub (shiftSub σ) body, hc⟩
theorem isLam_ClsP (A : Cls) : IsLamCls (ClsP A) :=
  fun _ ⟨a, k, _, _, hc⟩ => ⟨iter k (lift 0 a) (var 0), hc⟩

-- ============================================================================
-- 4. DAG Value-Table Specification & Semantics (`ValSpec`, `valsWf`, `sem`)
-- ============================================================================

inductive ValSpec where
  | num | sink | any | top
  | arr (dom cod : Nat)
  | inter (lhs rhs : Nat)
  | union (lhs rhs : Nat)
  | const (body : Nat)
  | lam (body : Term) (env : List Nat)
  | iter (g : Nat)
  deriving DecidableEq

def isReflSafe (vals : Array ValSpec) (id : Nat) : Bool :=
  match vals[id]? with
  | some .any | some .sink | some .top => true
  | some (.arr _ cod) => if _ : cod < id then isReflSafe vals cod else false
  | some (.inter a b) => if _ : a < id ∧ b < id then isReflSafe vals a && isReflSafe vals b else false
  | some (.union a b) => if _ : a < id ∧ b < id then isReflSafe vals a && isReflSafe vals b else false
  | _ => false
termination_by id

def ValSpec.wf (vals : Array ValSpec) (id : Nat) : ValSpec → Bool
  | .num | .sink | .any | .top => true
  | .arr d c => d < id && c < id && isReflSafe vals c
  | .inter a b => a < id && b < id
  | .union a b => a < id && b < id
  | .const b => b < id
  | .lam _ env => env.all (· < id)
  | .iter g => g < id

def valsWf (vals : Array ValSpec) : Bool :=
  (List.range vals.size).all fun i => match vals[i]? with | some v => v.wf vals i | none => false

def sem (vals : Array ValSpec) (id : Nat) : Cls :=
  match vals[id]? with
  | none => fun _ => False
  | some .num => ClsN
  | some .sink => ClsS
  | some .any => ClsAny
  | some .top => ClsTop
  | some (.arr d c) => if _ : d < id ∧ c < id then ClsArr (sem vals d) (sem vals c) else fun _ => False
  | some (.inter a b) => if _ : a < id ∧ b < id then ClsInter (sem vals a) (sem vals b) else fun _ => False
  | some (.union a b) => if _ : a < id ∧ b < id then ClsUnion (sem vals a) (sem vals b) else fun _ => False
  | some (.const b) => if _ : b < id then ClsConst (sem vals b) else fun _ => False
  | some (.lam body env) => ClsLam body (env.map fun e => if _ : e < id then sem vals e else fun _ => False)
  | some (.iter g) => if _ : g < id then ClsP (sem vals g) else fun _ => False
termination_by id

theorem lt_of_getElem?_some {α} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.size := by
  by_cases hlt : i < a.size
  · exact hlt
  · rw [Array.getElem?_eq_none (by omega)] at h; cases h

theorem sem_num (vals : Array ValSpec) {id : Nat} (h : vals[id]? = some .num) : sem vals id = ClsN := by rw [sem, h]
theorem sem_sink (vals : Array ValSpec) {id : Nat} (h : vals[id]? = some .sink) : sem vals id = ClsS := by rw [sem, h]
theorem sem_any (vals : Array ValSpec) {id : Nat} (h : vals[id]? = some .any) : sem vals id = ClsAny := by rw [sem, h]
theorem sem_top (vals : Array ValSpec) {id : Nat} (h : vals[id]? = some .top) : sem vals id = ClsTop := by rw [sem, h]
theorem sem_arr (vals : Array ValSpec) {id d c : Nat} (h : vals[id]? = some (.arr d c)) (hlt : d < id ∧ c < id) :
    sem vals id = ClsArr (sem vals d) (sem vals c) := by rw [sem, h]; exact dite_eq_left hlt
theorem sem_inter (vals : Array ValSpec) {id a b : Nat} (h : vals[id]? = some (.inter a b)) (hlt : a < id ∧ b < id) :
    sem vals id = ClsInter (sem vals a) (sem vals b) := by rw [sem, h]; exact dite_eq_left hlt
theorem sem_union (vals : Array ValSpec) {id a b : Nat} (h : vals[id]? = some (.union a b)) (hlt : a < id ∧ b < id) :
    sem vals id = ClsUnion (sem vals a) (sem vals b) := by rw [sem, h]; exact dite_eq_left hlt
theorem sem_const (vals : Array ValSpec) {id b : Nat} (h : vals[id]? = some (.const b)) (hlt : b < id) :
    sem vals id = ClsConst (sem vals b) := by rw [sem, h]; exact dite_eq_left hlt
theorem sem_iter (vals : Array ValSpec) {id g : Nat} (h : vals[id]? = some (.iter g)) (hlt : g < id) :
    sem vals id = ClsP (sem vals g) := by rw [sem, h]; exact dite_eq_left hlt

theorem wf_of_get (vals : Array ValSpec) (hwf : valsWf vals = true) {id : Nat} {v : ValSpec}
    (hg : vals[id]? = some v) : v.wf vals id = true := by
  have hlt := lt_of_getElem?_some hg
  unfold valsWf at hwf; rw [List.all_eq_true] at hwf
  have := hwf id (List.mem_range.mpr hlt); rwa [hg] at this

theorem sem_closed_renInv (vals : Array ValSpec) (hwf : valsWf vals = true) :
    ∀ id, id < vals.size →
      ClosedCls (sem vals id) ∧ RenInv (sem vals id) ∧
      (isReflSafe vals id = true → SubstRefl (sem vals id)) := by
  intro id; induction id using Nat.strongRecOn with
  | ind id ih =>
    intro hlt
    have hget : vals[id]? = some vals[id] := Array.getElem?_eq_getElem hlt
    have hw := wf_of_get vals hwf hget
    cases hv : vals[id] with
    | num =>
      rw [hv] at hget; rw [sem_num vals hget]
      exact ⟨closed_ClsN, renInv_ClsN, fun hr => by rw [isReflSafe, hget] at hr; cases hr⟩
    | sink =>
      rw [hv] at hget; rw [sem_sink vals hget]
      exact ⟨closed_ClsS, renInv_ClsS, fun _ => substRefl_ClsS⟩
    | any =>
      rw [hv] at hget; rw [sem_any vals hget]
      exact ⟨closed_ClsAny, renInv_ClsAny, fun _ => substRefl_ClsAny⟩
    | top =>
      rw [hv] at hget; rw [sem_top vals hget]
      exact ⟨closed_ClsTop, renInv_ClsTop, fun _ => substRefl_ClsTop⟩
    | arr d c =>
      rw [hv] at hw hget; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hd, hc⟩, hcr⟩ := hw
      have ihd := ih d hd (Nat.lt_trans hd hlt); have ihc := ih c hc (Nat.lt_trans hc hlt)
      have hsr := ihc.2.2 hcr; rw [sem_arr vals hget ⟨hd, hc⟩]
      exact ⟨closed_ClsArr ihc.1, renInv_ClsArr ihd.2.1 ihc.2.1 hsr, fun _ => substRefl_ClsArr ihd.2.1 hsr⟩
    | inter a b =>
      rw [hv] at hw hget; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨ha, hb⟩ := hw
      have iha := ih a ha (Nat.lt_trans ha hlt); have ihb := ih b hb (Nat.lt_trans hb hlt)
      rw [sem_inter vals hget ⟨ha, hb⟩]
      refine ⟨closed_ClsInter iha.1 ihb.1, renInv_ClsInter iha.2.1 ihb.2.1, fun hr => ?_⟩
      rw [isReflSafe, hget] at hr; simp only [ha, hb, and_self, ↓reduceDIte, Bool.and_eq_true] at hr
      exact substRefl_ClsInter (iha.2.2 hr.1) (ihb.2.2 hr.2)
    | union a b =>
      rw [hv] at hw hget; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨ha, hb⟩ := hw
      have iha := ih a ha (Nat.lt_trans ha hlt); have ihb := ih b hb (Nat.lt_trans hb hlt)
      rw [sem_union vals hget ⟨ha, hb⟩]
      refine ⟨closed_ClsUnion iha.1 ihb.1, renInv_ClsUnion iha.2.1 ihb.2.1, fun hr => ?_⟩
      rw [isReflSafe, hget] at hr; simp only [ha, hb, and_self, ↓reduceDIte, Bool.and_eq_true] at hr
      exact substRefl_ClsUnion (iha.2.2 hr.1) (ihb.2.2 hr.2)
    | const b =>
      rw [hv] at hw hget; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      have ihb := ih b hw (Nat.lt_trans hw hlt); rw [sem_const vals hget hw]
      exact ⟨closed_ClsConst _, renInv_ClsConst ihb.2.1, fun hr => by rw [isReflSafe, hget] at hr; cases hr⟩
    | lam body env =>
      rw [hv] at hw hget; simp only [ValSpec.wf, List.all_eq_true, decide_eq_true_eq] at hw
      rw [sem, hget]
      refine ⟨closed_ClsLam _ _, renInv_ClsLam body _ ?_, fun hr => by rw [isReflSafe, hget] at hr; cases hr⟩
      intro C hC; rw [List.mem_map] at hC; obtain ⟨e, he, rfl⟩ := hC
      have helt := hw e he; rw [dite_eq_left helt]; exact (ih e helt (Nat.lt_trans helt hlt)).2.1
    | iter g =>
      rw [hv] at hw hget; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      have ihg := ih g hw (Nat.lt_trans hw hlt); rw [sem_iter vals hget hw]
      exact ⟨closed_ClsP _, renInv_ClsP ihg.2.1, fun hr => by rw [isReflSafe, hget] at hr; cases hr⟩

theorem sem_lam_eq (vals : Array ValSpec) (hwf : valsWf vals = true) {id : Nat}
    {body : Term} {env : List Nat} (hget : vals[id]? = some (.lam body env)) :
    sem vals id = ClsLam body (env.map (sem vals)) := by
  have hw := wf_of_get vals hwf hget
  simp only [ValSpec.wf, List.all_eq_true, decide_eq_true_eq] at hw
  rw [sem, hget]; dsimp only; congr 1
  exact List.map_congr_left fun e he => dite_eq_left (hw e he)

def isLamSpec (vals : Array ValSpec) (id : Nat) : Bool :=
  match vals[id]? with | some (.const _) | some (.lam _ _) | some (.iter _) => true | _ => false

theorem isLam_of_spec (vals : Array ValSpec) (hwf : valsWf vals = true) {id : Nat}
    (h : isLamSpec vals id = true) : IsLamCls (sem vals id) := by
  unfold isLamSpec at h
  cases hget : vals[id]? with
  | none => simp [hget] at h
  | some v =>
    have hw := wf_of_get vals hwf hget; rw [hget] at h
    cases v with
    | const _ => simp only [ValSpec.wf, decide_eq_true_eq] at hw; rw [sem_const vals hget hw]; exact isLam_ClsConst _
    | lam _ _ => rw [sem_lam_eq vals hwf hget]; exact isLam_ClsLam _ _
    | iter _ => simp only [ValSpec.wf, decide_eq_true_eq] at hw; rw [sem_iter vals hget hw]; exact isLam_ClsP _
    | _ => simp at h

end Limb.Theory.EndoClasses
