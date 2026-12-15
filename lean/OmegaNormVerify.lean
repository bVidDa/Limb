import OmegaCore

/-!
Formal Lean 4 verification of Limb v0.8.0's `omega_norm` v3 grammar (pure β, zero η):
1. Theorem T2 (`subst_erasing_neutral`), `app_lam_erasing_neutral`, `app_lam_erasing_normal`,
   and `app_normal_erasing_neutral` (`N1+N2` `arg_ano` propagation across Passes 0.5–3).
2. Semantic `L_app` specifications (`SpecLAppANo`, `SpecLAppLNo`, `SpecLAppI`, `SpecLApp1`,
   `SpecLAppK`, `SpecLAppKI`) closed under `lift 0` (`iterLift`), pure-β `L3_xy`/`L3_yx`
   routing (including `N3b` `arg_ki`/`arg_kc` via 2-step β reductions), and `N3a` closed
   `Lam(H_na)` routing into `SpecLApp1`.
3. Theorems T3–T7 (`subst_I_preserve`, `subst_K_erasing`, `subst_KI_preserve`,
   `subst_Kcomb_preserve`, `subst_1safe_preserve`, `subst_Na_preserve`, `thrush_sound`).
4. Inductive normalizing grammar `InNorm` v3 (`InA`, `InL`, `InH`) and `norm_sound`.
-/
namespace Limb.OmegaVerify
open Limb.Trap Limb.Trap.Term

/-! ### Part 1: Theorem T2 (`subst_erasing_neutral`) -/

/-- Theorem T2: Substituting an erasing neutral lambda `lam c` (`NeutralNormal c ∧ ¬ FreeIn 0 c`)
    into any normal term preserves normalization, and preserves neutrality unless `t = var k`. -/
theorem subst_erasing_neutral {k : Nat} {c t : Term}
    (hc : NeutralNormal c) (hnc : ¬ FreeIn 0 c) :
    (NeutralNormal t → t ≠ var k → HasNeutralNF (subst k (lam c) t)) ∧
    (Normal t → HasNormalForm (subst k (lam c) t)) := by
  induction t generalizing k c with
  | var i =>
    refine ⟨fun _ hne => ?_, fun _ => ?_⟩
    · simp only [subst]
      split
      · exact ⟨var i, .refl, .var i⟩
      · split
        · rename_i eq; subst eq; exact False.elim (hne rfl)
        · exact ⟨var (i - 1), .refl, .var (i - 1)⟩
    · simp only [subst]
      split
      · exact (HasNeutralNF.hasNF ⟨var i, .refl, .var i⟩)
      · split
        · exact ⟨lam c, .refl, normal_lam hc.normal⟩
        · exact (HasNeutralNF.hasNF ⟨var (i - 1), .refl, .var (i - 1)⟩)
  | lam b ih =>
    refine ⟨fun h _ => False.elim (h.not_lam b rfl), fun h => ?_⟩
    have hb : Normal b := fun ⟨w, p⟩ => h ⟨lam w, .body p⟩
    have hc' : NeutralNormal (lift 1 c) := (lift_normal_both 1 c).1 hc
    have hnc' : ¬ FreeIn 0 (lift 1 c) := not_free_lift_hi (Nat.zero_lt_one) hnc
    obtain ⟨w, sw, nw⟩ := (ih hc' hnc').2 hb
    exact ⟨lam w, steps_lam sw, normal_lam nw⟩
  | app f a il ir =>
    have go : NeutralNormal f → Normal a → HasNeutralNF (subst k (lam c) (app f a)) := by
      intro hf ha
      by_cases hfk : f = var k
      · subst hfk
        have hsub : subst k (lam c) (app (var k) a) = app (lam c) (subst k (lam c) a) := by
          simp [subst]
        rw [hsub]
        have heq : subst 0 (subst k (lam c) a) c = subst 0 (var 0) c :=
          subst_not_free hnc _ _
        refine ⟨subst 0 (var 0) c, .next .root (heq ▸ .refl), ?_⟩
        exact (subst_neutral_normal (.var 0)).1 hc
      · exact app_neutral_normal ((il hc hnc).1 hf hfk) ((ir hc hnc).2 ha)
    refine ⟨fun h _ => ?_, fun h => ?_⟩
    · cases h with | app hf ha => exact go hf ha
    · rcases normal_cases h with nf | ⟨_, eq, _⟩
      · cases nf with | app hf ha => exact (go hf ha).hasNF
      · cases eq

theorem app_lam_erasing_neutral {b a : Term} (hb : HasNeutralNF b) (hnb : ¬ FreeIn 0 b) :
    HasNeutralNF (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  have hnb' : ¬ FreeIn 0 b' := fun p => hnb (steps_freeIn sb p)
  have heq : subst 0 a b' = subst 0 (var 0) b' := subst_not_free hnb' a (var 0)
  exact ⟨subst 0 (var 0) b', .next .root ((steps_subst_left sb a 0).trans (heq ▸ .refl)),
    (subst_neutral_normal (.var 0)).1 nb⟩

theorem app_lam_erasing_normal {b a : Term} (hb : HasNormalForm b) (hnb : ¬ FreeIn 0 b) :
    HasNormalForm (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  have hnb' : ¬ FreeIn 0 b' := fun p => hnb (steps_freeIn sb p)
  have heq : subst 0 a b' = subst 0 (var 0) b' := subst_not_free hnb' a (var 0)
  exact ⟨subst 0 (var 0) b', .next .root ((steps_subst_left sb a 0).trans (heq ▸ .refl)),
    (subst_neutral_normal (.var 0)).2 nb⟩

/-! ### Part 2: Semantic `L_app` Specifications (`SpecLApp*`) & Combinator Routing -/

def combL3xy : Term := lam (lam (app (var 1) (var 0)))
def combL3yx : Term := lam (lam (app (var 0) (var 1)))
def combDelta : Term := lam (app (var 0) (var 0))

def iterLift : Nat → Term → Term
  | 0, t => t
  | n + 1, t => lift 0 (iterLift n t)

theorem iterLift_lift0 (n : Nat) (t : Term) : iterLift n (lift 0 t) = iterLift (n + 1) t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterLift, ih]

theorem hasNormalForm_lift (k : Nat) (h : HasNormalForm t) : HasNormalForm (lift k t) := by
  obtain ⟨v, s, nv⟩ := h
  exact ⟨lift k v, steps_lift s k, (lift_normal_both k v).2 nv⟩

theorem hasNeutralNF_lift (k : Nat) (h : HasNeutralNF t) : HasNeutralNF (lift k t) := by
  obtain ⟨v, s, nv⟩ := h
  exact ⟨lift k v, steps_lift s k, (lift_normal_both k v).1 nv⟩

theorem hasNormalForm_iterLift (n : Nat) (h : HasNormalForm t) : HasNormalForm (iterLift n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hasNormalForm_lift 0 ih

theorem hasNormalForm_steps {t u : Term} (s : Steps t u) (h : HasNormalForm u) : HasNormalForm t :=
  let ⟨v, sv, nv⟩ := h; ⟨v, s.trans sv, nv⟩

theorem hasNeutralNF_steps {t u : Term} (s : Steps t u) (h : HasNeutralNF u) : HasNeutralNF t :=
  let ⟨v, sv, nv⟩ := h; ⟨v, s.trans sv, nv⟩

/-- Erasing neutral-body lambda (`L_app_ano` in `omega_norm.rs`). -/
def SpecLAppANo (t : Term) : Prop :=
  ∃ c, Steps t (lam c) ∧ HasNeutralNF c ∧ ¬ FreeIn 0 c

/-- Erasing normalizing-body lambda (`L_app_lno` in `omega_norm.rs`). -/
def SpecLAppLNo (t : Term) : Prop :=
  ∃ c, Steps t (lam c) ∧ HasNormalForm c ∧ ¬ FreeIn 0 c

/-- Identity-equivalent term (`L_app_i` in `omega_norm.rs`). -/
def SpecLAppI (t : Term) : Prop := Steps t combI

/-- `K`-equivalent term (`Mode::Kcomb`). -/
def SpecLAppK (t : Term) : Prop := Steps t combK

/-- `K_I`-equivalent term (`Mode::Ki`). -/
def SpecLAppKI (t : Term) : Prop := Steps t combKI

/-- 1-argument-safe normalizing term (`L_app_1` in `omega_norm.rs`), closed under `lift 0`. -/
def SpecLApp1 (t : Term) : Prop :=
  HasNormalForm t ∧ ∀ n v, HasNormalForm v → HasNormalForm (app (iterLift n t) v)

theorem SpecLAppANo.toLNo (h : SpecLAppANo t) : SpecLAppLNo t :=
  let ⟨c, s, hc, hnc⟩ := h; ⟨c, s, hc.hasNF, hnc⟩

theorem SpecLAppLNo.hasNF (h : SpecLAppLNo t) : HasNormalForm t := by
  obtain ⟨c, s, ⟨v, sv, nv⟩, _⟩ := h
  exact ⟨lam v, s.trans (steps_lam sv), normal_lam nv⟩

theorem SpecLAppI.hasNF (h : SpecLAppI t) : HasNormalForm t :=
  ⟨combI, h, normal_lam (NeutralNormal.var 0).normal⟩

theorem SpecLAppK.hasNF (h : SpecLAppK t) : HasNormalForm t :=
  ⟨combK, h, normal_lam (normal_lam (NeutralNormal.var 1).normal)⟩

theorem SpecLAppKI.hasNF (h : SpecLAppKI t) : HasNormalForm t :=
  ⟨combKI, h, normal_lam (normal_lam (NeutralNormal.var 0).normal)⟩

theorem SpecLAppANo.lift0 (h : SpecLAppANo t) : SpecLAppANo (lift 0 t) := by
  obtain ⟨c, s, hc, hnc⟩ := h
  exact ⟨lift 1 c, steps_lift s 0, hasNeutralNF_lift 1 hc, not_free_lift_hi Nat.zero_lt_one hnc⟩

theorem SpecLAppLNo.lift0 (h : SpecLAppLNo t) : SpecLAppLNo (lift 0 t) := by
  obtain ⟨c, s, hc, hnc⟩ := h
  exact ⟨lift 1 c, steps_lift s 0, hasNormalForm_lift 1 hc, not_free_lift_hi Nat.zero_lt_one hnc⟩

theorem SpecLAppI.lift0 (h : SpecLAppI t) : SpecLAppI (lift 0 t) := by
  simpa [SpecLAppI, combI, lift] using steps_lift h 0

theorem SpecLAppK.lift0 (h : SpecLAppK t) : SpecLAppK (lift 0 t) := by
  simpa [SpecLAppK, combK, lift] using steps_lift h 0

theorem SpecLAppKI.lift0 (h : SpecLAppKI t) : SpecLAppKI (lift 0 t) := by
  simpa [SpecLAppKI, combKI, lift] using steps_lift h 0

theorem SpecLApp1.lift0 (h : SpecLApp1 t) : SpecLApp1 (lift 0 t) := by
  refine ⟨hasNormalForm_lift 0 h.1, fun n v hv => ?_⟩
  rw [iterLift_lift0]
  exact h.2 (n + 1) v hv

theorem SpecLAppANo.app_any (hf : SpecLAppANo f) (a : Term) : HasNeutralNF (app f a) := by
  obtain ⟨c, s, hc, hnc⟩ := hf
  exact hasNeutralNF_steps (steps_app s .refl) (app_lam_erasing_neutral hc hnc)

/-- Theorem T2 (`N1+N2` propagation): applying any normalizing term `f` to an erasing
    neutral-body lambda `a : SpecLAppANo` normalizes. -/
theorem app_normal_erasing_neutral {f a : Term} (hf : HasNormalForm f) (ha : SpecLAppANo a) :
    HasNormalForm (app f a) := by
  obtain ⟨f', sf, nf⟩ := hf
  obtain ⟨c, sa, ⟨c', sc, nc⟩, hnc⟩ := ha
  have hnc' : ¬ FreeIn 0 c' := fun p => hnc (steps_freeIn sc p)
  have sa' : Steps a (lam c') := sa.trans (steps_lam sc)
  rcases normal_cases nf with hnf | ⟨b, eq, nb⟩
  · exact ⟨app f' (lam c'), steps_app sf sa',
      (NeutralNormal.app hnf (normal_lam nc.normal)).normal⟩
  · subst eq
    obtain ⟨w, sw, nw⟩ := (subst_erasing_neutral nc hnc').2 nb
    exact ⟨w, (steps_app sf sa').trans (.next .root sw), nw⟩

theorem SpecLAppLNo.app_any (hf : SpecLAppLNo f) (a : Term) : HasNormalForm (app f a) := by
  obtain ⟨c, s, hc, hnc⟩ := hf
  exact hasNormalForm_steps (steps_app s .refl) (app_lam_erasing_normal hc hnc)

theorem SpecLAppI.app_nf (hf : SpecLAppI f) (ha : HasNormalForm a) : HasNormalForm (app f a) :=
  hasNormalForm_steps ((steps_app hf .refl).trans (.next .root .refl)) ha

theorem SpecLAppI.app_neutral (hf : SpecLAppI f) (ha : HasNeutralNF a) : HasNeutralNF (app f a) :=
  hasNeutralNF_steps ((steps_app hf .refl).trans (.next .root .refl)) ha

theorem SpecLApp1.app_nf (hf : SpecLApp1 f) (ha : HasNormalForm a) : HasNormalForm (app f a) :=
  hf.2 0 a ha

theorem SpecLAppLNo.to1 (h : SpecLAppLNo t) : SpecLApp1 t := by
  refine ⟨h.hasNF, fun n v _ => ?_⟩
  have hl : ∀ m, SpecLAppLNo (iterLift m t) := by
    intro m; induction m with | zero => exact h | succ m ih => exact ih.lift0
  exact (hl n).app_any v

theorem SpecLAppI.to1 (h : SpecLAppI t) : SpecLApp1 t := by
  refine ⟨h.hasNF, fun n v hv => ?_⟩
  have hl : ∀ m, SpecLAppI (iterLift m t) := by
    intro m; induction m with | zero => exact h | succ m ih => exact ih.lift0
  exact (hl n).app_nf hv

theorem specLApp1_of_neutral (h : HasNeutralNF t) : SpecLApp1 t := by
  refine ⟨h.hasNF, fun n v hv => ?_⟩
  have hl : ∀ m, HasNeutralNF (iterLift m t) := by
    intro m; induction m with | zero => exact h | succ m ih => exact hasNeutralNF_lift 0 ih
  exact (app_neutral_normal (hl n) hv).hasNF

/-- Helper: `lift 0 x` never has `var 0` free. -/
theorem not_free_zero_lift0 (x : Term) : ¬ FreeIn 0 (lift 0 x) := by
  have go : ∀ j (t : Term), ¬ FreeIn j (lift j t) := by
    intro j t; induction t generalizing j with
    | var i => simp only [lift, FreeIn]; split <;> omega
    | lam b ih => exact ih (j + 1)
    | app f a il ir => rintro (p | p); exact il j p; exact ir j p
  exact go 0 x

theorem specLAppANo_appK (h : HasNeutralNF x) : SpecLAppANo (app combK x) :=
  ⟨lift 0 x, .next .root .refl, hasNeutralNF_lift 0 h, not_free_zero_lift0 x⟩

theorem specLAppLNo_appK (h : HasNormalForm x) : SpecLAppLNo (app combK x) :=
  ⟨lift 0 x, .next .root .refl, hasNormalForm_lift 0 h, not_free_zero_lift0 x⟩

theorem specLAppI_appKI (y : Term) : SpecLAppI (app combKI y) :=
  .next .root .refl

theorem lift1_lift0 (t : Term) : lift 1 (lift 0 t) = lift 0 (lift 0 t) := by
  have go : ∀ k (t : Term), lift (k + 1) (lift k t) = lift k (lift k t) := by
    intro k t; induction t generalizing k with
    | var i =>
      simp only [lift]
      by_cases h : i < k
      · have h1 : i < k + 1 := Nat.lt_succ_of_lt h
        simp [h, h1]
      · have h1 : ¬ i + 1 < k + 1 := fun c => h (Nat.lt_of_succ_lt_succ c)
        have h2 : ¬ i + 1 < k := fun c => h (Nat.lt_trans (Nat.lt_succ_self i) c)
        simp [h, h1, h2]
    | lam b ih => exact congrArg lam (ih (k + 1))
    | app f a il ir => exact app_eq (il k) (ir k)
  exact go 0 t

theorem specLApp1_l3xy (hf : SpecLApp1 f) : SpecLApp1 (app combL3xy f) := by
  have s1 : Steps (app combL3xy f) (lam (app (lift 0 f) (var 0))) := by
    refine .next .root .refl
  have hnf : HasNormalForm (app combL3xy f) := by
    have ha : HasNormalForm (app (lift 0 f) (var 0)) :=
      hf.lift0.app_nf (HasNeutralNF.hasNF ⟨var 0, .refl, .var 0⟩)
    obtain ⟨v, sv, nv⟩ := ha
    exact ⟨lam v, s1.trans (steps_lam sv), normal_lam nv⟩
  refine ⟨hnf, fun n v hv => ?_⟩
  have hl : ∀ m, Steps (iterLift m (app combL3xy f)) (lam (app (iterLift (m + 1) f) (var 0))) := by
    intro m; induction m with
    | zero => exact s1
    | succ m ih =>
      have s := steps_lift ih 0
      simpa [iterLift, lift, lift1_lift0] using s
  have s2 : Steps (app (lam (app (iterLift (n + 1) f) (var 0))) v) (app (iterLift n f) v) := by
    have r : Beta (app (lam (app (iterLift (n + 1) f) (var 0))) v)
        (subst 0 v (app (iterLift (n + 1) f) (var 0))) := .root
    have eq : subst 0 v (app (iterLift (n + 1) f) (var 0)) = app (iterLift n f) v := by
      simp [subst, iterLift, sub_lift]
    rw [eq] at r
    exact .next r .refl
  exact hasNormalForm_steps ((steps_app (hl n) .refl).trans s2) (hf.2 n v hv)

theorem specLApp1_l3yx (ha : HasNeutralNF a) : SpecLApp1 (app combL3yx a) := by
  have s1 : Steps (app combL3yx a) (lam (app (var 0) (lift 0 a))) := .next .root .refl
  have hnf : HasNormalForm (app combL3yx a) := by
    obtain ⟨v, sv, nv⟩ := hasNeutralNF_lift 0 ha
    exact ⟨lam (app (var 0) v), s1.trans (steps_lam (steps_app .refl sv)),
      normal_lam (NeutralNormal.app (.var 0) nv.normal).normal⟩
  refine ⟨hnf, fun n v hv => ?_⟩
  have hl : ∀ m, Steps (iterLift m (app combL3yx a)) (lam (app (var 0) (iterLift (m + 1) a))) := by
    intro m; induction m with
    | zero => exact s1
    | succ m ih => simpa [iterLift, lift, lift1_lift0] using steps_lift ih 0
  have hal : ∀ m, HasNeutralNF (iterLift m a) := by
    intro m; induction m with | zero => exact ha | succ m ih => exact hasNeutralNF_lift 0 ih
  have s2 : Steps (app (lam (app (var 0) (iterLift (n + 1) a))) v) (app v (iterLift n a)) := by
    have r : Beta (app (lam (app (var 0) (iterLift (n + 1) a))) v)
        (subst 0 v (app (var 0) (iterLift (n + 1) a))) := .root
    have eq : subst 0 v (app (var 0) (iterLift (n + 1) a)) = app v (iterLift n a) := by
      simp [subst, iterLift, sub_lift]
    rw [eq] at r
    exact .next r .refl
  exact hasNormalForm_steps ((steps_app (hl n) .refl).trans s2) (app_normal_neutral hv (hal n))

/-- Pure-β (`N3b`) `L3_xy` routing for `K_I`: `L3_xy K_I ->_β λy. K_I y ->_β λy. I = K_I` (zero η). -/
theorem specLAppKI_l3xy {f : Term} (hf : SpecLAppKI f) : SpecLAppKI (app combL3xy f) := by
  have s1 : Beta (app combL3xy combKI) (lam (app combKI (var 0))) := by
    have r : Beta (app combL3xy combKI) (subst 0 combKI (lam (app (var 1) (var 0)))) := .root
    simpa [combL3xy, combKI, subst, lift] using r
  have s2 : Beta (lam (app combKI (var 0))) combKI := by
    have r : Beta (app combKI (var 0)) (lam (var 0)) := by
      have r0 : Beta (app combKI (var 0)) (subst 0 (var 0) (lam (var 0))) := .root
      simpa [combKI, subst] using r0
    exact .body r
  exact (steps_app .refl hf).trans (.next s1 (.next s2 .refl))

/-- Pure-β (`N3b`) `L3_xy` routing for `K`: `L3_xy K ->_β λy. K y ->_β λy. λz. y = K` (zero η). -/
theorem specLAppK_l3xy {f : Term} (hf : SpecLAppK f) : SpecLAppK (app combL3xy f) := by
  have s1 : Beta (app combL3xy combK) (lam (app combK (var 0))) := by
    have r : Beta (app combL3xy combK) (subst 0 combK (lam (app (var 1) (var 0)))) := .root
    simpa [combL3xy, combK, subst, lift] using r
  have s2 : Beta (lam (app combK (var 0))) combK := by
    have r : Beta (app combK (var 0)) (lam (var 1)) := by
      have r0 : Beta (app combK (var 0)) (subst 0 (var 0) (lam (var 1))) := .root
      simpa [combK, subst, lift] using r0
    exact .body r
  exact (steps_app .refl hf).trans (.next s1 (.next s2 .refl))

theorem specLAppKI_appI {f a : Term} (hf : SpecLAppI f) (ha : SpecLAppKI a) :
    SpecLAppKI (app f a) :=
  ((steps_app hf .refl).trans (.next .root .refl)).trans ha

theorem specLAppK_appI {f a : Term} (hf : SpecLAppI f) (ha : SpecLAppK a) :
    SpecLAppK (app f a) :=
  ((steps_app hf .refl).trans (.next .root .refl)).trans ha

theorem specLAppKI_appK {a y : Term} (ha : SpecLAppKI a) : SpecLAppKI (app (app combK a) y) :=
  (step_k a y).trans ha

theorem specLAppK_appK {a y : Term} (ha : SpecLAppK a) : SpecLAppK (app (app combK a) y) :=
  (step_k a y).trans ha

theorem specLAppKI_appKI {y a : Term} (ha : SpecLAppKI a) : SpecLAppKI (app (app combKI y) a) :=
  (step_ki y a).trans ha

theorem specLAppK_appKI {y a : Term} (ha : SpecLAppK a) : SpecLAppK (app (app combKI y) a) :=
  (step_ki y a).trans ha

theorem specLAppKI_erasing (y : Term) : SpecLAppKI (app (lam combKI) y) := by
  have r : Beta (app (lam combKI) y) (subst 0 y combKI) := .root
  simpa [SpecLAppKI, combKI, subst] using Steps.next r .refl

theorem specLAppK_erasing (y : Term) : SpecLAppK (app (lam combK) y) := by
  have r : Beta (app (lam combK) y) (subst 0 y combK) := .root
  simpa [SpecLAppK, combK, subst] using Steps.next r .refl

/-! ### Part 3: Theorems T3–T7 (Parametric Mode Substitution Preservation & Thrush) -/

/-- Parametric substitution safety modes matching Pass 2 of `omega_norm.rs`. -/
inductive SubMode where
  | I | K | Ki | Kcomb | One | Na

def ModeArg : SubMode → Term → Prop
  | .I, u => SpecLAppI u
  | .K, u => SpecLAppLNo u
  | .Ki, u => SpecLAppKI u
  | .Kcomb, u => SpecLAppK u
  | .One, u => SpecLApp1 u
  | .Na, u => HasNormalForm u

theorem ModeArg.hasNF {m : SubMode} {u : Term} (h : ModeArg m u) : HasNormalForm u := by
  cases m with
  | I => exact SpecLAppI.hasNF h
  | K => exact SpecLAppLNo.hasNF h
  | Ki => exact SpecLAppKI.hasNF h
  | Kcomb => exact SpecLAppK.hasNF h
  | One => exact h.1
  | Na => exact h

theorem ModeArg.lift0 {m : SubMode} {u : Term} (h : ModeArg m u) : ModeArg m (lift 0 u) := by
  cases m with
  | I => exact SpecLAppI.lift0 h
  | K => exact SpecLAppLNo.lift0 h
  | Ki => exact SpecLAppKI.lift0 h
  | Kcomb => exact SpecLAppK.lift0 h
  | One => exact SpecLApp1.lift0 h
  | Na => exact hasNormalForm_lift 0 h

/-- Inductive mode-safe term grammar for index `k`, covering `Mode::{I,K,Ki,Kcomb,One,Na}` in `omega_norm_modes.rs`. -/
inductive ModeSafe : SubMode → Nat → Term → Prop where
  | var {m : SubMode} (i : Nat) : ModeSafe m k (var i)
  | lam {m : SubMode} : ModeSafe m (k + 1) b → ModeSafe m k (lam b)
  | app_no_head {m : SubMode} : ¬ FreeIn k f → HasNeutralNF f → ModeSafe m k a → ModeSafe m k (app f a)
  | app_no_arg {m : SubMode} : ModeSafe m k f → ¬ FreeIn k a → HasNeutralNF a → ModeSafe m k (app f a)
  | app_ano_arg {m : SubMode} : ModeSafe m k f → ¬ FreeIn k a → SpecLAppANo a → ModeSafe m k (app f a)
  | app_i_var : ModeSafe .I k a → ModeSafe .I k (app (var k) a)
  | app_k_var (a : Term) : ModeSafe .K k (app (var k) a)
  | app_ki_var (a : Term) : ModeSafe .Ki k (app (var k) a)
  | app_ki_2 (a : Term) : ModeSafe .Ki k b → ModeSafe .Ki k (app (app (var k) a) b)
  | app_kc_1 : ModeSafe .Kcomb k a → ModeSafe .Kcomb k (app (var k) a)
  | app_kc_2 (b : Term) : ModeSafe .Kcomb k a → ModeSafe .Kcomb k (app (app (var k) a) b)
  | app_one_var : ModeSafe .One k a → ModeSafe .One k (app (var k) a)
  | app_one_delta : ModeSafe .One k (app combDelta (var k))
  | app_erasing {m : SubMode} : ModeSafe m (k + 1) b → ¬ FreeIn 0 b → ModeSafe m k (app (lam b) a)
  | app_combI {m : SubMode} : ModeSafe m k a → ModeSafe m k (app combI a)
  | app_combK {m : SubMode} (y : Term) : ModeSafe m k x → ModeSafe m k (app (app combK x) y)
  | app_combKI {m : SubMode} (y : Term) : ModeSafe m k x → ModeSafe m k (app (app combKI y) x)
  | app_lam_v0_k (a : Term) : ModeSafe .K k (app (lam (app (var 0) a)) (var k))
  | app_lam_v0_ki (a : Term) : ModeSafe .Ki k (app (lam (app (var 0) a)) (var k))

private theorem subst_not_free_neutral {k : Nat} {f u : Term}
    (hnf : ¬ FreeIn k f) (hn : HasNeutralNF f) : HasNeutralNF (subst k u f) := by
  rw [subst_not_free hnf u (var 0)]
  obtain ⟨v, sv, nv⟩ := hn
  exact ⟨subst k (var 0) v, steps_subst_left sv (var 0) k, (subst_neutral_normal (.var 0)).1 nv⟩

private theorem subst_not_free_specLAppANo {k : Nat} {a u : Term}
    (hnf : ¬ FreeIn k a) (ha : SpecLAppANo a) : SpecLAppANo (subst k u a) := by
  rw [subst_not_free hnf u (var 0)]
  obtain ⟨c, sa, ⟨c', sc, nc⟩, hnc⟩ := ha
  refine ⟨subst (k + 1) (var 1) c, steps_subst_left sa (var 0) k,
    ⟨subst (k + 1) (var 1) c', steps_subst_left sc (var 1) (k + 1),
      (subst_neutral_normal (.var 1)).1 nc⟩, fun hf => ?_⟩
  rcases freeIn_subst hf with hc | hv
  · exact hnc (by simpa [bump] using hc)
  · simp [FreeIn] at hv

/-- Unified substitution soundness for `Mode::{I, K, Ki, Kcomb, One, Na}` (Theorems T3–T5). -/
theorem modeSafe_subst {m : SubMode} {k : Nat} {t u : Term}
    (ht : ModeSafe m k t) (hu : ModeArg m u) : HasNormalForm (subst k u t) := by
  induction ht generalizing u with
  | var i =>
    simp only [subst]
    split
    · exact (HasNeutralNF.hasNF ⟨var i, .refl, .var i⟩)
    · split
      · exact hu.hasNF
      · exact (HasNeutralNF.hasNF ⟨var (i - 1), .refl, .var (i - 1)⟩)
  | lam _ ih =>
    obtain ⟨v, sv, nv⟩ := ih hu.lift0
    exact ⟨lam v, steps_lam sv, normal_lam nv⟩
  | app_no_head hnf hf _ iha =>
    exact (app_neutral_normal (subst_not_free_neutral hnf hf) (iha hu)).hasNF
  | app_no_arg _ hna ha ihf =>
    exact app_normal_neutral (ihf hu) (subst_not_free_neutral hna ha)
  | app_ano_arg _ hna ha ihf =>
    exact app_normal_erasing_neutral (ihf hu) (subst_not_free_specLAppANo hna ha)
  | app_i_var _ iha =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hu.app_nf (iha hu)
  | app_k_var a =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hu.app_any (subst _ u a)
  | app_ki_var a =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hasNormalForm_steps (steps_app hu .refl) (specLAppI_appKI _).hasNF
  | app_ki_2 a _ ihb =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hasNormalForm_steps ((steps_app (steps_app hu .refl) .refl).trans (step_ki _ _)) (ihb hu)
  | app_kc_1 _ iha =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hasNormalForm_steps (steps_app hu .refl) (specLAppLNo_appK (iha hu)).hasNF
  | app_kc_2 b _ iha =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hasNormalForm_steps ((steps_app (steps_app hu .refl) .refl).trans (step_k _ _)) (iha hu)
  | app_one_var _ iha =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact hu.app_nf (iha hu)
  | app_one_delta =>
    simp only [combDelta, subst, Nat.lt_irrefl, ↓reduceIte]
    have s : Steps (app (lam (app (var 0) (var 0))) u) (app u u) := by
      have r : Beta (app (lam (app (var 0) (var 0))) u) (subst 0 u (app (var 0) (var 0))) := .root
      simpa [subst] using Steps.next r .refl
    exact hasNormalForm_steps s (hu.app_nf hu.1)
  | app_erasing _ hnb ihb =>
    refine app_lam_erasing_normal (ihb hu.lift0) fun hf => ?_
    rcases freeIn_subst hf with hb | hu0
    · exact hnb (by simpa [bump] using hb)
    · exact not_free_zero_lift0 u hu0
  | app_combI _ iha =>
    simp only [combI, subst]
    exact hasNormalForm_steps (.next .root .refl) (iha hu)
  | app_combK y _ ihx =>
    simp only [combK, subst]
    exact hasNormalForm_steps (step_k _ _) (ihx hu)
  | app_combKI y _ ihx =>
    simp only [combKI, subst]
    exact hasNormalForm_steps (step_ki _ _) (ihx hu)
  | app_lam_v0_k a =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    refine hasNormalForm_steps (.next .root .refl) ?_
    simp only [subst]
    exact hu.app_any _
  | app_lam_v0_ki a =>
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    refine hasNormalForm_steps (.next .root .refl) ?_
    simp only [subst]
    exact hasNormalForm_steps (steps_app hu .refl) (specLAppI_appKI _).hasNF

/-- Theorem T3: Substituting an identity-equivalent argument preserves `ModeSafe .I`. -/
theorem subst_I_preserve {k : Nat} {t u : Term} (ht : ModeSafe .I k t) (hu : SpecLAppI u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

/-- Theorem T4: Substituting an erasing lambda preserves `ModeSafe .K`. -/
theorem subst_K_erasing {k : Nat} {t u : Term} (ht : ModeSafe .K k t) (hu : SpecLAppLNo u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

/-- Theorem T5: Substituting a 1-argument-safe argument preserves `ModeSafe .One`. -/
theorem subst_1safe_preserve {k : Nat} {t u : Term} (ht : ModeSafe .One k t) (hu : SpecLApp1 u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

/-- Theorem T6: Substituting `K` or `K_I` preserves `ModeSafe .Kcomb` / `ModeSafe .Ki`. -/
theorem subst_Kcomb_preserve {k : Nat} {t u : Term} (ht : ModeSafe .Kcomb k t) (hu : SpecLAppK u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

theorem subst_KI_preserve {k : Nat} {t u : Term} (ht : ModeSafe .Ki k t) (hu : SpecLAppKI u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

/-- Non-applicative substitution preservation (`Mode::Na` in `omega_norm_modes.rs`). -/
theorem subst_Na_preserve {k : Nat} {t u : Term} (ht : ModeSafe .Na k t) (hu : HasNormalForm u) :
    HasNormalForm (subst k u t) :=
  modeSafe_subst ht hu

private theorem lift_of_not_free_ge {j : Nat} {t : Term} (h : ∀ i, j ≤ i → ¬ FreeIn i t) :
    lift j t = t := by
  induction t generalizing j with
  | var i =>
    simp only [lift]
    split
    · rfl
    · rename_i hlt; exact False.elim (h i (Nat.le_of_not_lt hlt) rfl)
  | lam b ih =>
    refine congrArg lam (ih fun i hi hb => ?_)
    cases i with
    | zero => omega
    | succ m => exact h m (Nat.le_of_succ_le_succ hi) hb
  | app f a il ir =>
    exact app_eq (il fun i hi p => h i hi (.inl p)) (ir fun i hi p => h i hi (.inr p))

private theorem subst_var_of_not_free_gt {k : Nat} {t : Term} (h : ∀ i, k < i → ¬ FreeIn i t) :
    subst k (var k) t = t := by
  induction t generalizing k with
  | var i =>
    simp only [subst]
    split
    · rfl
    · split
      · rename_i _ heq; exact congrArg var heq.symm
      · rename_i h1 h2; exact False.elim (h i (by omega) rfl)
  | lam b ih =>
    have hlift : lift 0 (var k) = var (k + 1) := by simp [lift]
    rw [subst, hlift]
    refine congrArg lam (ih fun i hi hb => ?_)
    cases i with
    | zero => omega
    | succ m => exact h m (Nat.lt_of_succ_lt_succ hi) hb
  | app f a il ir =>
    exact app_eq (il fun i hi p => h i hi (.inl p)) (ir fun i hi p => h i hi (.inr p))

/-- `N3a` closed `Lam(H_na)` routing: any closed `lam b` with `ModeSafe .Na 0 b` is `SpecLApp1`,
    and erasing wrapper `app (lam (lam b)) y` routes directly into `SpecLApp1`. -/
theorem specLApp1_lam_modeNa_closed {b : Term} (hb : ModeSafe .Na 0 b)
    (hclosed : ∀ i, 0 < i → ¬ FreeIn i b) : SpecLApp1 (lam b) := by
  have hnf_b : HasNormalForm b := by
    have hsub := modeSafe_subst hb (HasNeutralNF.hasNF ⟨var 0, .refl, .var 0⟩)
    rwa [subst_var_of_not_free_gt hclosed] at hsub
  have hnf_lam : HasNormalForm (lam b) := by
    obtain ⟨v, sv, nv⟩ := hnf_b
    exact ⟨lam v, steps_lam sv, normal_lam nv⟩
  have hlift : ∀ n, iterLift n (lam b) = lam b := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterLift, ih]
      exact lift_of_not_free_ge fun i _ => hclosed (i + 1) (Nat.succ_pos i)
  refine ⟨hnf_lam, fun n v hv => ?_⟩
  rw [hlift n]
  exact hasNormalForm_steps (.next .root .refl) (modeSafe_subst hb hv)

theorem specLApp1_erasing_lam_modeNa {b y : Term} (hb : ModeSafe .Na 0 b)
    (hclosed : ∀ i, 0 < i → ¬ FreeIn i b) : SpecLApp1 (app (lam (lam b)) y) := by
  have hspec := specLApp1_lam_modeNa_closed hb hclosed
  have hstep : Steps (app (lam (lam b)) y) (lam b) := by
    have r : Beta (app (lam (lam b)) y) (subst 0 y (lam b)) := .root
    have heq : subst 0 y (lam b) = lam b := by
      have h0 : ¬ FreeIn 0 (lam b) := hclosed 1 (Nat.zero_lt_one)
      rw [subst_not_free h0 y (var 0)]
      exact subst_var_of_not_free_gt fun i _ => hclosed (i + 1) (Nat.succ_pos i)
    rw [heq] at r
    exact .next r .refl
  refine ⟨hasNormalForm_steps hstep hspec.1, fun n v hv => ?_⟩
  have hsteps : ∀ m, Steps (iterLift m (app (lam (lam b)) y)) (iterLift m (lam b)) := by
    intro m; induction m with
    | zero => exact hstep
    | succ m ih => exact steps_lift ih 0
  exact hasNormalForm_steps (steps_app (hsteps n) .refl) (hspec.2 n v hv)

/-- Theorem T7 (Thrush): `app (lam (app (var 0) x)) (lam b)` normalizes whenever `x` satisfies
    `ModeArg m` (shifted off `var 0`) and `b` is `ModeSafe m 0`. -/
theorem thrush_sound {m : SubMode} {x b : Term}
    (hx : ModeArg m x) (hb : ModeSafe m 0 b) :
    HasNormalForm (app (lam (app (var 0) (lift 0 x))) (lam b)) := by
  have s1 : Steps (app (lam (app (var 0) (lift 0 x))) (lam b)) (app (lam b) x) := by
    have r : Beta (app (lam (app (var 0) (lift 0 x))) (lam b))
        (subst 0 (lam b) (app (var 0) (lift 0 x))) := .root
    have eq : subst 0 (lam b) (app (var 0) (lift 0 x)) = app (lam b) x := by
      simp [subst, sub_lift]
    rw [eq] at r
    exact .next r .refl
  exact hasNormalForm_steps (s1.trans (.next .root .refl)) (modeSafe_subst hb hx)

/-! ### Part 4: Inductive Normalizing Grammar `InNorm` v2 & `norm_sound` -/

/-- Indexed normalizing grammar classes matching `omega_norm.rs` (`A` neutral-normal, `L` normal). -/
inductive NormCls where
  | A | L

/-- Inductive normalizing grammar v2 matching `omega_norm.rs` (T1–T7, erasing, `L_app` routing, Thrush). -/
inductive InNorm : NormCls → Term → Prop where
  | var (i : Nat) : InNorm .A (var i)
  | app_ah {c : NormCls} : InNorm .A f → InNorm c a → InNorm .A (app f a)
  | app_i {c : NormCls} : InNorm c a → InNorm c (app combI a)
  | app_lam_t1 {c : NormCls} : InNorm c b → InNorm .A a → InNorm c (app (lam b) a)
  | app_lam_no {c : NormCls} : InNorm c b → ¬ FreeIn 0 b → InNorm c (app (lam b) a)
  | app_k {c : NormCls} : InNorm c x → InNorm c (app (app combK x) y)
  | app_ki {c : NormCls} : InNorm c x → InNorm c (app (app combKI y) x)
  | app_v0_ano : InNorm .A c → ¬ FreeIn 0 c → InNorm .A (app (lam (app (var 0) m)) (lam c))
  | lam_h {c : NormCls} : InNorm c b → InNorm .L (lam b)
  | app_t2 {c : NormCls} : InNorm c b → InNorm .A d → ¬ FreeIn 0 d → InNorm .L (app (lam b) (lam d))
  | app_k_lam {c : NormCls} : InNorm c x → InNorm .L (app combK x)
  | app_ki_lam : InNorm .L (app combKI y)
  | app_la : InNorm .L f → InNorm .A a → InNorm .L (app f a)
  -- v2/v3 additions: Pass-2 mode lambdas, `L_app` subcategory routing, Thrush (T3–T7), and `arg_ano` propagation
  | app_lam_mode {m : SubMode} : ModeSafe m 0 b → ModeArg m a → InNorm .L (app (lam b) a)
  | app_l_ano : InNorm .L f → SpecLAppANo a → InNorm .L (app f a)
  | app_lapp_ano : SpecLAppANo f → InNorm .A (app f a)
  | app_lapp_lno : SpecLAppLNo f → InNorm .L (app f a)
  | app_lapp_i {c : NormCls} : SpecLAppI f → InNorm c a → InNorm c (app f a)
  | app_lapp_1 {c : NormCls} : SpecLApp1 f → InNorm c a → InNorm .L (app f a)
  | app_thrush {m : SubMode} : ModeArg m x → ModeSafe m 0 b →
      InNorm .L (app (lam (app (var 0) (lift 0 x))) (lam b))

abbrev InA := InNorm .A
abbrev InL := InNorm .L
def InH (t : Term) : Prop := ∃ c, InNorm c t

def NormSpec : NormCls → Term → Prop
  | .A, t => HasNeutralNF t
  | .L, t => HasNormalForm t

private theorem normSpec_hasNF {c : NormCls} (h : NormSpec c t) : HasNormalForm t := by
  cases c with
  | A => exact h.hasNF
  | L => exact h

theorem norm_sound_cls {c : NormCls} {t : Term} (h : InNorm c t) : NormSpec c t := by
  induction h with
  | var i => exact ⟨var i, .refl, .var i⟩
  | app_ah _ _ ihf iha => exact app_neutral_normal ihf (normSpec_hasNF iha)
  | @app_i _ c _ iha =>
    cases c with
    | A => obtain ⟨v, s, nv⟩ := iha; exact ⟨v, .next .root s, nv⟩
    | L => obtain ⟨v, s, nv⟩ := iha; exact ⟨v, .next .root s, nv⟩
  | @app_lam_t1 _ _ c _ _ ihb iha =>
    cases c with
    | A => exact app_lam_neutral ihb iha
    | L => exact app_lam_normal_neutral ihb iha
  | @app_lam_no _ _ c _ hnf ihb =>
    cases c with
    | A => exact app_lam_erasing_neutral ihb hnf
    | L => exact app_lam_erasing_normal ihb hnf
  | @app_k _ _ c _ ihx =>
    cases c with
    | A => obtain ⟨v, s, nv⟩ := ihx; exact ⟨v, (step_k _ _).trans s, nv⟩
    | L => obtain ⟨v, s, nv⟩ := ihx; exact ⟨v, (step_k _ _).trans s, nv⟩
  | @app_ki _ _ c _ ihx =>
    cases c with
    | A => obtain ⟨v, s, nv⟩ := ihx; exact ⟨v, (step_ki _ _).trans s, nv⟩
    | L => obtain ⟨v, s, nv⟩ := ihx; exact ⟨v, (step_ki _ _).trans s, nv⟩
  | @app_v0_ano c m _ hnc ihc =>
    have s1 : Steps (app (lam (app (var 0) m)) (lam c)) (app (lam c) (subst 0 (lam c) m)) :=
      .next .root .refl
    obtain ⟨v, sv, nv⟩ := app_lam_erasing_neutral ihc hnc
    exact ⟨v, s1.trans sv, nv⟩
  | lam_h _ ihb =>
    obtain ⟨v, s, nv⟩ := normSpec_hasNF ihb
    exact ⟨lam v, steps_lam s, normal_lam nv⟩
  | app_t2 _ _ hnc ihb ihc =>
    obtain ⟨b', sb, nb⟩ := normSpec_hasNF ihb
    obtain ⟨c', sc, nc⟩ := ihc
    have hnc' : ¬ FreeIn 0 c' := fun p => hnc (steps_freeIn sc p)
    obtain ⟨w, sw, nw⟩ := (subst_erasing_neutral nc hnc').2 nb
    have s0 : Steps (app (lam _) (lam _)) (subst 0 (lam c') b') :=
      Steps.next .root (steps_subst_both sb (steps_lam sc) 0)
    exact ⟨w, s0.trans sw, nw⟩
  | @app_k_lam x _ _ ihx =>
    obtain ⟨v, s, nv⟩ := normSpec_hasNF ihx
    have s1 : Beta (app combK x) (lam (lift 0 x)) := .root
    exact ⟨lam (lift 0 v), .next s1 (steps_lam (steps_lift s 0)),
      normal_lam ((lift_normal_both 0 v).2 nv)⟩
  | app_ki_lam => exact ⟨combI, .next .root .refl, normal_lam (NeutralNormal.var 0).normal⟩
  | app_la _ _ ihf iha => exact app_normal_neutral ihf iha
  | app_lam_mode hb ha => exact hasNormalForm_steps (.next .root .refl) (modeSafe_subst hb ha)
  | app_l_ano _ ha ihf => exact app_normal_erasing_neutral ihf ha
  | app_lapp_ano hf => exact hf.app_any _
  | app_lapp_lno hf => exact hf.app_any _
  | @app_lapp_i _ _ c hf _ iha =>
    cases c with
    | A => exact hf.app_neutral iha
    | L => exact hf.app_nf iha
  | app_lapp_1 hf _ iha => exact hf.app_nf (normSpec_hasNF iha)
  | app_thrush hx hb => exact thrush_sound hx hb

theorem norm_sound (h : InH t) : HasNormalForm t :=
  let ⟨_, hc⟩ := h; normSpec_hasNF (norm_sound_cls hc)

end Limb.OmegaVerify
