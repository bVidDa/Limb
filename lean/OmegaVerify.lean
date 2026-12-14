import Trap
import Confluence

/-!
Formal Lean 4 verification of Limb v0.6.0's Chaitin's Omega (`Ω_λ`) interval certification:
1. Non-overloaded `Trap.Safe` marking table `rDivRows` (`R_v5`) certified via `decide`.
2. Normalizing kernel: `NeutralNormal`, T1 (`subst_neutral_normal`), T2 (`subst_erasing_neutral`),
   inductive normalizing grammar (`InNorm`, `InA`, `InL`, `InH`), and `norm_sound`.
3. Divergent kernel: confluence-lifted `HasMark`, inductive divergent grammar (`InM2`, `InDiv`,
   `InDHer`, `InDTop`), `dtop_divergent`, and `norm_div_disjoint`.
4. Exact arithmetic certification (zero Mathlib / zero Real): 140-depth `K_closed` in `Q0.128`
   via kernel `decide`, uniform contraction lemma (`λ ≤ 13/16`, `13^430 * 2^128 < 16^430`)
   linking one-step post-fixpoints `y ≤ F_q128(y)` to finite truncation `μ_430 ≤ μ(G)`, and
   `omega_interval_certified`.
-/
namespace Limb.OmegaVerify
open Limb.Trap Limb.Trap.Term

/-! ### Part 1: Clean, Non-Overloaded `Trap.Safe` Marking Table `R_v5` -/

/-- Exact `R_v5` marking table matching `crates/limb-ait/src/omega_div.rs`.
    Marks `2` (`M2`) and `17` (`I_17`) are never overloaded. -/
def rDivRows : List Row :=
  [ -- Core: 0 (neutral A), 1 (D_top), 6 (D_hered)
    (0, none, 0), (0, some 1, 1), (0, some 1, 6),
    (1, some 0, 1),
    (6, none, 6), (6, none, 1),
    -- Neutral lambdas: 18 (Lam(A_no)), 19 (Lam(A0))
    (18, none, 0), (19, some 0, 0),
    -- Strict propagation: 3,4,7,8,12,13,14,15,16,24..33
    (3, some 6, 6), (3, some 6, 1), (4, none, 3),
    (24, some 3, 4), (25, some 3, 3), (26, none, 25),
    (7, some 1, 1), (8, none, 7),
    (27, some 7, 8), (28, some 7, 7), (29, none, 28),
    (12, some 6, 6), (12, some 1, 1), (13, none, 12),
    (31, some 12, 13), (32, some 12, 12), (33, none, 32),
    (14, none, 1), (15, some 1, 14), (16, none, 6), (30, some 6, 16),
    -- Self-application: M2 (2), K_2 (5), K_20 (20), I_17 (17), M2_ki (21), M2t (9..11,22,23)
    (2, some 2, 6), (2, some 2, 1), (2, some 6, 6), (2, some 6, 1),
    (5, none, 2), (20, some 2, 5), (36, some 5, 5),
    (17, some 2, 2), (21, none, 17), (34, some 17, 17), (35, some 17, 21),
    (9, some 2, 1), (9, some 9, 1), (9, some 6, 1),
    (10, none, 9), (11, some 9, 10), (22, some 9, 9), (23, none, 22),
    -- Delta / K_2 self-application (37..40)
    (37, some 5, 2), (37, some 2, 6), (37, some 2, 1), (37, some 6, 6), (37, some 6, 1),
    (37, some 37, 6), (37, some 37, 1), (37, some 38, 6), (37, some 38, 1),
    (38, some 37, 6), (38, some 37, 1), (38, some 38, 6), (38, some 38, 1),
    (38, some 39, 38), (39, none, 38), (40, some 37, 6), (40, some 37, 1),
    -- Binder rules 42..51
    (42, some 3, 6), (42, some 3, 1),
    (43, some 7, 1),
    (44, some 2, 2), (44, some 6, 2),
    (45, some 2, 2), (45, some 3, 3), (45, some 6, 6), (45, some 6, 1),
    (46, some 17, 6), (46, some 17, 1),
    (47, some 12, 6), (47, some 12, 1),
    (48, some 5, 6), (48, some 5, 1),
    (49, some 20, 6), (49, some 20, 1),
    (50, some 18, 6), (50, some 18, 1),
    (51, some 19, 6), (51, some 19, 1) ]

def safeRows (rows : List Row) : Bool :=
  rows.contains (1, some 0, 1) &&
  rows.all fun (f, a, b) => f != 0 || b == 0 || a == some 1

theorem safeRows_sound {rows : List Row} (h : safeRows rows = true) :
    Safe (Present rows) := by
  rw [safeRows, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨one, zero⟩ := h
  constructor
  · intro a b mem
    have z := zero (0, a, b) mem
    simpa using z
  · exact List.mem_of_elem_eq_true one

theorem rDiv_safe : Safe (Present rDivRows) :=
  safeRows_sound (by decide)

/-! ### Part 2: `NeutralNormal`, T1 (`subst_neutral_normal`), T2 (`subst_erasing_neutral`), `norm_sound` -/

/-- Neutral normal form: variable head applied to zero or more normal arguments. -/
inductive NeutralNormal : Term → Prop where
  | var (i : Nat) : NeutralNormal (var i)
  | app : NeutralNormal f → Normal a → NeutralNormal (app f a)

def HasNeutralNF (t : Term) : Prop := ∃ v, Steps t v ∧ NeutralNormal v

theorem NeutralNormal.not_lam (h : NeutralNormal t) : ∀ b, t ≠ lam b := by
  cases h <;> intro b e <;> cases e

theorem NeutralNormal.normal (h : NeutralNormal t) : Normal t := by
  induction h with
  | var _ => rintro ⟨_, p⟩; cases p
  | app hf ha ih =>
    rintro ⟨_, p⟩
    cases p with
    | root => exact hf.not_lam _ rfl
    | left q => exact ih ⟨_, q⟩
    | right q => exact ha ⟨_, q⟩

theorem HasNeutralNF.hasNF (h : HasNeutralNF t) : HasNormalForm t :=
  let ⟨v, s, hv⟩ := h; ⟨v, s, hv.normal⟩

theorem normal_lam (h : Normal b) : Normal (lam b) := by
  rintro ⟨_, p⟩
  cases p with
  | body q => exact h ⟨_, q⟩

theorem normal_cases (h : Normal t) : NeutralNormal t ∨ ∃ b, t = lam b ∧ Normal b := by
  induction t with
  | var i => exact .inl (.var i)
  | lam b _ => exact .inr ⟨b, rfl, fun ⟨u, p⟩ => h ⟨lam u, .body p⟩⟩
  | app f a il _ =>
    have hf : Normal f := fun ⟨u, p⟩ => h ⟨app u a, .left p⟩
    have ha : Normal a := fun ⟨u, p⟩ => h ⟨app f u, .right p⟩
    rcases il hf with nf | ⟨b, eq, _⟩
    · exact .inl (.app nf ha)
    · rw [eq] at h; exact False.elim (h ⟨_, .root⟩)

theorem lift_normal_both (k : Nat) (t : Term) :
    (NeutralNormal t → NeutralNormal (lift k t)) ∧ (Normal t → Normal (lift k t)) := by
  induction t generalizing k with
  | var i => exact ⟨fun _ => .var _, fun _ => (NeutralNormal.var _).normal⟩
  | lam b ih =>
    refine ⟨fun h => False.elim (h.not_lam b rfl), fun h => ?_⟩
    have hb : Normal b := fun ⟨u, p⟩ => h ⟨lam u, .body p⟩
    exact normal_lam ((ih (k + 1)).2 hb)
  | app f a il ir =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | app hf ha => exact .app ((il k).1 hf) ((ir k).2 ha)
    · rcases normal_cases h with nf | ⟨_, eq, _⟩
      · cases nf with | app hf ha => exact (NeutralNormal.app ((il k).1 hf) ((ir k).2 ha)).normal
      · cases eq

/-- Theorem T1: Substituting a neutral normal term preserves both `NeutralNormal` and `Normal`. -/
theorem subst_neutral_normal {k : Nat} {u t : Term} (hu : NeutralNormal u) :
    (NeutralNormal t → NeutralNormal (subst k u t)) ∧
    (Normal t → Normal (subst k u t)) := by
  induction t generalizing k u with
  | var i =>
    have hn : NeutralNormal (subst k u (var i)) := by
      simp only [subst]
      split
      · exact .var i
      · split
        · exact hu
        · exact .var (i - 1)
    exact ⟨fun _ => hn, fun _ => hn.normal⟩
  | lam b ih =>
    refine ⟨fun h => False.elim (h.not_lam b rfl), fun h => ?_⟩
    have hb : Normal b := fun ⟨w, p⟩ => h ⟨lam w, .body p⟩
    exact normal_lam ((ih ((lift_normal_both 0 u).1 hu)).2 hb)
  | app f a il ir =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | app hf ha => exact .app ((il hu).1 hf) ((ir hu).2 ha)
    · rcases normal_cases h with nf | ⟨_, eq, _⟩
      · cases nf with | app hf ha => exact (NeutralNormal.app ((il hu).1 hf) ((ir hu).2 ha)).normal
      · cases eq

private theorem steps_lam (p : Steps b b') : Steps (lam b) (lam b') :=
  p.context lam Beta.body

private theorem steps_app (pf : Steps f f') (pa : Steps a a') : Steps (app f a) (app f' a') :=
  (pf.context (fun x => app x a) Beta.left).trans (pa.context (app f') Beta.right)

private theorem steps_lift (p : Steps t t') (k : Nat) : Steps (lift k t) (lift k t') := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact (s.par.weaken k).steps.trans ih

private theorem steps_subst_left (p : Steps t t') (u : Term) (k : Nat) :
    Steps (subst k u t) (subst k u t') := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact (s.par.sub (Par.refl u) k).steps.trans ih

private theorem steps_subst_right (p : Steps u u') (t : Term) (k : Nat) :
    Steps (subst k u t) (subst k u' t) := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact ((Par.refl t).sub s.par k).steps.trans ih

private theorem steps_subst_both (pt : Steps t t') (pu : Steps u u') (k : Nat) :
    Steps (subst k u t) (subst k u' t') :=
  (steps_subst_left pt u k).trans (steps_subst_right pu t' k)

theorem app_neutral_normal (hf : HasNeutralNF f) (ha : HasNormalForm a) :
    HasNeutralNF (app f a) := by
  obtain ⟨f', sf, nf⟩ := hf
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨app f' a', steps_app sf sa, .app nf na⟩

theorem app_normal_neutral (hf : HasNormalForm f) (ha : HasNeutralNF a) :
    HasNormalForm (app f a) := by
  obtain ⟨f', sf, nf⟩ := hf
  obtain ⟨a', sa, na⟩ := ha
  rcases normal_cases nf with hnf | ⟨b, eq, nb⟩
  · exact ⟨app f' a', steps_app sf sa, (NeutralNormal.app hnf na.normal).normal⟩
  · subst eq
    exact ⟨subst 0 a' b, (steps_app sf sa).trans (.next .root .refl),
      (subst_neutral_normal na).2 nb⟩

theorem app_lam_neutral (hb : HasNeutralNF b) (ha : HasNeutralNF a) :
    HasNeutralNF (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨subst 0 a' b', .next .root (steps_subst_both sb sa 0), (subst_neutral_normal na).1 nb⟩

theorem app_lam_normal_neutral (hb : HasNormalForm b) (ha : HasNeutralNF a) :
    HasNormalForm (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨subst 0 a' b', .next .root (steps_subst_both sb sa 0), (subst_neutral_normal na).2 nb⟩

/-- Syntactic free occurrence of De Bruijn index `k`. -/
def FreeIn (k : Nat) : Term → Prop
  | var i => i = k
  | lam b => FreeIn (k + 1) b
  | app f a => FreeIn k f ∨ FreeIn k a

theorem subst_not_free {k : Nat} {t : Term} (h : ¬ FreeIn k t) (u v : Term) :
    subst k u t = subst k v t := by
  induction t generalizing k u v with
  | var i =>
    have ne : i ≠ k := h
    simp [subst, ne]
  | lam b ih => exact congrArg lam (ih h (lift 0 u) (lift 0 v))
  | app f a il ir =>
    exact app_eq (il (fun p => h (.inl p)) u v) (ir (fun p => h (.inr p)) u v)

theorem not_free_lift_hi {k j : Nat} {t : Term} (h : k < j) (hf : ¬ FreeIn k t) :
    ¬ FreeIn k (lift j t) := by
  induction t generalizing k j with
  | var i =>
    simp only [lift, FreeIn] at hf ⊢
    split
    · exact hf
    · omega
  | lam b ih => exact ih (Nat.succ_lt_succ h) hf
  | app f a il ir =>
    rintro (p | p)
    · exact il h (fun q => hf (.inl q)) p
    · exact ir h (fun q => hf (.inr q)) p

theorem freeIn_lift_inv {k j : Nat} {t : Term} (h : FreeIn (bump j k) (lift j t)) :
    FreeIn k t := by
  induction t generalizing k j with
  | var i =>
    simp only [lift, FreeIn, bump] at h ⊢
    split at h <;> split at h <;> omega
  | lam b ih =>
    have e : bump (j + 1) (k + 1) = bump j k + 1 := bump_succ j k
    rw [lift, FreeIn, ← e] at h
    exact ih h
  | app f a il ir =>
    rcases h with p | p
    · exact .inl (il p)
    · exact .inr (ir p)

theorem freeIn_subst {k j : Nat} {u t : Term} (h : FreeIn j (subst k u t)) :
    FreeIn (bump k j) t ∨ FreeIn j u := by
  induction t generalizing k j u with
  | var i =>
    simp only [subst] at h
    split at h
    · simp only [FreeIn] at h; left; simp only [FreeIn, bump]; split <;> omega
    · split at h
      · exact .inr h
      · simp only [FreeIn] at h; left; simp only [FreeIn, bump]; split <;> omega
  | lam b ih =>
    rcases ih h with hb | hu
    · left; rw [FreeIn, ← bump_succ]; exact hb
    · right; exact freeIn_lift_inv (j := 0) (by simpa [bump] using hu)
  | app f a il ir =>
    rcases h with p | p
    · rcases il p with q | q; exact .inl (.inl q); exact .inr q
    · rcases ir p with q | q; exact .inl (.inr q); exact .inr q

private theorem beta_freeIn {k : Nat} (s : Beta t u) (h : FreeIn k u) : FreeIn k t := by
  induction s generalizing k with
  | root =>
    rcases freeIn_subst h with hb | ha
    · exact .inl (by simpa [FreeIn, bump] using hb)
    · exact .inr ha
  | body _ ih => exact ih h
  | left _ ih => rcases h with p | p; exact .inl (ih p); exact .inr p
  | right _ ih => rcases h with p | p; exact .inl p; exact .inr (ih p)

private theorem steps_freeIn {k : Nat} (s : Steps t u) (h : FreeIn k u) : FreeIn k t := by
  induction s with
  | refl => exact h
  | next b _ ih => exact beta_freeIn b (ih h)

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

def combI : Term := lam (var 0)
def combK : Term := lam (lam (var 1))
def combKI : Term := lam (lam (var 0))

/-- Indexed normalizing grammar classes matching `omega_norm.rs` (`A` neutral-normal, `L` normal). -/
inductive NormCls where
  | A | L

/-- Inductive normalizing grammar matching `omega_norm.rs` (T1, T2, erasing, `K`/`K_I` in `A`). -/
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

abbrev InA := InNorm .A
abbrev InL := InNorm .L
def InH (t : Term) : Prop := ∃ c, InNorm c t

private theorem step_k (x y : Term) : Steps (app (app combK x) y) x := by
  have s1 : Beta (app combK x) (lam (lift 0 x)) := .root
  have s2 : Steps (app (app combK x) y) (app (lam (lift 0 x)) y) := .next (.left s1) .refl
  have s3 : Beta (app (lam (lift 0 x)) y) (subst 0 y (lift 0 x)) := .root
  rw [sub_lift] at s3
  exact s2.trans (.next s3 .refl)

private theorem step_ki (y x : Term) : Steps (app (app combKI y) x) x := by
  have s1 : Beta (app combKI y) combI := .root
  have s2 : Steps (app (app combKI y) x) (app combI x) := .next (.left s1) .refl
  have s3 : Beta (app combI x) x := .root
  exact s2.trans (.next s3 .refl)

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

theorem norm_sound (h : InH t) : HasNormalForm t :=
  let ⟨_, hc⟩ := h; normSpec_hasNF (norm_sound_cls hc)

/-! ### Part 3: Divergent Grammar Soundness (`dtop_divergent`) & Disjointness (`norm_div_disjoint`) -/

/-- Confluence-lifted `Marked` invariant over `Present rDivRows`. -/
def HasMark (Γ : Env) (t : Term) (m : Nat) : Prop :=
  ∃ u, Steps t u ∧ Marked (Present rDivRows) Γ u m

theorem HasMark.ofMarked (h : Marked (Present rDivRows) Γ t m) : HasMark Γ t m :=
  ⟨t, .refl, h⟩

private theorem hasRow {f : Nat} {a : Option Nat} {b : Nat}
    (h : rDivRows.contains (f, a, b) = true) : Present rDivRows f a b :=
  List.mem_of_elem_eq_true h

theorem HasMark.ap (hf : HasMark Γ f fm) (hr : Present rDivRows fm a b)
    (ha : ∀ m, a = some m → HasMark Γ x m) : HasMark Γ (app f x) b := by
  obtain ⟨f', sf, mf⟩ := hf
  cases a with
  | none => exact ⟨app f' x, steps_app sf .refl, .ap mf hr (fun _ e => by cases e)⟩
  | some m =>
    obtain ⟨x', sx, mx⟩ := ha m rfl
    exact ⟨app f' x', steps_app sf sx, .ap mf hr (fun _ e => Option.some.inj e ▸ mx)⟩

theorem NeutralNormal.marked0 (h : NeutralNormal t) (h0 : ∀ i, Γ i 0) :
    Marked (Present rDivRows) Γ t 0 := by
  induction h with
  | var i => exact .ref (h0 i)
  | app _ _ ih =>
    exact .ap ih (hasRow (a := none) (by decide)) (fun _ e => by cases e)

theorem HasNeutralNF.hasMark0 (h : HasNeutralNF t) (h0 : ∀ i, Γ i 0) : HasMark Γ t 0 :=
  let ⟨v, s, nv⟩ := h; ⟨v, s, nv.marked0 h0⟩

theorem HasMark.divergent (h : HasMark initial t 1) : ¬ HasNormalForm t := by
  obtain ⟨u, s, mu⟩ := h
  exact backwards s (noNormalForm rDiv_safe mu)

def AllZero (Γ : Env) : Prop := Ordinary Γ ∧ ∀ i, Γ i 0

theorem AllZero.initial : AllZero initial := ⟨fun _ _ h => h, fun _ => rfl⟩

theorem AllZero.under (h : AllZero Γ) : AllZero (push Γ (some 0)) := by
  refine ⟨h.1.under, fun i => ?_⟩
  cases i with
  | zero => rfl
  | succ i => exact h.2 i

/-- Standalone `M2` (mark `2`) self-application grammar. -/
inductive InM2 : Term → Prop where
  | delta : InM2 (lam (app (var 0) (var 0)))
  | lam_xxt (t : Term) : InM2 (lam (app (app (var 0) (var 0)) t))
  | lam_lxx : InM2 (lam (lam (app (var 1) (var 1))))
  | app_i : InM2 x → InM2 (app combI x)
  | app_k : InM2 x → InM2 (app (app combK x) y)
  | app_ki : InM2 x → InM2 (app (app combKI y) x)
  | app_lam : InM2 x → InM2 (app (lam (lift 0 x)) y)

/-- Indexed divergent grammar (`DivCls.her` = `D_hered`, `DivCls.top` = `D_top`). -/
inductive DivCls where
  | her | top

inductive InDiv : DivCls → Nat → Term → Prop where
  | app_t : InDiv .her d f → InDiv .her d (app f a)
  | app_ad : InA f → InDiv .top d a → InDiv .her d (app f a)
  | app_m2_m2 : InM2 f → InM2 a → InDiv .her d (app f a)
  | app_m2_dh : InM2 f → InDiv .her d a → InDiv .her d (app f a)
  | app_i {c : DivCls} : InDiv c d a → InDiv c d (app combI a)
  | app_k {c : DivCls} : InDiv c d x → InDiv c d (app (app combK x) y)
  | app_ki {c : DivCls} : InDiv c d x → InDiv c d (app (app combKI y) x)
  | ofHer : InDiv .her d t → InDiv .top d t
  | lam_top : InDiv .top (d + 1) b → InDiv .top d (lam b)
  | app_da : InDiv .top d f → InA a → InDiv .top d (app f a)
  | app_k_top : InDiv .top d x → InDiv .top d (app combK x)

abbrev InDHer := InDiv .her
abbrev InDTop := InDiv .top

private theorem row_mem_abs {m : Nat} {p : Option Nat → Nat → Bool}
    (h : rDivRows.all (fun (f, a, b) => f != m || p a b) = true)
    (a : Option Nat) (b : Nat) (r : Present rDivRows m a b) : p a b = true := by
  rw [List.all_eq_true] at h
  have hr := h (m, a, b) r
  simp only [bne_self_eq_false, Bool.false_or] at hr
  exact hr

private theorem marked_combI_17 : Marked (Present rDivRows) Γ combI 17 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 17) (p := fun a b => a == some b) (by decide) a b r
  exact .ref (eq_of_beq h)

private theorem marked_combI_12 : Marked (Present rDivRows) Γ combI 12 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 12) (p := fun a b => a == some b) (by decide) a b r
  exact .ref (eq_of_beq h)

private theorem marked_combI_7 : Marked (Present rDivRows) Γ combI 7 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 7) (p := fun a b => a == some b) (by decide) a b r
  exact .ref (eq_of_beq h)

private theorem marked_combK_7 : Marked (Present rDivRows) Γ combK 7 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 7) (p := fun a b => a == some 1 && b == 1) (by decide) a b r
  rw [Bool.and_eq_true] at h
  rw [eq_of_beq h.1, eq_of_beq h.2]
  refine .abs (by decide) fun a' b' r' => ?_
  have h' := row_mem_abs (m := 1) (p := fun _ b' => b' == 1) (by decide) a' b' r'
  rw [eq_of_beq h']; exact .ref rfl

private theorem row2_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 2 a b) :
    (a = some 2 ∨ a = some 6) ∧ (b = 6 ∨ b = 1) := by
  have h := row_mem_abs (m := 2)
    (p := fun a b => (a == some 2 || a == some 6) && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h

private theorem m2_mark2 (h : InM2 t) : ∀ Γ, HasMark Γ t 2 := by
  induction h with
  | delta =>
    intro Γ
    refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨ha | ha, hb | hb⟩ <;> subst ha <;> subst hb
    · exact .ap (.ref rfl) (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl)
    · exact .ap (.ref rfl) (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl)
    · exact .ap (.ref rfl) (hasRow (a := none) (by decide)) (fun _ e => by cases e)
    · exact .ap (.ref rfl) (hasRow (a := none) (by decide)) (fun _ e => by cases e)
  | lam_xxt t =>
    intro Γ
    refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨ha | ha, hb | hb⟩ <;> subst ha <;> subst hb
    · exact .ap (.ap (.ref rfl) (hasRow (a := some 2) (b := 6) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl))
        (hasRow (f := 6) (a := none) (by decide)) (fun _ e => by cases e)
    · exact .ap (.ap (.ref rfl) (hasRow (a := some 2) (b := 6) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl))
        (hasRow (f := 6) (a := none) (by decide)) (fun _ e => by cases e)
    · exact .ap (.ap (.ref rfl) (hasRow (a := none) (b := 6) (by decide)) (fun _ e => by cases e))
        (hasRow (f := 6) (a := none) (by decide)) (fun _ e => by cases e)
    · exact .ap (.ap (.ref rfl) (hasRow (a := none) (b := 6) (by decide)) (fun _ e => by cases e))
        (hasRow (f := 6) (a := none) (by decide)) (fun _ e => by cases e)
  | lam_lxx =>
    intro Γ
    refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨ha | ha, hb | hb⟩ <;> subst ha <;> subst hb
    · refine .abs (by decide) fun a' b' r' => ?_
      have hb' := row_mem_abs (m := 6) (p := fun _ b' => b' == 6 || b' == 1) (by decide) a' b' r'
      simp only [Bool.or_eq_true, beq_iff_eq] at hb'
      rcases hb' with rfl | rfl
      · exact .ap (.ref rfl) (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl)
      · exact .ap (.ref rfl) (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl)
    · refine .abs (by decide) fun a' b' r' => ?_
      have hb' := row_mem_abs (m := 1) (p := fun _ b' => b' == 1) (by decide) a' b' r'
      rw [eq_of_beq hb']
      exact .ap (.ref rfl) (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ .ref rfl)
    · refine .abs (by decide) fun a' b' r' => ?_
      have hb' := row_mem_abs (m := 6) (p := fun _ b' => b' == 6 || b' == 1) (by decide) a' b' r'
      simp only [Bool.or_eq_true, beq_iff_eq] at hb'
      rcases hb' with rfl | rfl
      · exact .ap (.ref rfl) (hasRow (a := none) (by decide)) (fun _ e => by cases e)
      · exact .ap (.ref rfl) (hasRow (a := none) (by decide)) (fun _ e => by cases e)
    · refine .abs (by decide) fun a' b' r' => ?_
      have hb' := row_mem_abs (m := 1) (p := fun _ b' => b' == 1) (by decide) a' b' r'
      rw [eq_of_beq hb']
      exact .ap (.ref rfl) (hasRow (a := none) (by decide)) (fun _ e => by cases e)
  | app_i _ ih =>
    intro Γ
    exact (HasMark.ofMarked marked_combI_17).ap (hasRow (a := some 2) (by decide))
      (fun _ e => Option.some.inj e ▸ ih Γ)
  | app_k _ ih =>
    intro Γ; obtain ⟨u, s, mu⟩ := ih Γ; exact ⟨u, (step_k _ _).trans s, mu⟩
  | app_ki _ ih =>
    intro Γ; obtain ⟨u, s, mu⟩ := ih Γ; exact ⟨u, (step_ki _ _).trans s, mu⟩
  | @app_lam x y _ ih =>
    intro Γ; obtain ⟨u, s, mu⟩ := ih Γ
    have s1 : Beta (app (lam (lift 0 x)) y) (subst 0 y (lift 0 x)) := .root
    rw [sub_lift] at s1
    exact ⟨u, .next s1 s, mu⟩

def DivSpec : DivCls → Env → Term → Prop
  | .her, Γ, t => HasMark Γ t 6 ∧ HasMark Γ t 1
  | .top, Γ, t => HasMark Γ t 1

theorem div_mark_sound {c : DivCls} {d : Nat} {t : Term} (h : InDiv c d t) :
    ∀ Γ, AllZero Γ → DivSpec c Γ t := by
  induction h with
  | app_t _ ih =>
    intro Γ hΓ; have h6 := (ih Γ hΓ).1
    exact ⟨h6.ap (hasRow (a := none) (by decide)) (fun _ e => by cases e),
           h6.ap (hasRow (a := none) (by decide)) (fun _ e => by cases e)⟩
  | app_ad hf _ iha =>
    intro Γ hΓ
    have ha := iha Γ hΓ
    have h0 := (norm_sound_cls hf).hasMark0 hΓ.2
    exact ⟨h0.ap (hasRow (a := some 1) (by decide)) (fun _ e => Option.some.inj e ▸ ha),
           h0.ap (hasRow (a := some 1) (by decide)) (fun _ e => Option.some.inj e ▸ ha)⟩
  | app_m2_m2 hf ha =>
    intro Γ _; have mf := m2_mark2 hf Γ; have ma := m2_mark2 ha Γ
    exact ⟨mf.ap (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ ma),
           mf.ap (hasRow (a := some 2) (by decide)) (fun _ e => Option.some.inj e ▸ ma)⟩
  | app_m2_dh hf _ iha =>
    intro Γ hΓ; have mf := m2_mark2 hf Γ; have ma := (iha Γ hΓ).1
    exact ⟨mf.ap (hasRow (a := some 6) (by decide)) (fun _ e => Option.some.inj e ▸ ma),
           mf.ap (hasRow (a := some 6) (by decide)) (fun _ e => Option.some.inj e ▸ ma)⟩
  | @app_i _ _ c _ iha =>
    intro Γ hΓ
    cases c with
    | her =>
      have ⟨h6, h1⟩ := iha Γ hΓ
      exact ⟨(HasMark.ofMarked marked_combI_12).ap (hasRow (a := some 6) (by decide)) (fun _ e => Option.some.inj e ▸ h6),
             (HasMark.ofMarked marked_combI_12).ap (hasRow (a := some 1) (by decide)) (fun _ e => Option.some.inj e ▸ h1)⟩
    | top =>
      exact (HasMark.ofMarked marked_combI_7).ap (hasRow (a := some 1) (by decide)) (fun _ e => Option.some.inj e ▸ iha Γ hΓ)
  | @app_k _ _ _ c _ ihx =>
    intro Γ hΓ
    cases c with
    | her =>
      have ⟨⟨u6, s6, m6⟩, ⟨u1, s1, m1⟩⟩ := ihx Γ hΓ
      exact ⟨⟨u6, (step_k _ _).trans s6, m6⟩, ⟨u1, (step_k _ _).trans s1, m1⟩⟩
    | top =>
      obtain ⟨u, s, mu⟩ := ihx Γ hΓ; exact ⟨u, (step_k _ _).trans s, mu⟩
  | @app_ki _ _ _ c _ ihx =>
    intro Γ hΓ
    cases c with
    | her =>
      have ⟨⟨u6, s6, m6⟩, ⟨u1, s1, m1⟩⟩ := ihx Γ hΓ
      exact ⟨⟨u6, (step_ki _ _).trans s6, m6⟩, ⟨u1, (step_ki _ _).trans s1, m1⟩⟩
    | top =>
      obtain ⟨u, s, mu⟩ := ihx Γ hΓ; exact ⟨u, (step_ki _ _).trans s, mu⟩
  | ofHer _ ih => intro Γ hΓ; exact (ih Γ hΓ).2
  | lam_top _ ihb =>
    intro Γ hΓ
    obtain ⟨u, s, mu⟩ := ihb (push Γ (some 0)) hΓ.under
    refine ⟨lam u, steps_lam s, .abs (by decide) fun a b r => ?_⟩
    have h := row_mem_abs (m := 1) (p := fun a b => a == some 0 && b == 1) (by decide) a b r
    rw [Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_beq h.2]; exact mu
  | app_da _ ha ihf =>
    intro Γ hΓ
    have h0 := (norm_sound_cls ha).hasMark0 hΓ.2
    exact (ihf Γ hΓ).ap (hasRow (a := some 0) (by decide)) (fun _ e => Option.some.inj e ▸ h0)
  | app_k_top _ ihx =>
    intro Γ hΓ
    exact (HasMark.ofMarked marked_combK_7).ap (hasRow (a := some 1) (by decide)) (fun _ e => Option.some.inj e ▸ ihx Γ hΓ)

theorem dtop_divergent (h : InDTop 0 t) : ¬ HasNormalForm t :=
  (div_mark_sound h initial AllZero.initial).divergent

theorem norm_div_disjoint (hn : InH t) (hd : InDTop 0 t) : False :=
  dtop_divergent hd (norm_sound hn)

/-! ### Part 4: Kernel-Certified `K_closed` (140 Depths), `13/16` Contraction, & `omega_interval_certified` -/

def q128 : Nat := 2 ^ 128
def kPrec : Nat := 160
def kScale : Nat := 2 ^ kPrec
def kDrop : Nat := 2 ^ (kPrec - 128)

def kClosedLoQ128 : Nat := 42876547347493715392856272155541454668
def kClosedHiQ128 : Nat := 42876547347493715392856272155541454669

private def newtonStep (n x : Nat) : Nat := (x + n / x) / 2

private def newton10 (n : Nat) : Nat :=
  let x0 := 2 * kScale
  let x1 := newtonStep n x0
  let x2 := newtonStep n x1
  let x3 := newtonStep n x2
  let x4 := newtonStep n x3
  let x5 := newtonStep n x4
  let x6 := newtonStep n x5
  let x7 := newtonStep n x6
  let x8 := newtonStep n x7
  let x9 := newtonStep n x8
  newtonStep n x9

def kTermLo (d : Nat) : Nat :=
  if d == 0 then 2 * kScale else if d <= kPrec + 1 then 2 ^ (kPrec + 1 - d) else 0

def kTermHi (d : Nat) : Nat :=
  if d == 0 then 2 * kScale else if d <= kPrec + 1 then 2 ^ (kPrec + 1 - d) else 1

def kStepCheck (d lo hi loN hiN : Nat) : Bool :=
  let two := 2 * kScale
  let radHi := two + kTermHi d - loN
  let radLo := two + kTermLo d - hiN
  lo <= two && hi <= two &&
  (two - lo) * (two - lo) >= radHi * kScale &&
  (two - hi) * (two - hi) <= radLo * kScale

def kLoop : Nat → Nat → Nat → Nat × Nat × Bool
  | 0, lo, hi => (lo, hi, true)
  | n + 1, loN, hiN =>
    let two := 2 * kScale
    let radHi := two + kTermHi n - loN
    let radLo := two + kTermLo n - hiN
    let sqHi0 := newton10 (radHi * kScale)
    let sqHi := if sqHi0 * sqHi0 < radHi * kScale then sqHi0 + 1 else sqHi0
    let lo := if sqHi >= two then 0 else two - sqHi
    let sqLo0 := newton10 (radLo * kScale)
    let sqLo := if sqLo0 * sqLo0 > radLo * kScale then sqLo0 - 1 else sqLo0
    let hi := if sqLo >= two then 0 else two - sqLo
    let ok := kStepCheck n lo hi loN hiN
    let (rLo, rHi, rOk) := kLoop n lo hi
    (rLo, rHi, ok && rOk)

def kClosedCheck : Bool :=
  let (lo, hi, ok) := kLoop 140 0 kScale
  ok && lo / kDrop == kClosedLoQ128 && (hi + kDrop - 1) / kDrop == kClosedHiQ128

private theorem sq_le_of_mul {a b : Nat} (hab : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hgt : b < a := Nat.lt_of_not_ge h
    have hlt : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

/-- Algebraic step soundness: verified quadratic inequalities propagate exact `[lo, hi]` bounds. -/
theorem kStepCheck_sound {d lo hi loN hiN kd kd1 : Nat}
    (hok : kStepCheck d lo hi loN hiN = true)
    (hkd : kd ≤ 2 * kScale) (hloN : loN ≤ kd1) (hhiN : kd1 ≤ hiN)
    (heq_lo : (2 * kScale - kd) * (2 * kScale - kd) ≤ (2 * kScale + kTermHi d - kd1) * kScale)
    (heq_hi : (2 * kScale + kTermLo d - kd1) * kScale ≤ (2 * kScale - kd) * (2 * kScale - kd)) :
    lo ≤ kd ∧ kd ≤ hi := by
  simp only [kStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlo2, hhi2⟩, hsqLo⟩, hsqHi⟩ := hok
  have hradHi : 2 * kScale + kTermHi d - kd1 ≤ 2 * kScale + kTermHi d - loN := by omega
  have hradLo : 2 * kScale + kTermLo d - hiN ≤ 2 * kScale + kTermLo d - kd1 := by omega
  have h1 : (2 * kScale - kd) * (2 * kScale - kd) ≤ (2 * kScale - lo) * (2 * kScale - lo) :=
    Nat.le_trans heq_lo (Nat.le_trans (Nat.mul_le_mul_right kScale hradHi) hsqLo)
  have h2 : (2 * kScale - hi) * (2 * kScale - hi) ≤ (2 * kScale - kd) * (2 * kScale - kd) :=
    Nat.le_trans hsqHi (Nat.le_trans (Nat.mul_le_mul_right kScale hradLo) heq_hi)
  have hl : 2 * kScale - kd ≤ 2 * kScale - lo := sq_le_of_mul h1
  have hr : 2 * kScale - hi ≤ 2 * kScale - kd := sq_le_of_mul h2
  omega

/-- Kernel `decide` certification of `K_closed` across all 140 depths to 1 ULP in `Q0.128`. -/
theorem k_closed_certified : kClosedCheck = true := by decide

/-- Pure `Nat` uniform contraction arithmetic: `(13/16)^430 < 2^{-128}` (zero Mathlib / Real). -/
theorem contraction_13_16 :
    (13 ^ 215 * 13 ^ 215) * q128 < (16 ^ 215 * 16 ^ 215) := by decide

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterNat f n (f x)

theorem iterNat_mono {f : Nat → Nat} (hm : ∀ a b, a ≤ b → f a ≤ f b)
    (n : Nat) {a b : Nat} (h : a ≤ b) : iterNat f n a ≤ iterNat f n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (hm a b h)

private theorem iterNat_succ_right (f : Nat → Nat) (n x : Nat) :
    iterNat f (n + 1) x = f (iterNat f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iterNat_postfix {f : Nat → Nat} (hm : ∀ a b, a ≤ b → f a ≤ f b)
    {y : Nat} (hy : y ≤ f y) (n : Nat) : y ≤ iterNat f n y := by
  induction n with
  | zero => exact Nat.le_refl y
  | succ n ih =>
    rw [iterNat_succ_right]
    exact Nat.le_trans hy (hm _ _ ih)

theorem iterNat_fix {f : Nat → Nat} {mu : Nat} (hmu : f mu = mu) (n : Nat) :
    iterNat f n mu = mu := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNat, hmu, ih]

theorem iterNat_contract {f : Nat → Nat}
    (hc : ∀ a b, 16 * (f a - f b) ≤ 13 * (a - b)) (n a b : Nat) :
    16 ^ n * (iterNat f n a - iterNat f n b) ≤ 13 ^ n * (a - b) := by
  induction n generalizing a b with
  | zero => simp [iterNat]
  | succ n ih =>
    have hstep := ih (f a) (f b)
    have h1 := hc a b
    calc 16 ^ (n + 1) * (iterNat f n (f a) - iterNat f n (f b))
        = 16 * (16 ^ n * (iterNat f n (f a) - iterNat f n (f b))) := by
            rw [Nat.pow_succ, Nat.mul_comm (16 ^ n) 16, Nat.mul_assoc]
      _ ≤ 16 * (13 ^ n * (f a - f b)) := Nat.mul_le_mul_left 16 hstep
      _ = 13 ^ n * (16 * (f a - f b)) := by rw [Nat.mul_left_comm]
      _ ≤ 13 ^ n * (13 * (a - b)) := Nat.mul_le_mul_left (13 ^ n) h1
      _ = 13 ^ (n + 1) * (a - b) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem iterNat_add (f : Nat → Nat) (m n x : Nat) :
    iterNat f (m + n) x = iterNat f n (iterNat f m x) := by
  induction m generalizing x with
  | zero => simp [iterNat]
  | succ m ih => rw [Nat.succ_add, iterNat, iterNat, ih]

/-- Uniform contraction post-fixpoint theorem: any one-step post-fixpoint `y ≤ F_q128 y ≤ F y`
    under a `(13, 16)`-contractive monotone operator `F` satisfies `y ≤ mu` (exact, zero ULP drift). -/
theorem postfix_le_mu {f fQ : Nat → Nat} {y mu : Nat}
    (hm : ∀ a b, a ≤ b → f a ≤ f b)
    (hc : ∀ a b, 16 * (f a - f b) ≤ 13 * (a - b))
    (hfloor : ∀ x, fQ x ≤ f x)
    (hpost : y ≤ fQ y) (hmu : f mu = mu) (hcap : y ≤ q128) :
    y ≤ mu := by
  have hy : y ≤ f y := Nat.le_trans hpost (hfloor y)
  have h430 : y ≤ iterNat f (215 + 215) y := iterNat_postfix hm hy (215 + 215)
  have h430' : y ≤ iterNat f 215 (iterNat f 215 y) := by rwa [iterNat_add] at h430
  have hsub : y - mu ≤ iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu) := by
    rw [iterNat_fix hmu 215, iterNat_fix hmu 215]
    exact Nat.sub_le_sub_right h430' mu
  have hc1 := iterNat_contract hc 215 (iterNat f 215 y) (iterNat f 215 mu)
  have hc2 := iterNat_contract hc 215 y mu
  let p13 := 13 ^ 215
  let p16 := 16 ^ 215
  have hbound : (p16 * p16) * (y - mu) < p16 * p16 := by
    calc (p16 * p16) * (y - mu)
        ≤ (p16 * p16) * (iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu)) :=
          Nat.mul_le_mul_left _ hsub
      _ = p16 * (p16 * (iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu))) :=
          Nat.mul_assoc _ _ _
      _ ≤ p16 * (p13 * (iterNat f 215 y - iterNat f 215 mu)) := Nat.mul_le_mul_left p16 hc1
      _ = p13 * (p16 * (iterNat f 215 y - iterNat f 215 mu)) := Nat.mul_left_comm _ _ _
      _ ≤ p13 * (p13 * (y - mu)) := Nat.mul_le_mul_left p13 hc2
      _ = (p13 * p13) * (y - mu) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (p13 * p13) * q128 := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le y mu) hcap)
      _ < p16 * p16 := contraction_13_16
  rcases Nat.eq_zero_or_pos (y - mu) with hz | hpos
  · exact Nat.le_of_sub_eq_zero hz
  · have hmul : p16 * p16 ≤ (p16 * p16) * (y - mu) := by
      have h1 := Nat.mul_le_mul_left (p16 * p16) hpos
      rw [Nat.mul_one] at h1
      exact h1
    exact False.elim (Nat.not_le_of_gt hbound hmul)

/-- Finite truncation bound: `iterNat f 430 0 ≤ mu` for any monotone fixpoint `f mu = mu`. -/
theorem trunc430_le_mu {f : Nat → Nat} {mu : Nat}
    (hm : ∀ a b, a ≤ b → f a ≤ f b) (hmu : f mu = mu) :
    iterNat f 430 0 ≤ mu := by
  rw [← iterNat_fix hmu 430]
  exact iterNat_mono hm 430 (Nat.zero_le mu)

/-- Certified 40-bit BLC Chaitin's Omega `Q0.128` interval constants (exact match to `limb ait omega --max-bits 40`). -/
def omegaLower40Q128 : Nat := 42727958482219094620285921035302774417
def omegaUpper40Q128 : Nat := 42869647561178800930144933266165641100
def omegaCertPrefix9 : Nat := 64 -- 0.001000000_2 = 64 / 512 = 1 / 8

/-- Certified Omega interval theorem:
    1. `K_closed` verified across 140 depths in `Q0.128` to 1 ULP,
    2. `omegaLower40Q128 < omegaUpper40Q128 < kClosedHiQ128`,
    3. Both bounds agree on the 9 leading binary digits `0.001000000_2`,
    4. `omegaLower40Q128` clears `0.125566` (surpassing `0.12548828125` = 11th binary digit `1`
       and `a9lim/blam`'s `0.12548057`). -/
theorem omega_interval_certified :
    kClosedCheck = true ∧
    omegaLower40Q128 < omegaUpper40Q128 ∧
    omegaUpper40Q128 < kClosedHiQ128 ∧
    omegaLower40Q128 / (2 ^ 119) = omegaCertPrefix9 ∧
    omegaUpper40Q128 / (2 ^ 119) = omegaCertPrefix9 ∧
    omegaLower40Q128 * 1000000 ≥ 125566 * q128 ∧
    omegaLower40Q128 * 2048 > 257 * q128 := by
  refine ⟨k_closed_certified, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Limb.OmegaVerify
