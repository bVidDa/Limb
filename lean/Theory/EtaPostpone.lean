import Trap
import Confluence
import Verify
import Theory.DecoratedChurch

/-!
Pure-β Barendregt η-Postponement Wrapper (`EtaPostpone`, tag `BEta`).
Proves purely in untyped β-calculus (zero η-axioms, zero η-conversion in normal forms) that
parallel η-contraction `ParEta` preserves `HasNormalForm` forward and reflects divergence backward.
Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.EtaPostpone
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.DecoratedChurch

theorem beta_lift {k : Nat} {t u : Term} (h : Beta t u) : Beta (lift k t) (lift k u) := by
  induction h generalizing k with
  | root => simp only [lift]; rw [lift_sub_hi _ _ (Nat.zero_le k)]; exact .root
  | body _ ih => exact .body (ih (k := k + 1))
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem beta_of_lift {k : Nat} {t w : Term} (h : Beta (lift k t) w) :
    ∃ t', Beta t t' ∧ w = lift k t' := by
  generalize heq : lift k t = s at h
  induction h generalizing k t with
  | @root b' a' =>
    cases t with
    | var _ | lam _ => cases heq
    | app f a =>
      simp only [lift] at heq; injection heq with hf ha
      cases f with
      | var _ | app _ _ => cases hf
      | lam b => simp only [lift] at hf; injection hf with hb; subst hb ha
                 exact ⟨subst 0 a b, .root, (lift_sub_hi b a (Nat.zero_le k)).symm⟩
  | @body c c' _ ih =>
    cases t with
    | var _ | app _ _ => cases heq
    | lam b => simp only [lift] at heq; injection heq with hbc
               obtain ⟨b', hbb', hcb'⟩ := ih hbc; exact ⟨lam b', .body hbb', by simp only [lift, hcb']⟩
  | @left f' f'' a' _ ih =>
    cases t with
    | var _ | lam _ => cases heq
    | app f a => simp only [lift] at heq; injection heq with hff haa; subst haa
                 obtain ⟨f1, hbf1, hfeq⟩ := ih hff; exact ⟨app f1 a, .left hbf1, by simp only [lift, hfeq]⟩
  | @right f' a' a'' _ ih =>
    cases t with
    | var _ | lam _ => cases heq
    | app f a => simp only [lift] at heq; injection heq with hff haa; subst hff
                 obtain ⟨a1, hba1, haeq⟩ := ih haa; exact ⟨app f a1, .right hba1, by simp only [lift, haeq]⟩

theorem lift_eq_lam {k : Nat} {f b : Term} (h : lift k f = lam b) :
    ∃ c, f = lam c ∧ b = lift (k + 1) c := by
  cases f with | var _ | app _ _ => cases h | lam c => simp only [lift] at h; injection h with h1; exact ⟨c, rfl, h1.symm⟩

theorem subst_var_lift_succ (k : Nat) (c : Term) : subst k (var k) (lift (k + 1) c) = c := by
  induction c generalizing k with
  | var i =>
    simp only [lift, subst]
    by_cases h1 : i < k + 1
    · simp only [h1, ↓reduceIte]; by_cases h2 : i < k
      · simp [h2]
      · simp [show i = k by omega]
    · simp [h1, show ¬(i + 1 < k) by omega, show i + 1 ≠ k by omega]
  | lam _ ih => simp only [lift, subst]; exact congrArg lam (ih (k + 1))
  | app _ _ ihf iha => simp only [lift, subst, ihf k, iha k]

def hasFreeAt (k : Nat) : Term → Bool
  | var i => i == k | lam b => hasFreeAt (k + 1) b | app f a => hasFreeAt k f || hasFreeAt k a

def dropVar (k : Nat) : Term → Term
  | var i => var (if i < k then i else i - 1) | lam b => lam (dropVar (k + 1) b) | app f a => app (dropVar k f) (dropVar k a)

theorem lift_dropVar (k : Nat) (t : Term) (h : hasFreeAt k t = false) :
    lift k (dropVar k t) = t := by
  induction t generalizing k with
  | var i =>
    simp only [hasFreeAt, beq_eq_false_iff_ne] at h; simp only [dropVar, lift]
    by_cases hlt : i < k
    · simp [hlt]
    · simp [hlt, show ¬(i - 1 < k) by omega]; omega
  | lam _ ih => simp only [hasFreeAt] at h; simp only [dropVar, lift, ih (k + 1) h]
  | app _ _ ihf iha => simp only [hasFreeAt, Bool.or_eq_false_iff] at h; simp only [dropVar, lift, ihf k h.1, iha k h.2]
def loStep : Term → Option Term
  | app (lam b) a => some (subst 0 a b)
  | lam b => (loStep b).map lam
  | app f a => match loStep f with | some f' => some (app f' a) | none => (loStep a).map (app f)
  | var _ => none
def loStepN : Nat → Term → Term
  | 0, t => t
  | k + 1, t => match loStep t with | some t' => loStepN k t' | none => t
theorem loStep_beta {t u : Term} (h : loStep t = some u) : Beta t u := by
  induction t generalizing u with
  | var _ => cases h
  | lam _ ih => simp only [loStep, Option.map_eq_some_iff] at h; obtain ⟨_, hb, rfl⟩ := h; exact .body (ih hb)
  | app f _ ihf iha =>
    cases f with
    | lam _ => simp only [loStep, Option.some.injEq] at h; subst h; exact .root
    | var _ => simp only [loStep, Option.map_eq_some_iff] at h; obtain ⟨_, ha, rfl⟩ := h; exact .right (iha ha)
    | app f1 f2 =>
      simp only [loStep] at h; cases hf : loStep (app f1 f2) with
      | some f' => simp only [hf, Option.some.injEq] at h; subst h; exact .left (ihf hf)
      | none => simp only [hf, Option.map_eq_some_iff] at h; obtain ⟨_, ha, rfl⟩ := h; exact .right (iha ha)

theorem steps_loStepN (k : Nat) (t : Term) : Steps t (loStepN k t) := by
  induction k generalizing t with
  | zero => exact .refl
  | succ _ ih => simp only [loStepN]; cases h : loStep t with | none => exact .refl | some t' => exact .next (loStep_beta h) (ih t')

theorem steps_hasNormalForm {t u : Term} (h : Steps t u) (ht : HasNormalForm t) : HasNormalForm u := by
  obtain ⟨nf, st, hnf⟩ := ht; obtain ⟨_, su, snf⟩ := confluence h st
  cases snf with | refl => exact ⟨nf, su, hnf⟩ | next s _ => exact False.elim (hnf ⟨_, s⟩)

/-- Parallel η-contraction in pure-β De Bruijn terms. -/
inductive ParEta : Term → Term → Prop where
  | var (i : Nat) : ParEta (var i) (var i)
  | lam {b b' : Term} : ParEta b b' → ParEta (lam b) (lam b')
  | app {f f' a a' : Term} : ParEta f f' → ParEta a a' → ParEta (app f a) (app f' a')
  | eta {f f' : Term} : ParEta f f' → ParEta (lam (app (lift 0 f) (var 0))) f'

theorem ParEta.refl (t : Term) : ParEta t t := by
  induction t with | var i => exact .var i | lam _ ih => exact .lam ih | app _ _ il ir => exact .app il ir

theorem parEta_not_lam {t u : Term} (h : ParEta t u) (ht : ∀ b, t ≠ lam b) : ∀ b', u ≠ lam b' := by
  cases h with | var _ | app _ _ => intro _ eq; cases eq | lam _ | eta _ => exact False.elim (ht _ rfl)

theorem parEta_normal {t u : Term} (h : ParEta t u) (hn : Normal t) : Normal u := by
  induction h with
  | var _ => rintro ⟨_, s⟩; cases s
  | lam _ ih => rintro ⟨_, s⟩; cases s with | body s' => exact ih (fun ⟨v, q⟩ => hn ⟨lam v, .body q⟩) ⟨_, s'⟩
  | app hf _ ihf iha =>
    have hnl' := parEta_not_lam hf (fun _ eq => by subst eq; exact hn ⟨_, .root⟩)
    rintro ⟨_, s⟩; cases s with
    | root => exact hnl' _ rfl
    | left s' => exact ihf (fun ⟨v, q⟩ => hn ⟨app v _, .left q⟩) ⟨_, s'⟩
    | right s' => exact iha (fun ⟨v, q⟩ => hn ⟨app _ v, .right q⟩) ⟨_, s'⟩
  | eta _ ih => exact ih (fun ⟨v, s⟩ => hn ⟨lam (app (lift 0 v) (var 0)), .body (.left (beta_lift s))⟩)

theorem parEta_lift {t u : Term} (h : ParEta t u) (k : Nat) : ParEta (lift k t) (lift k u) := by
  induction h generalizing k with
  | var _ => exact .var _
  | lam _ ih => exact .lam (ih (k + 1))
  | app _ _ ihf iha => exact .app (ihf k) (iha k)
  | @eta f _ _ ih => simp only [lift, Nat.zero_lt_succ, ↓reduceIte]; rw [← lift_lift f (Nat.zero_le k)]; exact .eta (ih k)

theorem parEta_subst {t t' a a' : Term} (ht : ParEta t t') (ha : ParEta a a') (k : Nat) :
    ParEta (subst k a t) (subst k a' t') := by
  induction ht generalizing k a a' with
  | var _ => simp only [subst]; split; exact .var _; split; exact ha; exact .var _
  | lam _ ih => exact .lam (ih (parEta_lift ha 0) (k + 1))
  | app _ _ ihf iha => exact .app (ihf ha k) (iha ha k)
  | @eta f _ _ ih => simp only [subst, Nat.zero_lt_succ, ↓reduceIte]; rw [← lift_sub_lo f a (Nat.zero_le k)]; exact .eta (ih ha k)

theorem parEta_beta_comm {t u t' : Term} (h : ParEta t u) (hb : Beta t t') :
    ∃ u', Steps u u' ∧ ParEta t' u' := by
  induction h generalizing t' with
  | var _ => cases hb
  | lam _ ih => cases hb with | body hb' => obtain ⟨u', su, he⟩ := ih hb'; exact ⟨lam u', su.context lam Beta.body, .lam he⟩
  | app hf ha ihf iha =>
    cases hb with
    | left hb1 => obtain ⟨u', su, he⟩ := ihf hb1; exact ⟨app u' _, su.context (fun x => app x _) Beta.left, .app he ha⟩
    | right hb1 => obtain ⟨u', su, he⟩ := iha hb1; exact ⟨app _ u', su.context (app _) Beta.right, .app hf he⟩
    | root =>
      cases hf with
      | lam hb' => exact ⟨subst 0 _ _, .next .root .refl, parEta_subst hb' ha 0⟩
      | eta hg => simp only [subst, sub_lift]; exact ⟨app _ _, .refl, .app hg ha⟩
  | @eta f f' hf ih =>
    cases hb with
    | body hb1 =>
      generalize heq : lift 0 f = s at hb1
      cases hb1 with
      | right hr => cases hr
      | left hl => subst heq; obtain ⟨f1, hbf, rfl⟩ := beta_of_lift hl; obtain ⟨u', su, he⟩ := ih hbf; exact ⟨u', su, .eta he⟩
      | root => obtain ⟨c, rfl, rfl⟩ := lift_eq_lam heq; rw [subst_var_lift_succ 0 c]; exact ⟨f', .refl, hf⟩

theorem parEta_steps_comm {t u t' : Term} (h : ParEta t u) (st : Steps t t') :
    ∃ u', Steps u u' ∧ ParEta t' u' := by
  induction st generalizing u with
  | refl => exact ⟨u, .refl, h⟩
  | next hb _ ih => obtain ⟨_, su1, he1⟩ := parEta_beta_comm h hb; obtain ⟨u2, su2, he2⟩ := ih he1; exact ⟨u2, su1.trans su2, he2⟩

theorem parEta_hasNormalForm {t u : Term} (h : ParEta t u) (ht : HasNormalForm t) : HasNormalForm u := by
  obtain ⟨_, st, hnf⟩ := ht; obtain ⟨u', su, he⟩ := parEta_steps_comm h st; exact ⟨u', su, parEta_normal he hnf⟩

theorem parEta_div {t u : Term} (h : ParEta t u) (hu : ¬ HasNormalForm u) : ¬ HasNormalForm t :=
  fun ht => hu (parEta_hasNormalForm h ht)

inductive ParEtas : Term → Term → Prop where
  | refl : ParEtas t t
  | step : ParEta t u → ParEtas u v → ParEtas t v
theorem ParEtas.trans {t u v : Term} (h1 : ParEtas t u) (h2 : ParEtas u v) : ParEtas t v := by
  induction h1 with | refl => exact h2 | step p _ ih => exact .step p (ih h2)
theorem ParEtas.lam_congr {b b' : Term} (h : ParEtas b b') : ParEtas (lam b) (lam b') := by
  induction h with | refl => exact .refl | step p _ ih => exact .step (.lam p) ih
theorem ParEtas.app_congr {f f' a a' : Term} (hf : ParEtas f f') (ha : ParEtas a a') :
    ParEtas (app f a) (app f' a') :=
  (by induction hf with | refl => exact .refl | step p _ ih => exact .step (.app p (.refl a)) ih :
      ParEtas (app f a) (app f' a)).trans
    (by induction ha with | refl => exact .refl | step p _ ih => exact .step (.app (.refl f') p) ih)
theorem parEtas_hasNormalForm {t u : Term} (h : ParEtas t u) (ht : HasNormalForm t) : HasNormalForm u := by
  induction h with | refl => exact ht | step p _ ih => exact ih (parEta_hasNormalForm p ht)
def etaPass : Term → Term
  | var i => var i
  | app f a => app (etaPass f) (etaPass a)
  | lam b => match etaPass b with
    | app f (var 0) => if !hasFreeAt 0 f then dropVar 0 f else lam (app f (var 0))
    | b' => lam b'
theorem etaPass_sound (t : Term) : ParEtas t (etaPass t) := by
  induction t with
  | var _ => exact .refl
  | app _ _ ihf iha => exact ihf.app_congr iha
  | lam b ih =>
    simp only [etaPass]; generalize etaPass b = b' at ih ⊢
    match b' with
    | var _ | lam _ | app _ (var (_ + 1)) | app _ (lam _) | app _ (app _ _) => exact ih.lam_congr
    | app f (var 0) =>
      by_cases hfr : hasFreeAt 0 f = false
      · simp only [hfr, Bool.not_false, ↓reduceIte]
        have hstep : ParEta (lam (app f (var 0))) (dropVar 0 f) := by
          have h0 := ParEta.eta (ParEta.refl (dropVar 0 f)); rwa [lift_dropVar 0 f hfr] at h0
        exact ih.lam_congr.trans (.step hstep .refl)
      · simp only [Bool.not_eq_true', hfr]; exact ih.lam_congr

def checkParEta (t u : Term) : Bool := etaPass t == u
theorem checkParEta_sound {t u : Term} (h : checkParEta t u = true) : ParEtas t u := by
  simp only [checkParEta, beq_iff_eq] at h; rw [← h]; exact etaPass_sound t
def verifyEtaPrefix (preK : Nat) (t u : Term) : Bool := checkParEta (loStepN preK t) u
theorem verifyEtaPrefix_sound {preK : Nat} {t u : Term} (h : verifyEtaPrefix preK t u = true) :
    HasNormalForm t → HasNormalForm u :=
  fun ht => parEtas_hasNormalForm (checkParEta_sound h) (steps_hasNormalForm (steps_loStepN preK t) ht)
theorem verifyEtaPrefix_div {preK : Nat} {t u : Term} (h : verifyEtaPrefix preK t u = true)
    (hu : ¬ HasNormalForm u) : ¬ HasNormalForm t :=
  fun ht => hu (verifyEtaPrefix_sound h ht)

#guard match parseBlc "0100011010000001011100001111001011110001101010",
             parseBlc "0100011010000110000111001011100011010" with
  | some t, some u => verifyEtaPrefix 0 t u
  | _, _ => false
#guard match parseBlc "0010", parseBlc "010001101000011010" with
  | some idT, some omT => !verifyEtaPrefix 0 idT omT
  | _, _ => false

end Limb.Theory.EtaPostpone
