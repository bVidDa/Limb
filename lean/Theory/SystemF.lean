import Trap
import Confluence
import Verify
import Theory.SimpleTypes
import Theory.DecoratedChurch

/-!
Pure-beta System F and System F_omega Strong Normalization certifier (`BSF`) via
Girard–Tait Reducibility Candidates (`CR`) over impredicative `Prop` (`CR : Type 0`)
and arbitrary higher kinds `Kind ::= * | k1 → k2` (`SemKind : Kind → Type 0`).
Zero Mathlib, zero `sorry`, zero `partial`, zero warnings, standard Lean axioms only.
Wire format: `BSF <bits> <k> <fuel> <pool> <deriv>`
-/
namespace Limb.Theory.SystemF
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.SimpleTypes

abbrev parseBlc := Limb.Theory.DecoratedChurch.parseBlc

-- 1. Girard–Tait Reducibility Candidates (`CR`) and Higher Kinds (`SemKind`)

structure CR where
  P : Term → Prop
  h1 : ∀ t, P t → SN t
  h2 : ∀ t u, P t → Beta t u → P u
  h3 : ∀ t, Neutral t → (∀ u, Beta t u → P u) → P t

theorem cr1 {A : CR} {t : Term} (h : A.P t) : SN t := A.h1 t h
theorem cr2 {A : CR} {t u : Term} (h : A.P t) (b : Beta t u) : A.P u := A.h2 t u h b
theorem cr3 {A : CR} {t : Term} (hn : Neutral t) (h : ∀ u, Beta t u → A.P u) : A.P t := A.h3 t hn h
theorem cr_var (A : CR) (i : Nat) : A.P (var i) := cr3 trivial fun _ hb => nomatch hb
def crSN : CR := ⟨SN, fun _ h => h, fun _ _ h b => h.inv b, fun t _ h => Acc.intro t h⟩

def crArr (A B : CR) : CR :=
  ⟨fun t => ∀ u, A.P u → B.P (app t u),
    fun t ht => (cr1 (ht (var 0) (cr_var A 0))).of_app_left,
    fun _ _ ht hb u hu => cr2 (ht u hu) (.left hb),
    fun t hneut ht u hu => by
      have hsnU : SN u := cr1 hu
      induction hsnU with | intro u _ ihU =>
        refine cr3 trivial fun w hw => ?_
        cases hw with | root => exact False.elim hneut | left hb => exact ht _ hb u hu | right hb => exact ihU _ hb (cr2 hu hb)⟩

theorem cr_lam {A B : CR} {b : Term} (h : ∀ u, A.P u → B.P (subst 0 u b)) : (crArr A B).P (lam b) := by
  have hsnB : SN b := (cr1 (h (var 0) (cr_var A 0))).of_subst
  suffices ∀ b, SN b → (∀ w, A.P w → B.P (subst 0 w b)) → ∀ u, SN u → A.P u → B.P (app (lam b) u)
    from fun u hu => this b hsnB h u (cr1 hu) hu
  intro b hb; induction hb with | intro b _ ihB =>
    intro hsub u hu; induction hu with | intro u _ ihU =>
      intro hru; refine cr3 trivial fun w hw => ?_
      cases hw with
      | root => exact hsub u hru
      | left hlam => cases hlam with | body hb' => exact ihB _ hb' (fun v hv => cr2 (hsub v hv) (beta_subst_left hb')) u (cr1 hru) hru
      | right hu' => exact ihU _ hu' (cr2 hru hu')

inductive Kind where | star | arr (k1 k2 : Kind) deriving DecidableEq, Repr
def SemKind : Kind → Type | .star => CR | .arr k1 k2 => SemKind k1 → SemKind k2
def defaultSem : (k : Kind) → SemKind k | .star => crSN | .arr _ k2 => fun _ => defaultSem k2

def crAll (k : Kind) (F : SemKind k → CR) : CR :=
  ⟨fun t => ∀ X : SemKind k, (F X).P t, fun _ ht => cr1 (ht (defaultSem k)),
    fun _ _ ht hb X => cr2 (ht X) hb, fun _ hn ht X => cr3 hn fun u hb => ht u hb X⟩

-- 2. System F_omega Type Expressions, Kinding, Substitution, and Semantics

inductive TyExpr where
  | tbase | tvar (i : Nat) | tarr (A B : TyExpr) | tall (k : Kind) (B : TyExpr)
  | tlam (k : Kind) (B : TyExpr) | tapp (F A : TyExpr)
  deriving DecidableEq, Repr

def tyLift (c : Nat) : TyExpr → TyExpr
  | .tbase => .tbase | .tvar i => .tvar (if i < c then i else i + 1)
  | .tarr A B => .tarr (tyLift c A) (tyLift c B) | .tall k B => .tall k (tyLift (c + 1) B)
  | .tlam k B => .tlam k (tyLift (c + 1) B) | .tapp F A => .tapp (tyLift c F) (tyLift c A)

def tySubst (c : Nat) (S : TyExpr) : TyExpr → TyExpr
  | .tbase => .tbase | .tvar i => if i < c then .tvar i else if i == c then S else .tvar (i - 1)
  | .tarr A B => .tarr (tySubst c S A) (tySubst c S B) | .tall k B => .tall k (tySubst (c + 1) (tyLift 0 S) B)
  | .tlam k B => .tlam k (tySubst (c + 1) (tyLift 0 S) B) | .tapp F A => .tapp (tySubst c S F) (tySubst c S A)

def inferKind (Δ : List Kind) : TyExpr → Option Kind
  | .tbase => some .star | .tvar i => Δ[i]?
  | .tarr A B => match inferKind Δ A, inferKind Δ B with | some .star, some .star => some .star | _, _ => none
  | .tall k B => match inferKind (k :: Δ) B with | some .star => some .star | _ => none
  | .tlam k B => (inferKind (k :: Δ) B).map (.arr k)
  | .tapp F A => match inferKind Δ F, inferKind Δ A with
    | some (.arr k1 k2), some k1' => if k1 == k1' then some k2 else none | _, _ => none

private theorem getElem?_append_insert {α : Type} (l1 l2 : List α) (x : α) (i : Nat) :
    (l1 ++ x :: l2)[if i < l1.length then i else i + 1]? = (l1 ++ l2)[i]? := by
  by_cases h : i < l1.length
  · simp [h, List.getElem?_append_left]
  · have hge : l1.length ≤ i := Nat.le_of_not_lt h
    simp only [h, ↓reduceIte, List.getElem?_append_right (Nat.le_succ_of_le hge), List.getElem?_append_right hge]
    have hsub : i + 1 - l1.length = (i - l1.length) + 1 := by omega
    rw [hsub]; rfl

theorem inferKind_lift (Δ1 Δ2 : List Kind) (k0 : Kind) (A : TyExpr) :
    inferKind (Δ1 ++ k0 :: Δ2) (tyLift Δ1.length A) = inferKind (Δ1 ++ Δ2) A := by
  induction A generalizing Δ1 with
  | tbase => rfl
  | tvar i => simp only [tyLift, inferKind]; exact getElem?_append_insert Δ1 Δ2 k0 i
  | tarr _ _ ihA ihB => simp only [tyLift, inferKind, ihA Δ1, ihB Δ1]
  | tall k _ ih => have h := ih (k :: Δ1); simp only [List.cons_append, List.length_cons] at h; simp only [tyLift, inferKind, h]
  | tlam k _ ih => have h := ih (k :: Δ1); simp only [List.cons_append, List.length_cons] at h; simp only [tyLift, inferKind, h]
  | tapp _ _ ihF ihA => simp only [tyLift, inferKind, ihF Δ1, ihA Δ1]

theorem inferKind_subst (Δ1 Δ2 : List Kind) (k0 : Kind) (S A : TyExpr)
    (hS : inferKind (Δ1 ++ Δ2) S = some k0) :
    inferKind (Δ1 ++ Δ2) (tySubst Δ1.length S A) = inferKind (Δ1 ++ k0 :: Δ2) A := by
  induction A generalizing Δ1 S with
  | tbase => rfl
  | tvar i =>
    simp only [tySubst, inferKind]
    by_cases hlt : i < Δ1.length
    · simp [hlt, inferKind, List.getElem?_append_left]
    · by_cases heq : i = Δ1.length
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, hS]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · have hne : (i == Δ1.length) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, inferKind]
        have h1 : Δ1.length ≤ i - 1 := by omega
        have h2 : Δ1.length ≤ i := by omega
        rw [List.getElem?_append_right h1, List.getElem?_append_right h2]
        have hsub : i - Δ1.length = (i - 1 - Δ1.length) + 1 := by omega
        rw [hsub]; rfl
  | tarr _ _ ihA ihB => simp only [tySubst, inferKind, ihA Δ1 S hS, ihB Δ1 S hS]
  | tall k _ ih =>
    have hS' : inferKind ((k :: Δ1) ++ Δ2) (tyLift 0 S) = some k0 := by
      rw [List.cons_append]; exact (inferKind_lift [] (Δ1 ++ Δ2) k S).trans hS
    have h := ih (k :: Δ1) (tyLift 0 S) hS'; simp only [List.cons_append, List.length_cons] at h; simp only [tySubst, inferKind, h]
  | tlam k _ ih =>
    have hS' : inferKind ((k :: Δ1) ++ Δ2) (tyLift 0 S) = some k0 := by
      rw [List.cons_append]; exact (inferKind_lift [] (Δ1 ++ Δ2) k S).trans hS
    have h := ih (k :: Δ1) (tyLift 0 S) hS'; simp only [List.cons_append, List.length_cons] at h; simp only [tySubst, inferKind, h]
  | tapp _ _ ihF ihA => simp only [tySubst, inferKind, ihF Δ1 S hS, ihA Δ1 S hS]

theorem inferKind_lift0 (Δ : List Kind) (k0 : Kind) (A : TyExpr) :
    inferKind (k0 :: Δ) (tyLift 0 A) = inferKind Δ A := inferKind_lift [] Δ k0 A
theorem inferKind_subst0 (Δ : List Kind) (k0 : Kind) (S A : TyExpr) (hS : inferKind Δ S = some k0) :
    inferKind Δ (tySubst 0 S A) = inferKind (k0 :: Δ) A := inferKind_subst [] Δ k0 S A hS

abbrev KVal := Σ k : Kind, SemKind k
def asStar : KVal → CR | ⟨.star, c⟩ => c | _ => crSN
def castSem {k1 k2 : Kind} (v : SemKind k1) : SemKind k2 := if h : k1 = k2 then h ▸ v else defaultSem k2
@[simp] theorem castSem_rfl {k : Kind} (v : SemKind k) : castSem (k2 := k) v = v := by simp [castSem]

def evalTy (ρ : List KVal) : TyExpr → KVal
  | .tbase => ⟨.star, crSN⟩ | .tvar i => ρ[i]?.getD ⟨.star, crSN⟩
  | .tarr A B => ⟨.star, crArr (asStar (evalTy ρ A)) (asStar (evalTy ρ B))⟩
  | .tall k B => ⟨.star, crAll k (fun X => asStar (evalTy (⟨k, X⟩ :: ρ) B))⟩
  | .tlam k B => match inferKind (k :: ρ.map (·.1)) B with
    | some k2 => ⟨.arr k k2, fun X => castSem (evalTy (⟨k, X⟩ :: ρ) B).2⟩ | none => ⟨.star, crSN⟩
  | .tapp F A => match evalTy ρ F, evalTy ρ A with
    | ⟨.arr k1 k2, f⟩, ⟨k1', a⟩ => if h : k1' = k1 then ⟨k2, f (h ▸ a)⟩ else ⟨.star, crSN⟩ | _, _ => ⟨.star, crSN⟩

theorem evalTy_tarr (ρ : List KVal) (A B : TyExpr) :
    asStar (evalTy ρ (.tarr A B)) = crArr (asStar (evalTy ρ A)) (asStar (evalTy ρ B)) := rfl
theorem evalTy_tall (ρ : List KVal) (k : Kind) (B : TyExpr) :
    asStar (evalTy ρ (.tall k B)) = crAll k (fun X => asStar (evalTy (⟨k, X⟩ :: ρ) B)) := rfl

theorem evalTy_kind (ρ : List KVal) (A : TyExpr) (k : Kind)
    (h : inferKind (ρ.map (·.1)) A = some k) : (evalTy ρ A).1 = k := by
  induction A generalizing ρ k with
  | tbase => simp only [inferKind, Option.some.injEq] at h; subst h; rfl
  | tvar i =>
    simp only [inferKind, List.getElem?_map] at h
    cases hi : ρ[i]? with | none => simp [hi] at h | some v => simp only [hi, Option.map_some, Option.some.injEq] at h; simp [evalTy, hi, h]
  | tarr A B =>
    simp only [inferKind] at h
    cases hA : inferKind (ρ.map (·.1)) A <;> simp [hA] at h; rename_i kA; cases kA with | arr _ _ => simp at h | star =>
      cases hB : inferKind (ρ.map (·.1)) B <;> simp [hB] at h; rename_i kB; cases kB with | arr _ _ => simp at h | star => simp at h; subst h; rfl
  | tall kd B =>
    simp only [inferKind] at h
    cases hB : inferKind (kd :: ρ.map (·.1)) B <;> simp [hB] at h; rename_i kB; cases kB with | arr _ _ => simp at h | star => simp at h; subst h; rfl
  | tlam kd B =>
    simp only [inferKind] at h
    cases hB : inferKind (kd :: ρ.map (·.1)) B with | none => simp [hB] at h | some k2 => simp only [hB, Option.map_some, Option.some.injEq] at h; subst h; simp [evalTy, hB]
  | tapp F A ihF ihA =>
    simp only [inferKind] at h
    cases hF : inferKind (ρ.map (·.1)) F <;> simp [hF] at h; rename_i kF; cases kF with | star => simp at h | arr k1 k2 =>
      cases hA : inferKind (ρ.map (·.1)) A <;> simp [hA] at h; rename_i k1'
      obtain ⟨rfl, rfl⟩ := h; have hFk := ihF ρ (.arr k1 k2) hF; have hAk := ihA ρ k1 hA
      simp only [evalTy]; cases eF : evalTy ρ F; cases eA : evalTy ρ A
      rw [eF] at hFk; rw [eA] at hAk; dsimp at hFk hAk; subst hFk; subst hAk; simp

theorem evalTy_lift (ρ1 ρ2 : List KVal) (v0 : KVal) (A : TyExpr) :
    evalTy (ρ1 ++ v0 :: ρ2) (tyLift ρ1.length A) = evalTy (ρ1 ++ ρ2) A := by
  induction A generalizing ρ1 with
  | tbase => rfl
  | tvar i => simp only [tyLift, evalTy]; rw [getElem?_append_insert ρ1 ρ2 v0 i]
  | tarr _ _ ihA ihB => simp only [tyLift, evalTy, ihA ρ1, ihB ρ1]
  | tall kd _ ih =>
    simp only [tyLift, evalTy]; congr 2; funext X
    have h := ih (⟨kd, X⟩ :: ρ1); simpa only [List.cons_append, List.length_cons] using congrArg asStar h
  | tlam kd B ih =>
    simp only [tyLift, evalTy]
    have hm1 : kd :: (ρ1 ++ v0 :: ρ2).map (·.1) = (kd :: ρ1.map (·.1)) ++ v0.1 :: ρ2.map (·.1) := by simp [List.map_append]
    have hm2 : kd :: (ρ1 ++ ρ2).map (·.1) = (kd :: ρ1.map (·.1)) ++ ρ2.map (·.1) := by simp [List.map_append]
    have hl : (kd :: ρ1.map (·.1)).length = ρ1.length + 1 := by simp
    have hk : inferKind (kd :: (ρ1 ++ v0 :: ρ2).map (·.1)) (tyLift (ρ1.length + 1) B) =
        inferKind (kd :: (ρ1 ++ ρ2).map (·.1)) B := by rw [hm1, hm2, ← hl]; exact inferKind_lift _ _ v0.1 B
    rw [hk]; cases inferKind (kd :: (ρ1 ++ ρ2).map (·.1)) B with
    | none => rfl | some k2 => dsimp only; congr 1; funext X; have h := ih (⟨kd, X⟩ :: ρ1); simp only [List.cons_append, List.length_cons] at h; rw [h]
  | tapp _ _ ihF ihA => simp only [tyLift, evalTy, ihF ρ1, ihA ρ1]

theorem evalTy_subst (ρ1 ρ2 : List KVal) (k0 : Kind) (S A : TyExpr)
    (hS : inferKind ((ρ1 ++ ρ2).map (·.1)) S = some k0) :
    evalTy (ρ1 ++ ρ2) (tySubst ρ1.length S A) = evalTy (ρ1 ++ evalTy (ρ1 ++ ρ2) S :: ρ2) A := by
  induction A generalizing ρ1 S with
  | tbase => rfl
  | tvar i =>
    simp only [tySubst, evalTy]
    by_cases hlt : i < ρ1.length
    · simp [hlt, evalTy, List.getElem?_append_left]
    · by_cases heq : i = ρ1.length
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · have hne : (i == ρ1.length) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, evalTy]
        have h1 : ρ1.length ≤ i - 1 := by omega
        have h2 : ρ1.length ≤ i := by omega
        rw [List.getElem?_append_right h1, List.getElem?_append_right h2]
        have hsub : i - ρ1.length = (i - 1 - ρ1.length) + 1 := by omega
        rw [hsub]; rfl
  | tarr _ _ ihA ihB => simp only [tySubst, evalTy, ihA ρ1 S hS, ihB ρ1 S hS]
  | tall kd _ ih =>
    simp only [tySubst, evalTy]; congr 2; funext X
    have hS' : inferKind (((⟨kd, X⟩ :: ρ1) ++ ρ2).map (·.1)) (tyLift 0 S) = some k0 := by
      rw [List.cons_append, List.map_cons]; exact (inferKind_lift0 ((ρ1 ++ ρ2).map (·.1)) kd S).trans hS
    have h := ih (⟨kd, X⟩ :: ρ1) (tyLift 0 S) hS'; have hSl := evalTy_lift [] (ρ1 ++ ρ2) ⟨kd, X⟩ S
    simp only [List.cons_append, List.length_cons, List.nil_append, List.length_nil] at h hSl; rw [h, hSl]
  | tlam kd B ih =>
    simp only [tySubst, evalTy]; have hSk := evalTy_kind (ρ1 ++ ρ2) S k0 hS
    have hm1 : kd :: (ρ1 ++ ρ2).map (·.1) = (kd :: ρ1.map (·.1)) ++ ρ2.map (·.1) := by simp [List.map_append]
    have hm2 : kd :: (ρ1 ++ evalTy (ρ1 ++ ρ2) S :: ρ2).map (·.1) = (kd :: ρ1.map (·.1)) ++ k0 :: ρ2.map (·.1) := by simp [List.map_append, hSk]
    have hl : (kd :: ρ1.map (·.1)).length = ρ1.length + 1 := by simp
    have hSlk : inferKind ((kd :: ρ1.map (·.1)) ++ ρ2.map (·.1)) (tyLift 0 S) = some k0 := by
      rw [← hm1]; exact (inferKind_lift0 ((ρ1 ++ ρ2).map (·.1)) kd S).trans hS
    have hk : inferKind (kd :: (ρ1 ++ ρ2).map (·.1)) (tySubst (ρ1.length + 1) (tyLift 0 S) B) =
        inferKind (kd :: (ρ1 ++ evalTy (ρ1 ++ ρ2) S :: ρ2).map (·.1)) B := by
      rw [hm1, hm2, ← hl]; exact inferKind_subst _ _ k0 (tyLift 0 S) B hSlk
    rw [hk]; cases inferKind (kd :: (ρ1 ++ evalTy (ρ1 ++ ρ2) S :: ρ2).map (·.1)) B with
    | none => rfl
    | some k2 =>
      dsimp only; congr 1; funext X
      have hS' : inferKind (((⟨kd, X⟩ :: ρ1) ++ ρ2).map (·.1)) (tyLift 0 S) = some k0 := by
        rw [List.cons_append, List.map_cons]; exact (inferKind_lift0 ((ρ1 ++ ρ2).map (·.1)) kd S).trans hS
      have h := ih (⟨kd, X⟩ :: ρ1) (tyLift 0 S) hS'; have hSl := evalTy_lift [] (ρ1 ++ ρ2) ⟨kd, X⟩ S
      simp only [List.cons_append, List.length_cons, List.nil_append, List.length_nil] at h hSl; rw [h, hSl]
  | tapp _ _ ihF ihA => simp only [tySubst, evalTy, ihF ρ1 S hS, ihA ρ1 S hS]

-- 3. Type-Constructor Complete Development (`tyDev` / `tyNorm`) Soundness

def tyDev : TyExpr → TyExpr
  | .tbase => .tbase | .tvar i => .tvar i | .tarr A B => .tarr (tyDev A) (tyDev B)
  | .tall k B => .tall k (tyDev B) | .tlam k B => .tlam k (tyDev B)
  | .tapp F A => match tyDev F with | .tlam _ B => tySubst 0 (tyDev A) B | F' => .tapp F' (tyDev A)
def tyNorm : Nat → TyExpr → TyExpr | 0, A => A | n + 1, A => tyNorm n (tyDev A)

theorem tyDev_sound (ρ : List KVal) (A : TyExpr) (k : Kind)
    (h : inferKind (ρ.map (·.1)) A = some k) :
    inferKind (ρ.map (·.1)) (tyDev A) = some k ∧ evalTy ρ (tyDev A) = evalTy ρ A := by
  induction A generalizing ρ k with
  | tbase => exact ⟨h, rfl⟩ | tvar _ => exact ⟨h, rfl⟩
  | tarr A B ihA ihB =>
    simp only [inferKind] at h
    cases hA : inferKind (ρ.map (·.1)) A <;> simp [hA] at h; rename_i kA; cases kA with | arr _ _ => simp at h | star =>
      cases hB : inferKind (ρ.map (·.1)) B <;> simp [hB] at h; rename_i kB; cases kB with | arr _ _ => simp at h | star =>
        simp at h; subst h; obtain ⟨hA1, hA2⟩ := ihA ρ .star hA; obtain ⟨hB1, hB2⟩ := ihB ρ .star hB
        exact ⟨by simp [tyDev, inferKind, hA1, hB1], by simp [tyDev, evalTy, hA2, hB2]⟩
  | tall kd B ih =>
    simp only [inferKind] at h
    cases hB : inferKind (kd :: ρ.map (·.1)) B <;> simp [hB] at h; rename_i kB; cases kB with | arr _ _ => simp at h | star =>
      simp at h; subst h; have hB1 : inferKind (kd :: ρ.map (·.1)) (tyDev B) = some .star := (ih (⟨kd, defaultSem kd⟩ :: ρ) .star hB).1
      refine ⟨by simp [tyDev, inferKind, hB1], ?_⟩; simp only [tyDev, evalTy]; congr 2; funext X; rw [(ih (⟨kd, X⟩ :: ρ) .star hB).2]
  | tlam kd B ih =>
    simp only [inferKind] at h
    cases hB : inferKind (kd :: ρ.map (·.1)) B with
    | none => simp [hB] at h
    | some k2 =>
      simp only [hB, Option.map_some, Option.some.injEq] at h; subst h
      have hB1 : inferKind (kd :: ρ.map (·.1)) (tyDev B) = some k2 := (ih (⟨kd, defaultSem kd⟩ :: ρ) k2 hB).1
      refine ⟨by simp [tyDev, inferKind, hB1], ?_⟩; simp only [tyDev, evalTy, hB1, hB]; congr 1; funext X; rw [(ih (⟨kd, X⟩ :: ρ) k2 hB).2]
  | tapp F A ihF ihA =>
    simp only [inferKind] at h
    cases hF : inferKind (ρ.map (·.1)) F <;> simp [hF] at h; rename_i kF; cases kF with | star => simp at h | arr k1 k2 =>
      cases hA : inferKind (ρ.map (·.1)) A <;> simp [hA] at h; rename_i k1'
      obtain ⟨rfl, rfl⟩ := h; obtain ⟨hF1, hF2⟩ := ihF ρ (.arr k1 k2) hF; obtain ⟨hA1, hA2⟩ := ihA ρ k1 hA
      have hnon : ∀ F', inferKind (ρ.map (·.1)) F' = some (.arr k1 k2) → evalTy ρ F' = evalTy ρ F →
          inferKind (ρ.map (·.1)) (.tapp F' (tyDev A)) = some k2 ∧ evalTy ρ (.tapp F' (tyDev A)) = evalTy ρ (.tapp F A) := by
        intro F' hFk hFe; exact ⟨by simp only [inferKind, hFk, hA1, beq_self_eq_true, ↓reduceIte], by simp only [evalTy, hFe, hA2]⟩
      simp only [tyDev]; cases hFd : tyDev F with
      | tlam kd B =>
        rw [hFd] at hF1 hF2; simp only [inferKind] at hF1
        cases hB : inferKind (kd :: ρ.map (·.1)) B with
        | none => simp [hB] at hF1
        | some k2' =>
          simp only [hB, Option.map_some, Option.some.injEq, Kind.arr.injEq] at hF1
          obtain ⟨hkd, hk2⟩ := hF1; subst hkd; subst hk2
          refine ⟨(inferKind_subst0 (ρ.map (·.1)) _ (tyDev A) B hA1).trans hB, ?_⟩
          have hsubE := evalTy_subst [] ρ _ (tyDev A) B hA1; simp only [List.nil_append, List.length_nil] at hsubE; rw [hsubE]
          have hAk := evalTy_kind ρ (tyDev A) _ hA1; simp only [evalTy, ← hF2, ← hA2, hB]
          cases eA : evalTy ρ (tyDev A) with | mk kA' a =>
            rw [eA] at hAk; dsimp at hAk; subst hAk; simp only [↓reduceDIte]
            have hBk := evalTy_kind (⟨_, a⟩ :: ρ) B k2' hB
            cases eB : evalTy (⟨_, a⟩ :: ρ) B with | mk kB' b => rw [eB] at hBk; dsimp at hBk; subst hBk; simp only [castSem_rfl]
      | tbase | tvar _ | tarr _ _ | tall _ _ | tapp _ _ => rw [hFd] at hF1 hF2; exact hnon _ hF1 hF2

theorem tyNorm_sound (fuel : Nat) (ρ : List KVal) (A : TyExpr) (k : Kind)
    (h : inferKind (ρ.map (·.1)) A = some k) :
    inferKind (ρ.map (·.1)) (tyNorm fuel A) = some k ∧ evalTy ρ (tyNorm fuel A) = evalTy ρ A := by
  induction fuel generalizing A with
  | zero => exact ⟨h, rfl⟩
  | succ n ih => obtain ⟨h1, h2⟩ := tyDev_sound ρ A k h; obtain ⟨h3, h4⟩ := ih (tyDev A) h1; exact ⟨h3, h4.trans h2⟩

-- 4. Curry-Style System F_omega Derivation Checker & Combined Soundness Theorem

inductive Deriv where
  | var | lam (argId : Nat) (body : Deriv) | app (f a : Deriv) | tabs (k : Kind) (body : Deriv) | tapp (f : Deriv) (argId : Nat)
  deriving Repr

def checkDeriv (pool : Array TyExpr) (fuel : Nat) (Δ : List Kind) (Γ : List TyExpr) (t : Term) : Deriv → Option TyExpr
  | .var => match t with | var i => Γ[i]? | _ => none
  | .lam argId dBody => match t, pool[argId]? with
    | lam b, some argTy =>
      if inferKind Δ argTy == some .star then
        match checkDeriv pool fuel Δ (argTy :: Γ) b dBody with | some retTy => some (.tarr argTy retTy) | none => none
      else none
    | _, _ => none
  | .app df da => match t with
    | app f a => match checkDeriv pool fuel Δ Γ f df, checkDeriv pool fuel Δ Γ a da with
      | some fTy, some aTy => match tyNorm fuel fTy with
        | .tarr dom cod => if tyNorm fuel dom == tyNorm fuel aTy then some cod else none | _ => none
      | _, _ => none
    | _ => none
  | .tabs k dBody => match checkDeriv pool fuel (k :: Δ) (Γ.map (tyLift 0)) t dBody with | some bodyTy => some (.tall k bodyTy) | none => none
  | .tapp df argId => match checkDeriv pool fuel Δ Γ t df, pool[argId]? with
    | some fTy, some S => match tyNorm fuel fTy with
      | .tall k bodyTy => if inferKind Δ S == some k then some (tySubst 0 S bodyTy) else none | _ => none
    | _, _ => none

private theorem defaultEnv_map (Δ : List Kind) : (Δ.map fun k => (⟨k, defaultSem k⟩ : KVal)).map (·.1) = Δ := by
  induction Δ with | nil => rfl | cons k tl ih => simp [ih]

private theorem map_lift_kind (Δ : List Kind) (Γ : List TyExpr) (k : Kind)
    (hΓ : ∀ (i : Nat) (T : TyExpr), Γ[i]? = some T → inferKind Δ T = some .star) :
    ∀ (i : Nat) (T : TyExpr), (Γ.map (tyLift 0))[i]? = some T → inferKind (k :: Δ) T = some .star := by
  intro i T hi; rw [List.getElem?_map] at hi
  cases hgi : Γ[i]? with | none => simp [hgi] at hi | some T0 =>
    simp only [hgi, Option.map_some, Option.some.injEq] at hi; subst hi; exact (inferKind_lift0 Δ k T0).trans (hΓ i T0 hgi)

theorem checkDeriv_sound (pool : Array TyExpr) (fuel : Nat) (Δ : List Kind) (Γ : List TyExpr)
    (t : Term) (d : Deriv) (A : TyExpr)
    (hΓ : ∀ (i : Nat) (T : TyExpr), Γ[i]? = some T → inferKind Δ T = some .star)
    (h : checkDeriv pool fuel Δ Γ t d = some A) :
    inferKind Δ A = some .star ∧
    (∀ (ρ : List KVal), ρ.map (·.1) = Δ →
     ∀ (σ : Nat → Term), (∀ (i : Nat) (T : TyExpr), Γ[i]? = some T → (asStar (evalTy ρ T)).P (σ i)) →
     (asStar (evalTy ρ A)).P (psub σ t)) := by
  induction d generalizing Δ Γ t A with
  | var => cases t with | var i => simp only [checkDeriv] at h; exact ⟨hΓ i A h, fun _ _ _ hσ => hσ i A h⟩ | lam _ => cases h | app _ _ => cases h
  | lam argId dBody ih =>
    cases t with
    | var _ => cases h | app _ _ => cases h
    | lam b =>
      simp only [checkDeriv] at h
      cases hp : pool[argId]? with | none => rw [hp] at h; cases h | some argTy =>
        rw [hp] at h; dsimp only at h; split at h
        · rename_i hk; have harg := eq_of_beq hk
          cases hb : checkDeriv pool fuel Δ (argTy :: Γ) b dBody with | none => simp only [hb] at h; cases h | some retTy =>
            simp only [hb, Option.some.injEq] at h; subst h
            have hΓ' : ∀ (i : Nat) (T : TyExpr), (argTy :: Γ)[i]? = some T → inferKind Δ T = some .star := by
              intro i T hi; cases i with | zero => injection hi with hT; subst hT; exact harg | succ j => exact hΓ j T hi
            obtain ⟨hretK, hretS⟩ := ih Δ (argTy :: Γ) b retTy hΓ' hb
            refine ⟨by simp only [inferKind, harg, hretK], fun ρ hρ σ hσ => ?_⟩
            rw [evalTy_tarr]; exact cr_lam fun u hu => by
              rw [subst_psub_shift]; refine hretS ρ hρ (consSub u σ) fun i T hi => ?_
              cases i with | zero => injection hi with hT; subst hT; exact hu | succ j => exact hσ j T hi
        · cases h
  | app df da ihf iha =>
    cases t with
    | var _ => cases h | lam _ => cases h
    | app f a =>
      simp only [checkDeriv] at h
      cases hf : checkDeriv pool fuel Δ Γ f df with | none => simp only [hf] at h; cases h | some fTy =>
        cases ha : checkDeriv pool fuel Δ Γ a da with | none => simp only [hf, ha] at h; cases h | some aTy =>
          simp only [hf, ha] at h; obtain ⟨hfk, hfs⟩ := ihf Δ Γ f fTy hΓ hf; obtain ⟨hak, has⟩ := iha Δ Γ a aTy hΓ ha
          cases hn : tyNorm fuel fTy with
          | tarr dom cod =>
            simp only [hn] at h; split at h
            · rename_i hdeq; have hdomEq := eq_of_beq hdeq; simp only [Option.some.injEq] at h; subst h
              have hfn0 := (tyNorm_sound fuel (Δ.map fun k => ⟨k, defaultSem k⟩) fTy .star (by rw [defaultEnv_map]; exact hfk)).1
              rw [defaultEnv_map, hn] at hfn0; simp only [inferKind] at hfn0
              cases hd : inferKind Δ dom with | none => simp only [hd] at hfn0; cases hfn0 | some kd => cases kd with
                | arr _ _ => simp only [hd] at hfn0; cases hfn0
                | star => cases hc : inferKind Δ cod with | none => simp only [hd, hc] at hfn0; cases hfn0 | some kc => cases kc with
                  | arr _ _ => simp only [hd, hc] at hfn0; cases hfn0
                  | star =>
                    refine ⟨rfl, fun ρ hρ σ hσ => ?_⟩
                    have hfn := tyNorm_sound fuel ρ fTy .star (hρ.symm ▸ hfk)
                    have han := tyNorm_sound fuel ρ aTy .star (hρ.symm ▸ hak)
                    have hdn := tyNorm_sound fuel ρ dom .star (hρ.symm ▸ hd)
                    have hdomVal : evalTy ρ dom = evalTy ρ aTy := by rw [← hdn.2, hdomEq, han.2]
                    have hF := hfs ρ hρ σ hσ; rw [← hfn.2, hn, evalTy_tarr, hdomVal] at hF
                    exact hF (psub σ a) (has ρ hρ σ hσ)
            · cases h
          | tbase | tvar _ | tall _ _ | tlam _ _ | tapp _ _ => simp only [hn] at h; cases h
  | tabs k dBody ih =>
    simp only [checkDeriv] at h
    cases hb : checkDeriv pool fuel (k :: Δ) (Γ.map (tyLift 0)) t dBody with | none => simp only [hb] at h; cases h | some bodyTy =>
      simp only [hb, Option.some.injEq] at h; subst h
      obtain ⟨hbk, hbs⟩ := ih (k :: Δ) (Γ.map (tyLift 0)) t bodyTy (map_lift_kind Δ Γ k hΓ) hb
      refine ⟨by simp only [inferKind, hbk], fun ρ hρ σ hσ => ?_⟩
      rw [evalTy_tall]; intro X; refine hbs (⟨k, X⟩ :: ρ) (by simp [hρ]) σ fun i T hi => ?_
      rw [List.getElem?_map] at hi
      cases hgi : Γ[i]? with | none => simp [hgi] at hi | some T0 =>
        simp only [hgi, Option.map_some, Option.some.injEq] at hi; subst hi
        have hl := evalTy_lift [] ρ ⟨k, X⟩ T0; simp only [List.nil_append, List.length_nil] at hl; rw [hl]; exact hσ i T0 hgi
  | tapp df argId ih =>
    simp only [checkDeriv] at h
    cases hf : checkDeriv pool fuel Δ Γ t df with | none => simp only [hf] at h; cases h | some fTy =>
      cases hp : pool[argId]? with | none => simp only [hf, hp] at h; cases h | some S =>
        simp only [hf, hp] at h; obtain ⟨hfk, hfs⟩ := ih Δ Γ t fTy hΓ hf
        cases hn : tyNorm fuel fTy with
        | tall k bodyTy =>
          simp only [hn] at h; split at h
          · rename_i hk; have hSk := eq_of_beq hk; simp only [Option.some.injEq] at h; subst h
            have hfn0 := (tyNorm_sound fuel (Δ.map fun k => ⟨k, defaultSem k⟩) fTy .star (by rw [defaultEnv_map]; exact hfk)).1
            rw [defaultEnv_map, hn] at hfn0; simp only [inferKind] at hfn0
            cases hbk : inferKind (k :: Δ) bodyTy with | none => simp only [hbk] at hfn0; cases hfn0 | some kb => cases kb with
              | arr _ _ => simp only [hbk] at hfn0; cases hfn0
              | star =>
                refine ⟨(inferKind_subst0 Δ k S bodyTy hSk).trans hbk, fun ρ hρ σ hσ => ?_⟩
                have hfn := tyNorm_sound fuel ρ fTy .star (hρ.symm ▸ hfk)
                have hF := hfs ρ hρ σ hσ; rw [← hfn.2, hn, evalTy_tall] at hF
                have hSk' : inferKind (ρ.map (·.1)) S = some k := hρ.symm ▸ hSk
                have hEvalK := evalTy_kind ρ S k hSk'
                have hsub := evalTy_subst [] ρ k S bodyTy hSk'; simp only [List.nil_append, List.length_nil] at hsub; rw [hsub]
                cases eS : evalTy ρ S with | mk kS vS => rw [eS] at hEvalK; dsimp at hEvalK; subst hEvalK; exact hF vS
          · cases h
        | tbase | tvar _ | tarr _ _ | tlam _ _ | tapp _ _ => simp only [hn] at h; cases h

theorem checkDeriv_hasNormalForm {pool : Array TyExpr} {fuel k : Nat} {t : Term} {d : Deriv} {A : TyExpr}
    (h : checkDeriv pool fuel [] [] (iterDev k t) d = some A) : HasNormalForm t := by
  have hcr := (checkDeriv_sound pool fuel [] [] (iterDev k t) d A (fun _ _ hi => by cases hi) h).2 [] rfl var (fun _ _ hi => by cases hi)
  have hsn : SN (iterDev k t) := by have h1 := cr1 hcr; rwa [psub_var] at h1
  obtain ⟨nf, st, norm⟩ := hsn.hasNormalForm; exact ⟨nf, (iterDevSteps k t).trans st, norm⟩

-- 5. Wire Format Decoders (`BSF <bits> <k> <fuel> <pool> <deriv>`) & Verifiers

def parseKindAux : Nat → List Char → Option (Kind × List Char)
  | 0, _ => none | _ + 1, '*' :: cs => some (.star, cs)
  | fuel + 1, '>' :: cs => do let (k1, r1) ← parseKindAux fuel cs; let (k2, r2) ← parseKindAux fuel r1; return (.arr k1 k2, r2)
  | _, _ => none
def parseKind (s : String) : Option Kind := do
  let cs := s.toList; let (k, rest) ← parseKindAux (cs.length + 1) cs; guard rest.isEmpty; return k

def parsePoolEntry (pool : Array TyExpr) (tok : String) : Option TyExpr :=
  if tok == "o" then some .tbase
  else match tok.toList with
    | 'v' :: rest => (String.ofList rest).toNat?.map .tvar
    | '!' :: rest => match (String.ofList rest).splitOn ":" with | [ks, bs] => do return .tall (← parseKind ks) (← pool[← bs.toNat?]?) | _ => none
    | 'L' :: rest => match (String.ofList rest).splitOn ":" with | [ks, bs] => do return .tlam (← parseKind ks) (← pool[← bs.toNat?]?) | _ => none
    | '@' :: rest => match (String.ofList rest).splitOn ":" with | [fs, as] => do return .tapp (← pool[← fs.toNat?]?) (← pool[← as.toNat?]?) | _ => none
    | _ => match tok.splitOn ">" with | [ls, rs] => do return .tarr (← pool[← ls.toNat?]?) (← pool[← rs.toNat?]?) | _ => none

def parsePool (s : String) : Option (Array TyExpr) :=
  if s == "-" then some #[] else (s.splitOn ",").foldlM (fun acc tok => do return acc.push (← parsePoolEntry acc tok)) #[]

def parseDerivAux : Nat → List String → Option (Deriv × List String)
  | 0, _ => none | _ + 1, "v" :: rest => some (.var, rest)
  | fuel + 1, "a" :: rest => do let (df, r1) ← parseDerivAux fuel rest; let (da, r2) ← parseDerivAux fuel r1; return (.app df da, r2)
  | fuel + 1, tok :: rest => match tok.toList with
    | 'l' :: cs => do let (db, r1) ← parseDerivAux fuel rest; return (.lam (← (String.ofList cs).toNat?) db, r1)
    | 'T' :: cs => do let (db, r1) ← parseDerivAux fuel rest; return (.tabs (← parseKind (String.ofList cs)) db, r1)
    | 'I' :: cs => do let (df, r1) ← parseDerivAux fuel rest; return (.tapp df (← (String.ofList cs).toNat?), r1)
    | _ => none
  | _, [] => none
def parseDeriv (s : String) : Option Deriv := do
  let toks := s.splitOn ","; let (d, rest) ← parseDerivAux (toks.length + 1) toks; guard rest.isEmpty; return d

def verifyBlcSystemF (bits : String) (k fuel : Nat) (poolStr derivStr : String) : Bool :=
  if k ≤ 64 && fuel ≤ 256 then
    match parseBlc bits, parsePool poolStr, parseDeriv derivStr with
    | some t, some pool, some d => (checkDeriv pool fuel [] [] (iterDev k t) d).isSome | _, _, _ => false
  else false

theorem verifyBlcSystemF_sound {bits : String} {k fuel : Nat} {poolStr derivStr : String}
    (h : verifyBlcSystemF bits k fuel poolStr derivStr = true) :
    ∃ t, parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcSystemF at h; split at h
  · cases hb : parseBlc bits with | none => simp [hb] at h | some t =>
      cases hp : parsePool poolStr with | none => simp [hb, hp] at h | some pool =>
        cases hd : parseDeriv derivStr with | none => simp [hb, hp, hd] at h | some d =>
          simp only [hb, hp, hd] at h
          cases hc : checkDeriv pool fuel [] [] (iterDev k t) d with | none => simp [hc] at h | some _ => exact ⟨t, rfl, checkDeriv_hasNormalForm hc⟩
  · cases h

def splitBlcSystemFArgs : List String → Option (String × Nat × Nat × String × String)
  | ["BSF", bits, ks, fs, poolStr, derivStr] => do return (bits, ← ks.toNat?, ← fs.toNat?, poolStr, derivStr)
  | [bits, ks, fs, poolStr, derivStr] => do return (bits, ← ks.toNat?, ← fs.toNat?, poolStr, derivStr)
  | _ => none
def verifyBlcSystemFLine (args : List String) : Bool :=
  match splitBlcSystemFArgs args with | some (bits, k, fuel, poolStr, derivStr) => verifyBlcSystemF bits k fuel poolStr derivStr | none => false

theorem verifyBlcSystemFLine_sound {args : List String} (h : verifyBlcSystemFLine args = true) :
    ∃ bits k fuel poolStr derivStr t,
      splitBlcSystemFArgs args = some (bits, k, fuel, poolStr, derivStr) ∧ parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcSystemFLine at h
  cases hs : splitBlcSystemFArgs args with | none => simp [hs] at h | some tup =>
    rcases tup with ⟨bits, k, fuel, poolStr, derivStr⟩; simp only [hs] at h
    obtain ⟨t, ht, hnf⟩ := verifyBlcSystemF_sound h; exact ⟨bits, k, fuel, poolStr, derivStr, t, rfl, ht, hnf⟩

-- 6. Compile-Time `#guard`s (System F / F_omega positives + divergent negatives)

-- Identity (System F) & higher-kinded `* -> *` type constructor application
#guard verifyBlcSystemFLine ["BSF", "0010", "0", "4", "v0", "T*,l0,v"] = true
#guard verifyBlcSystemFLine ["BSF", "0010", "0", "8", "o,v0,1>1,L*:2,@1:0,L>**:4,@5:3", "l6,v"] = true
-- Fc2_Fc2 (36b) & Fc2_40b (40b) in pure System F (k = 1)
#guard verifyBlcSystemFLine ["BSF", "010001101000010110000001110011101010", "1", "10",
  "v0,0>0,L*:1,@2:0,3>3,!*:4,5>5",
  "a,l6,a,I5,a,v,T*,l3,l0,a,v,a,v,v,v,l5,a,a,I5,v,l5,T*,l3,a,I0,v,a,I0,v,v,v"] = true
#guard verifyBlcSystemFLine ["BSF", "0100011001101000010110000001110011101010", "1", "10",
  "v0,0>0,L*:1,@2:0,3>3,!*:4,5>5",
  "a,l6,a,I5,a,v,T*,l3,l0,a,v,a,v,v,v,a,l6,a,I5,a,v,T*,l3,l0,a,v,a,v,v,v,l5,a,a,I5,v,l5,T*,l3,a,I0,v,a,I0,v,v,v"] = true
-- LID 421127865 (44b #11) in System F_omega (k = 3, CPS/T^7)
#guard verifyBlcSystemFLine ["BSF", "01000110100001100110000001100001011110101110", "3", "10",
  "v1,v0,0>1,2>1,!*:3,L*:4,@5:1,1>6,L*:7,@8:1,@8:9,@5:10,!*:11,@8:10,@8:13,@8:14,@8:15,16>11,!*:17,@5:18,@8:0,@8:20,21>1,22>1,!*:23,@5:13,20>1,v2,27>1,28>1,!*:29,18>1,31>1,!*:32,14>11,!*:34,35>1",
  "T*,a,a,l12,l19,a,I24,v,l18,a,I24,a,I25,I15,v,I9,v,I24,I1,v,T*,a,I9,T*,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,a,I33,a,l12,T*,l36,a,v,T*,l14,a,I24,a,I25,I9,v,v,I24,I1,v,T*,a,I9,T*,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l35,T*,l31,a,v,T*,l16,a,I24,a,I10,v,v,I1,v"] = true
-- Negative `#guard`s: Omega, H H, and W_22 rejected
#guard verifyBlcSystemFLine ["BSF", "010001101000011010", "0", "8", "o,v0,1>1,!*:2", "a,l0,a,v,v,l0,a,v,v"] = false
#guard verifyBlcSystemFLine ["BSF", "0100000111001110000111100001111001110100000011100111000011110000111100111010", "0", "8", "o", "a,l0,v,l0,v"] = false
#guard verifyBlcSystemFLine ["BSF", "0001010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010100000000111100111010", "0", "8", "o", "l0,v"] = false

end Limb.Theory.SystemF
