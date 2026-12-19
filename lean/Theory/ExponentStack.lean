import Verify
import Theory.DecoratedChurch

/-!
Pure-beta (zero eta) formalization & decidable certificate verifier for
**ExponentStack** (Lambweh Note 46), certifying Row 11 of the 44-bit BLC frontier
(`01000110100001100110000001100001011110101110`) and arbitrary `(A_i, B_i)` stacks.
Wire tag: `BExp <bits> <cut>`. Zero Mathlib, zero `sorry`, zero `partial`, standard axioms only.
-/
namespace Limb.Theory.ExponentStack
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.DecoratedChurch

def D : Term := lam (lam (app (var 0) (lam (app (app (var 2) (var 0)) (var 2)))))
def R (t : Term) : Term := lam (app (app (lift 0 t) (var 0)) (lift 0 t))
def P (t : Term) : Term := lam (app (var 0) (lift 0 t))
def Rpow : Nat → Term → Term | 0, t => t | k + 1, t => R (Rpow k t)
def A (i : Nat) : Term := Rpow i D
def B (i : Nat) : Term := Rpow i (app D D)

theorem lift_D (d : Nat) : lift d D = D := by simp [D, lift]
theorem subst_D (d : Nat) (u : Term) : subst d u D = D := by simp [D, subst]
theorem lift_R (d : Nat) (t : Term) : lift d (R t) = R (lift d t) := by
  simp only [R, lift, Nat.zero_lt_succ, ↓reduceIte]; rw [lift_lift t (Nat.zero_le d)]
theorem lift_Rpow (d k : Nat) (t : Term) : lift d (Rpow k t) = Rpow k (lift d t) := by
  induction k with | zero => rfl | succ _ ih => simp only [Rpow, lift_R, ih]
theorem lift_A (d i : Nat) : lift d (A i) = A i := by unfold A; rw [lift_Rpow, lift_D]
theorem lift_B (d i : Nat) : lift d (B i) = B i := by unfold B; rw [lift_Rpow, lift, lift_D]
theorem Rpow_add (a b : Nat) (t : Term) : Rpow a (Rpow b t) = Rpow (a + b) t := by
  induction a with | zero => rw [Nat.zero_add]; rfl | succ a ih => rw [Rpow, ih, Nat.succ_add]; rfl
theorem beta_R (t x : Term) : Steps (app (R t) x) (app (app t x) t) := by
  apply Steps.next Beta.root; simp only [subst, Nat.lt_irrefl, ↓reduceIte, sub_lift]; exact .refl
theorem beta_P (t x : Term) : Steps (app (P t) x) (app x t) := by
  apply Steps.next Beta.root; simp only [subst, Nat.lt_irrefl, ↓reduceIte, sub_lift]; exact .refl
theorem beta_D (x : Term) : Steps (app D x) (P (R x)) := by
  apply Steps.next Beta.root
  simp only [P, R, subst, lift, Nat.zero_lt_succ, ↓reduceIte, show ¬(2 < 2) by omega]
  rw [lift_lift x (Nat.zero_le 0)]; exact .refl

-- ============================================================================
-- 2. Stack Transition Lemmas (`steps_A`, `steps_B`)
-- ============================================================================

/-- `A i x →* P (R^(2^i) x)` for every `i : Nat` and every term `x`. -/
theorem steps_A (i : Nat) (x : Term) : Steps (app (A i) x) (P (Rpow (2 ^ i) x)) := by
  induction i generalizing x with
  | zero => rw [Nat.pow_zero]; exact beta_D x
  | succ i ih =>
    have h1 := beta_R (A i) x
    have h2 := (ih x).context (fun g => app g (A i)) Beta.left
    have h3 := beta_P (Rpow (2 ^ i) x) (A i)
    have h4 := ih (Rpow (2 ^ i) x)
    rw [Rpow_add, show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [Nat.pow_succ]; omega] at h4
    exact h1.trans (h2.trans (h3.trans h4))

/-- `B i x →* x A_1 B_0 ... B_{i-1}` for every `i : Nat` and every term `x`. -/
theorem steps_B (i : Nat) (x : Term) :
    Steps (app (B i) x) (appList x (A 1 :: (List.range i).map B)) := by
  induction i with
  | zero => exact ((beta_D D).context (fun g => app g x) Beta.left).trans (beta_P (R D) x)
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, appList_append]
    exact (beta_R (B i) x).trans (ih.context (fun g => app g (B i)) Beta.left)

-- ============================================================================
-- 3. Full Pure-Beta Normalization of Every Terminal Letter (`A i`, `B i`, `P`)
-- ============================================================================

theorem steps_Rpow_app (k : Nat) (t y : Term) :
    Steps (app (Rpow k t) y) (appList (app t y) ((List.range k).map (fun j => Rpow j t))) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, appList_append]
    exact (beta_R (Rpow k t) y).trans (ih.context (fun g => app g (Rpow k t)) Beta.left)

theorem appList_neutral_normal {h : Term} {xs : List Term}
    (hh : Normal h ∧ ∀ b, h ≠ lam b) (hxs : ∀ x ∈ xs, HasNormalForm x) :
    ∃ v, Steps (appList h xs) v ∧ Normal v ∧ ∀ b, v ≠ lam b := by
  induction xs generalizing h with
  | nil => exact ⟨h, .refl, hh.1, hh.2⟩
  | cons a rest ih =>
    obtain ⟨na, sa, hna⟩ := hxs a (List.mem_cons_self ..)
    have hstep := steps_appList (sa.context (app h) Beta.right) rest
    obtain ⟨v, sv, hnv, hnl⟩ := ih ⟨neutral_app hh.1 hh.2 hna, fun _ eq => nomatch eq⟩
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    exact ⟨v, hstep.trans sv, hnv, hnl⟩

theorem hasNF_lam {b : Term} (h : HasNormalForm b) : HasNormalForm (lam b) := by
  obtain ⟨nf, s, hnf⟩ := h
  refine ⟨lam nf, s.context lam Beta.body, ?_⟩
  rintro ⟨_, st⟩; cases st with | body st' => exact hnf ⟨_, st'⟩

theorem hasNF_P {t : Term} (h : HasNormalForm t) : HasNormalForm (P t) := by
  obtain ⟨nf, s, hnf⟩ := h
  refine ⟨lam (app (var 0) (lift 0 nf)),
    ((steps_lift_of s).context (app (var 0)) Beta.right).context lam Beta.body, ?_⟩
  rintro ⟨_, st⟩; cases st with
  | body st' =>
    exact neutral_app (normal_var 0) (fun _ eq => nomatch eq) ((normal_lift_iff 0 nf).1 hnf) ⟨_, st'⟩

theorem hasNF_Rpow_var (k : Nat) (d : Nat) : HasNormalForm (Rpow k (var d)) := by
  induction k using Nat.strongRecOn generalizing d with
  | ind k ih =>
    cases k with
    | zero => exact ⟨var d, .refl, normal_var d⟩
    | succ m =>
      unfold Rpow R
      have hbody : Steps (app (app (lift 0 (Rpow m (var d))) (var 0)) (lift 0 (Rpow m (var d))))
          (appList (app (var (d + 1)) (var 0))
            ((List.range (m + 1)).map (fun j => Rpow j (var (d + 1))))) := by
        rw [lift_Rpow, lift, ite_eq_right (by omega : ¬(d < 0)),
          List.range_succ, List.map_append, List.map_singleton, appList_append]
        exact (steps_Rpow_app m (var (d + 1)) (var 0)).context
          (fun g => app g (Rpow m (var (d + 1)))) Beta.left
      have hxs : ∀ x ∈ (List.range (m + 1)).map (fun j => Rpow j (var (d + 1))), HasNormalForm x := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx
        exact ih j (List.mem_range.mp hj) (d + 1)
      have hhead : Normal (app (var (d + 1)) (var 0)) ∧ ∀ b, app (var (d + 1)) (var 0) ≠ lam b :=
        ⟨neutral_app (normal_var _) (fun _ eq => nomatch eq) (normal_var 0), fun _ eq => nomatch eq⟩
      obtain ⟨nf, snf, hnf, _⟩ := appList_neutral_normal hhead hxs
      exact hasNF_lam ⟨nf, hbody.trans snf, hnf⟩

theorem normal_D : Normal D := by
  rintro ⟨_, s⟩; cases s with | body s1 => cases s1 with | body s2 =>
    refine neutral_app (normal_var 0) (fun _ eq => nomatch eq) ?_ ⟨_, s2⟩
    rintro ⟨_, s3⟩; cases s3 with | body s4 =>
      exact neutral_app (neutral_app (normal_var 2) (fun _ eq => nomatch eq) (normal_var 0))
        (fun _ eq => nomatch eq) (normal_var 2) ⟨_, s4⟩

theorem hasNF_A (i : Nat) : HasNormalForm (A i) := by
  cases i with
  | zero => exact ⟨D, .refl, normal_D⟩
  | succ m =>
    unfold A Rpow R; rw [show Rpow m D = A m from rfl, lift_A]
    have h1 := (steps_A m (var 0)).context (fun g => app g (A m)) Beta.left
    have h2 := beta_P (Rpow (2 ^ m) (var 0)) (A m)
    have h3 : Steps (app (A m) (Rpow (2 ^ m) (var 0))) (P (Rpow (2 ^ m + 2 ^ m) (var 0))) := by
      have := steps_A m (Rpow (2 ^ m) (var 0)); rwa [Rpow_add] at this
    obtain ⟨nf, snf, hn⟩ := hasNF_P (hasNF_Rpow_var (2 ^ m + 2 ^ m) 0)
    exact hasNF_lam ⟨nf, h1.trans (h2.trans (h3.trans snf)), hn⟩

theorem hasNF_B (i : Nat) : HasNormalForm (B i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      obtain ⟨nf, snf, hn⟩ := hasNF_P (hasNF_A 1); exact ⟨nf, (beta_D D).trans snf, hn⟩
    | succ m =>
      unfold B Rpow R; rw [show Rpow m (app D D) = B m from rfl, lift_B]
      have h1 : Steps (app (app (B m) (var 0)) (B m))
          (appList (var 0) (A 1 :: (List.range (m + 1)).map B)) := by
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, appList_append]
        exact (steps_B m (var 0)).context (fun g => app g (B m)) Beta.left
      have hxs : ∀ x ∈ (A 1 :: (List.range (m + 1)).map B), HasNormalForm x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hm
        · exact hasNF_A 1
        · rw [List.mem_map] at hm; obtain ⟨j, hj, rfl⟩ := hm; exact ih j (List.mem_range.mp hj)
      obtain ⟨nf, snf, hn, _⟩ := appList_neutral_normal
        ⟨normal_var 0, fun _ eq => nomatch eq⟩ hxs
      exact hasNF_lam ⟨nf, h1.trans snf, hn⟩

-- ============================================================================
-- 4. Symbolic Exponent AST & Decidable Stack Verifier (`BExp`)
-- ============================================================================

inductive Exp where | lit (n : Nat) | addPow (j i : Exp) deriving DecidableEq
def Exp.eval : Exp → Nat | .lit n => n | .addPow j i => j.eval + 2 ^ i.eval
def Exp.addPowOpt (j i : Exp) : Exp :=
  match j, i with
  | .lit jv, .lit iv => if iv ≤ 12 then .lit (jv + 2 ^ iv) else .addPow (.lit jv) (.lit iv)
  | _, _ => .addPow j i
theorem Exp.addPowOpt_eval (j i : Exp) : (Exp.addPowOpt j i).eval = j.eval + 2 ^ i.eval := by
  unfold addPowOpt; cases j <;> cases i <;> simp [eval]; split <;> simp [eval]
inductive Tag where | A | B deriving DecidableEq
abbrev Letter := Tag × Exp
def Letter.term : Letter → Term | (.A, e) => A e.eval | (.B, e) => B e.eval
theorem Letter.hasNF : ∀ l : Letter, HasNormalForm l.term
  | (.A, e) => hasNF_A e.eval | (.B, e) => hasNF_B e.eval
def stackTerm : List Letter → Term | [] => var 0 | h :: args => appList h.term (args.map Letter.term)

def runStack : Nat → List Letter → Bool
  | 0, _ | _, [] => false
  | _ + 1, [_] => true
  | fuel + 1, (.B, .lit k) :: x :: rest =>
    if k + rest.length + 1 ≤ 256 then
      runStack fuel (x :: (.A, .lit 1) :: ((List.range k).map fun j => (.B, .lit j)) ++ rest)
    else false
  | _ + 1, (.B, .addPow _ _) :: _ :: _ => false
  | _ + 1, [(.A, _), _] => true
  | fuel + 1, (.A, i) :: (base, j) :: z :: rest =>
    runStack fuel (z :: (base, Exp.addPowOpt j i) :: rest)

theorem runStack_sound (fuel : Nat) (st : List Letter) (h : runStack fuel st = true) :
    HasNormalForm (stackTerm st) := by
  induction fuel generalizing st with
  | zero => cases h
  | succ fuel ih =>
    cases st with
    | nil => cases h
    | cons hd tl =>
      cases tl with
      | nil => exact hd.hasNF
      | cons x rest =>
        rcases hd with ⟨tag, idx⟩
        cases tag with
        | B =>
          cases idx with
          | addPow _ _ => cases h
          | lit k =>
            simp only [runStack] at h; split at h
            · obtain ⟨nf, snf, hn⟩ := ih _ h
              have hstep : Steps (stackTerm ((Tag.B, Exp.lit k) :: x :: rest))
                  (stackTerm (x :: (Tag.A, Exp.lit 1) ::
                    ((List.range k).map fun j => (Tag.B, Exp.lit j)) ++ rest)) := by
                have hmap : ((A 1 :: (List.range k).map B) ++ rest.map Letter.term) =
                    (((Tag.A, Exp.lit 1) :: ((List.range k).map fun j => (Tag.B, Exp.lit j)) ++ rest).map Letter.term) := by
                  simp only [List.map_cons, List.map_append, List.map_map, Letter.term, Exp.eval,
                    Function.comp_def, List.cons_append]
                change Steps (appList (app (B k) x.term) (rest.map Letter.term))
                  (appList x.term (((Tag.A, Exp.lit 1) :: ((List.range k).map fun j => (Tag.B, Exp.lit j)) ++ rest).map Letter.term))
                rw [← hmap, appList_append]
                exact steps_appList (steps_B k x.term) (rest.map Letter.term)
              exact ⟨nf, hstep.trans snf, hn⟩
            · cases h
        | A =>
          rcases x with ⟨base, j⟩
          cases rest with
          | nil =>
            simp only [stackTerm, Letter.term, List.map_cons, List.map_nil, appList]
            have hnf : HasNormalForm (P (Rpow (2 ^ idx.eval) (Letter.term (base, j)))) := by
              cases base with
              | A => rw [Letter.term, show Rpow (2 ^ idx.eval) (A j.eval) = A _ from Rpow_add _ _ _]; exact hasNF_P (hasNF_A _)
              | B => rw [Letter.term, show Rpow (2 ^ idx.eval) (B j.eval) = B _ from Rpow_add _ _ _]; exact hasNF_P (hasNF_B _)
            obtain ⟨nf, snf, hn⟩ := hnf
            exact ⟨nf, (steps_A idx.eval _).trans snf, hn⟩
          | cons z tail =>
            obtain ⟨nf, snf, hn⟩ := ih _ h
            have hstep : Steps (stackTerm ((.A, idx) :: (base, j) :: z :: tail))
                (stackTerm (z :: (base, Exp.addPowOpt j idx) :: tail)) := by
              simp only [stackTerm, Letter.term, List.map_cons, appList]
              have hA := (steps_A idx.eval (Letter.term (base, j))).context (fun g => app g z.term) Beta.left
              have hP := beta_P (Rpow (2 ^ idx.eval) (Letter.term (base, j))) z.term
              have heq : Rpow (2 ^ idx.eval) (Letter.term (base, j)) = Letter.term (base, Exp.addPowOpt j idx) := by
                cases base <;> simp only [Letter.term, A, B, Rpow_add, Exp.addPowOpt_eval, Nat.add_comm]
              exact steps_appList ((hA.trans hP).trans (heq ▸ Steps.refl)) _
            exact ⟨nf, hstep.trans snf, hn⟩

/-- Parse a concrete `R^i D` or `R^i (D D)` term into a `Letter`. -/
def readLetterAux : Nat → Term → Nat → Option Letter
  | 0, _, _ => none
  | fuel + 1, t, acc =>
    if t == D then some (.A, .lit acc)
    else if t == app D D then some (.B, .lit acc)
    else match t with
      | lam (app (app x1 (var 0)) x2) =>
        if x1 == x2 && lift 0 x1 == x1 then readLetterAux fuel x1 (acc + 1) else none
      | _ => none

theorem readLetterAux_sound (fuel : Nat) (t : Term) (acc : Nat) (l : Letter)
    (h : readLetterAux fuel t acc = some l) : Rpow acc t = l.term := by
  induction fuel generalizing t acc l with
  | zero => cases h
  | succ fuel ih =>
    unfold readLetterAux at h
    split at h
    · rename_i hD; have ht := eq_of_beq hD; simp only [Option.some.injEq] at h; subst ht h; rfl
    · split at h
      · rename_i hDD; have ht := eq_of_beq hDD; simp only [Option.some.injEq] at h; subst ht h; rfl
      · cases t with
        | lam body =>
          cases body with
          | app f x2 =>
            cases f with
            | app x1 v =>
              cases v with
              | var idx =>
                cases idx with
                | zero =>
                  simp only at h; split at h
                  · rename_i hc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    have hR : R x1 = lam (app (app x1 (var 0)) x2) := by unfold R; rw [hc.2, hc.1]
                    rw [← hR]
                    exact (show Rpow acc (R x1) = Rpow (acc + 1) x1 by
                      rw [show R x1 = Rpow 1 x1 from rfl, Rpow_add]).trans (ih x1 (acc + 1) l h)
                  · cases h
                | succ _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h

def splitSpine : Term → List Term → Term × List Term
  | app f a, acc => splitSpine f (a :: acc)
  | t, acc => (t, acc)

theorem splitSpine_eq (t : Term) (acc : List Term) :
    appList (splitSpine t acc).1 (splitSpine t acc).2 = appList t acc := by
  induction t generalizing acc with
  | var _ | lam _ => rfl
  | app f a ihf _ => exact ihf (a :: acc)

def readLetters : List Term → Option (List Letter)
  | [] => some []
  | a :: rest =>
    match readLetterAux 64 a 0, readLetters rest with
    | some l, some ls => some (l :: ls)
    | _, _ => none

theorem readLetters_sound (args : List Term) (al : List Letter)
    (h : readLetters args = some al) : al.map Letter.term = args := by
  induction args generalizing al with
  | nil => simp only [readLetters, Option.some.injEq] at h; subst h; rfl
  | cons a rest ih =>
    unfold readLetters at h
    cases h1 : readLetterAux 64 a 0 with
    | none => simp [h1] at h
    | some la =>
      cases h2 : readLetters rest with
      | none => simp [h1, h2] at h
      | some lrest =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        simp only [List.map_cons, ← readLetterAux_sound 64 a 0 la h1, ih lrest h2]; rfl

def parseStack (t : Term) : Option (List Letter) :=
  let (h, args) := splitSpine t []
  match readLetterAux 64 h 0, readLetters args with
  | some hl, some al => some (hl :: al)
  | _, _ => none

theorem parseStack_sound {t : Term} {st : List Letter} (h : parseStack t = some st) :
    stackTerm st = t := by
  unfold parseStack at h; generalize hsp : splitSpine t [] = sp at h; rcases sp with ⟨hd, args⟩
  cases hh : readLetterAux 64 hd 0 with
  | none => simp [hh] at h
  | some hl =>
    cases ha : readLetters args with
    | none => simp [hh, ha] at h
    | some al =>
      simp only [hh, ha, Option.some.injEq] at h; subst h
      simp only [stackTerm, readLetters_sound args al ha, ← readLetterAux_sound 64 hd 0 hl hh]
      have hsp_eq := splitSpine_eq t []; rwa [hsp] at hsp_eq

def verifyExpStackTerm (t : Term) (paths : List Path) : Bool :=
  match walk t paths with
  | none => false
  | some ⟨u, _⟩ =>
    match parseStack u with
    | none => false
    | some st => runStack 65 st

theorem verifyExpStackTerm_sound {t : Term} {paths : List Path}
    (h : verifyExpStackTerm t paths = true) : HasNormalForm t := by
  unfold verifyExpStackTerm at h
  cases hw : walk t paths with
  | none => simp [hw] at h
  | some p =>
    rcases p with ⟨u, stp⟩; simp only [hw] at h
    cases hp : parseStack u with
    | none => simp [hp] at h
    | some st =>
      simp only [hp] at h
      have hnf := runStack_sound 65 st h; rw [parseStack_sound hp] at hnf
      obtain ⟨nf, snf, hn⟩ := hnf; exact ⟨nf, stp.trans snf, hn⟩

def whPath : Term → Option Path
  | app (lam _) _ => some []
  | app f _ => (whPath f).map (false :: ·)
  | _ => none

def whSteps : Nat → Term → List Path
  | 0, _ => []
  | k + 1, t =>
    match whPath t with
    | none => []
    | some p =>
      match walk t [p] with
      | none => []
      | some ⟨u, _⟩ => p :: whSteps k u

/-- Decide `BExp <bits> <cut>`: `cut ≤ 40` weak-head steps followed by symbolic `(A_i, B_i)` stack. -/
def verifyBlcExpStack (bits : String) (cut : Nat) : Bool :=
  match parseBlc bits with
  | none => false
  | some t => if cut ≤ 40 then verifyExpStackTerm t (whSteps cut t) else false

theorem verifyBlcExpStack_sound {bits : String} {cut : Nat}
    (h : verifyBlcExpStack bits cut = true) :
    ∃ t, parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcExpStack at h
  cases hp : parseBlc bits with
  | none => simp [hp] at h
  | some t => simp only [hp] at h; split at h; exact ⟨t, rfl, verifyExpStackTerm_sound h⟩; cases h

def splitBlcExpArgs : List String → Option (String × Nat)
  | ["BExp", bits, cs] => cs.toNat?.map (bits, ·)
  | [bits, cs] => cs.toNat?.map (bits, ·)
  | _ => none

def verifyBlcExpStackLine (args : List String) : Bool :=
  match splitBlcExpArgs args with
  | some (bits, cut) => verifyBlcExpStack bits cut
  | none => false

theorem verifyBlcExpStackLine_sound {args : List String}
    (h : verifyBlcExpStackLine args = true) :
    ∃ bits cut t, splitBlcExpArgs args = some (bits, cut) ∧
      parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcExpStackLine at h
  cases hs : splitBlcExpArgs args with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨bits, cut⟩; simp only [hs] at h
    obtain ⟨t, ht, hnf⟩ := verifyBlcExpStack_sound h
    exact ⟨bits, cut, t, rfl, ht, hnf⟩

-- Live kernel checks: Row 11 (44b BLC frontier, cut = 7) & negative guard on Omega
#guard verifyBlcExpStack "01000110100001100110000001100001011110101110" 7 = true
#guard verifyBlcExpStack "010001101000011010" 7 = false
#guard verifyBlcExpStackLine ["BExp", "01000110100001100110000001100001011110101110", "7"] = true
#guard verifyBlcExpStackLine ["BExp", "010001101000011010", "7"] = false

end Limb.Theory.ExponentStack
