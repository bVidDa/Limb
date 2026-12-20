import Verify
import Theory.LambdaI
import Theory.DecoratedChurch

/-!
`NonErasingPeel.lean` — Generalized Parametric Reachable-λI Subterm-Peel Verifier (`BLIP`).

Two sound pure-β modes (zero hardcoded LIDs), both discharged via
`Limb.Theory.LambdaI.lambdaI_no_chain`:
- Mode `P` (`ParityIter`): reachable-λI prefix + parametric `M`-unfolding combinator
  with `fn`-parity-unwind subterm-projection 2-register counter `(a, b) → (a+1, b) / (b, a+1)`.
- Mode `N` (`NestPeel`): reachable-λI prefix + parametric 3-ary permutation combinator
  with `Nat`-indexed `Subterm`-peel counter `G0 (bn n) →+ ⊇sub G0 (bn (n+1))`.

Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `unsafe`,
zero `native_decide`, zero `ofReduceBool`, standard Lean axioms only.
-/
namespace Limb.Theory.NonErasingPeel
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.LambdaI Limb.Theory.DecoratedChurch

-- ============================================================================
-- Section 1: Shared Parametric Pure-β Helpers & Wire Parsers
-- ============================================================================

def liftN : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lift 0 (liftN k t)

def isClosedAt (d : Nat) : Term → Bool
  | .var i => i < d
  | .lam b => isClosedAt (d + 1) b
  | .app f a => isClosedAt d f && isClosedAt d a

theorem lift_of_isClosedAt : ∀ {t : Term} {d k : Nat}, isClosedAt d t = true → d ≤ k → lift k t = t
  | .var i, d, k, hc, hle => by
    simp only [isClosedAt, decide_eq_true_eq] at hc
    simp [lift, Nat.lt_of_lt_of_le hc hle]
  | .lam b, d, k, hc, hle => by
    simp only [isClosedAt] at hc
    simp only [lift, lift_of_isClosedAt hc (Nat.succ_le_succ hle)]
  | .app f a, d, k, hc, hle => by
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp only [lift, lift_of_isClosedAt hc.1 hle, lift_of_isClosedAt hc.2 hle]

theorem subst_of_isClosedAt : ∀ {t : Term} {d k : Nat} {u : Term}, isClosedAt d t = true → d ≤ k → subst k u t = t
  | .var i, d, k, u, hc, hle => by
    simp only [isClosedAt, decide_eq_true_eq] at hc
    simp [subst, Nat.lt_of_lt_of_le hc hle]
  | .lam b, d, k, u, hc, hle => by
    simp only [isClosedAt] at hc
    simp only [subst, subst_of_isClosedAt hc (Nat.succ_le_succ hle)]
  | .app f a, d, k, u, hc, hle => by
    simp only [isClosedAt, Bool.and_eq_true] at hc
    simp only [subst, subst_of_isClosedAt hc.1 hle, subst_of_isClosedAt hc.2 hle]

theorem steps_appL (p : Steps f f') (a : Term) : Steps (app f a) (app f' a) :=
  p.context (fun x => app x a) Beta.left
theorem steps_appR (f : Term) (p : Steps a a') : Steps (app f a) (app f a') :=
  p.context (app f) Beta.right
theorem plus_appL (p : Plus f f') (a : Term) : Plus (app f a) (app f' a) :=
  p.context (fun x => app x a) Beta.left
theorem plus_appR (f : Term) (p : Plus a a') : Plus (app f a) (app f a') :=
  p.context (app f) Beta.right

def parseBitPath (s : String) : Option Limb.Verify.Path :=
  if s == "-" then some []
  else s.toList.mapM fun
    | '0' => some false
    | '1' => some true
    | _ => none

def parsePathList (s : String) : Option (List Limb.Verify.Path) :=
  if s == "." then some []
  else (s.splitOn ",").mapM parseBitPath

def parseOpenBlcAux : List Char → Nat → Option (Term × List Char)
  | _, 0 => none
  | '0' :: '0' :: rest, fuel + 1 =>
    match parseOpenBlcAux rest fuel with
    | some (b, rem) => some (.lam b, rem)
    | none => none
  | '0' :: '1' :: rest, fuel + 1 =>
    match parseOpenBlcAux rest fuel with
    | some (f, r1) =>
      match parseOpenBlcAux r1 fuel with
      | some (a, r2) => some (.app f a, r2)
      | none => none
    | none => none
  | '1' :: rest, _fuel + 1 =>
    let rec countOnes (acc : Nat) : List Char → Option (Nat × List Char)
      | '1' :: cs => countOnes (acc + 1) cs
      | '0' :: cs => some (acc, cs)
      | _ => none
    match countOnes 0 rest with
    | some (idx, rem) => some (.var idx, rem)
    | none => none
  | _, _ => none

def parseOpenBlc (s : String) : Option Term :=
  let cs := s.toList
  match parseOpenBlcAux cs (cs.length + 1) with
  | some (t, []) => some t
  | _ => none

-- ============================================================================
-- Section 2: Mode `P` (`ParityIter`) — Parametric `fn`-Parity-Unwind Counter
-- ============================================================================

namespace Parity

/-- `mkAP x = \y z. x ((x z) y)` valid for closed `x` (or general `x` via `liftN 2`). -/
def mkA (x : Term) : Term :=
  lam (lam (app (liftN 2 x) (app (app (liftN 2 x) (var 0)) (var 1))))

def fn (m : Term) : Nat → Term
  | 0 => m
  | n + 1 => mkA (fn m n)

theorem lift_fn {m : Term} (hm : isClosedAt 0 m = true) :
    ∀ n k, lift k (fn m n) = fn m n := by
  intro n; induction n with
  | zero => intro k; exact lift_of_isClosedAt hm (Nat.zero_le k)
  | succ n ih =>
    intro k
    have hl2 : liftN 2 (fn m n) = fn m n := by simp [liftN, ih]
    simp [fn, mkA, hl2, lift, ih]

theorem subst_fn {m : Term} (hm : isClosedAt 0 m = true) :
    ∀ n k u, subst k u (fn m n) = fn m n := by
  intro n; induction n with
  | zero => intro k u; exact subst_of_isClosedAt hm (Nat.zero_le k)
  | succ n ih =>
    intro k u
    have hl2 : liftN 2 (fn m n) = fn m n := by simp [liftN, lift_fn hm]
    simp [fn, mkA, hl2, subst, ih]

/-- Decidable check that `m = \x. x (mkA x)` (parametric over any `m` with that β-shape). -/
def isParityM (m : Term) : Bool :=
  m == lam (app (var 0) (lam (lam (app (var 2) (app (app (var 2) (var 0)) (var 1))))))

theorem beta_M_fn {m : Term} (hmc : isClosedAt 0 m = true) (hm : isParityM m = true) (n : Nat) :
    Beta (app m (fn m n)) (app (fn m n) (fn m (n + 1))) := by
  have hmeq : m = lam (app (var 0) (lam (lam (app (var 2) (app (app (var 2) (var 0)) (var 1)))))) :=
    beq_iff_eq.mp hm
  have h : subst 0 (fn m n) (app (var 0) (lam (lam (app (var 2) (app (app (var 2) (var 0)) (var 1)))))) =
           app (fn m n) (fn m (n + 1)) := by
    simp [subst, lift_fn hmc, fn, mkA, liftN]
  have hb : Beta (app (lam (app (var 0) (lam (lam (app (var 2) (app (app (var 2) (var 0)) (var 1))))))) (fn m n))
                 (app (fn m n) (fn m (n + 1))) := by
    rw [← h]; exact .root
  exact hmeq ▸ hb

theorem plus_fn_succ {m : Term} (hmc : isClosedAt 0 m = true) (k : Nat) (x y : Term) :
    Plus (app (app (fn m (k + 1)) x) y) (app (fn m k) (app (app (fn m k) y) x)) := by
  have hlf : liftN 2 (fn m k) = fn m k := by simp [liftN, lift_fn hmc]
  have h1 : Beta (app (fn m (k + 1)) x) (lam (app (fn m k) (app (app (fn m k) (var 0)) (lift 0 x)))) := by
    have heq : subst 0 x (lam (app (fn m k) (app (app (fn m k) (var 0)) (var 1)))) =
               lam (app (fn m k) (app (app (fn m k) (var 0)) (lift 0 x))) := by
      simp [subst, subst_fn hmc]
    rw [fn, mkA, hlf, ← heq]; exact .root
  have h2 : Beta (app (lam (app (fn m k) (app (app (fn m k) (var 0)) (lift 0 x)))) y)
                 (app (fn m k) (app (app (fn m k) y) x)) := by
    have heq : subst 0 y (app (fn m k) (app (app (fn m k) (var 0)) (lift 0 x))) =
               app (fn m k) (app (app (fn m k) y) x) := by
      simp [subst, subst_fn hmc, sub_lift]
    rw [← heq]; exact .root
  exact .step (.left h1) (.single h2)

theorem fn_unwind {m : Term} (hmc : isClosedAt 0 m = true) :
    ∀ (k : Nat) (x y : Term), 1 ≤ k →
      ∃ v, Plus (app (app (fn m k) x) y) v ∧
        Subterm (if k % 2 = 1 then app (app m y) x else app (app m x) y) v := by
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro x y _
    cases k with
    | zero =>
      refine ⟨app m (app (app m y) x), plus_fn_succ hmc 0 x y, ?_⟩
      simpa using Subterm.right (Subterm.here (t := app (app m y) x))
    | succ k' =>
      have hp1 := plus_fn_succ hmc (k' + 1) x y
      obtain ⟨v2, hp2, hsub2⟩ := ih y x (by omega)
      have hsub_mid : Subterm (app (app (fn m (k' + 1)) y) x)
                              (app (fn m (k' + 1)) (app (app (fn m (k' + 1)) y) x)) := .right .here
      obtain ⟨v3, hp3, hsub3⟩ := hsub_mid.plus_lift hp2
      refine ⟨v3, hp1.trans hp3, ?_⟩
      by_cases ho : (k' + 1) % 2 = 1
      · have hne : ¬ (k' + 2) % 2 = 1 := by omega
        simp only [ho, ↓reduceIte] at hsub2; simp only [hne, ↓reduceIte]
        exact hsub2.trans hsub3
      · have hye : (k' + 2) % 2 = 1 := by omega
        simp only [ho, ↓reduceIte] at hsub2; simp only [hye, ↓reduceIte]
        exact hsub2.trans hsub3

abbrev PState := { p : Nat × Nat // 1 ≤ p.1 ∧ 1 ≤ p.2 }

def stateTerm (m : Term) (s : PState) : Term := app (app m (fn m s.val.1)) (fn m s.val.2)

theorem state_step {m : Term} (hmc : isClosedAt 0 m = true) (hm : isParityM m = true) (s : PState) :
    ∃ s' v, Plus (stateTerm m s) v ∧ Subterm (stateTerm m s') v := by
  rcases s with ⟨⟨a, b⟩, ha, hb⟩
  have hb1 : Beta (app (app m (fn m a)) (fn m b)) (app (app (fn m a) (fn m (a + 1))) (fn m b)) :=
    .left (beta_M_fn hmc hm a)
  obtain ⟨v, hp, hsub⟩ := fn_unwind hmc a (fn m (a + 1)) (fn m b) ha
  by_cases ho : a % 2 = 1
  · simp only [ho, ↓reduceIte] at hsub
    exact ⟨⟨(b, a + 1), hb, by omega⟩, v, .step hb1 hp, hsub⟩
  · simp only [ho, ↓reduceIte] at hsub
    exact ⟨⟨(a + 1, b), by omega, hb⟩, v, .step hb1 hp, hsub⟩

def checkParity (t m : Term) (a0 b0 : Nat)
    (prePaths midPaths : List Limb.Verify.Path) (subPath : Limb.Verify.Path) : Bool :=
  isClosedAt 0 m && isParityM m && (1 ≤ a0) && (1 ≤ b0) &&
  match Limb.Verify.walk t prePaths with
  | none => false
  | some ⟨mid, _⟩ =>
    isLambdaI mid &&
    match Limb.Verify.walk mid midPaths with
    | none => false
    | some ⟨u, _⟩ =>
      match selectSub u subPath with
      | none => false
      | some ⟨s, _⟩ => s == app (app m (fn m a0)) (fn m b0)

theorem checkParity_sound {t m : Term} {a0 b0 prePaths midPaths subPath}
    (hc : checkParity t m a0 b0 prePaths midPaths subPath = true) : ¬ HasNormalForm t := by
  unfold checkParity at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hmc, hm⟩, ha0⟩, hb0⟩, hrest⟩ := hc
  cases hw1 : Limb.Verify.walk t prePaths with
  | none => rw [hw1] at hrest; cases hrest
  | some p1 =>
    rcases p1 with ⟨mid, hpre⟩
    rw [hw1] at hrest; simp only [Bool.and_eq_true] at hrest
    obtain ⟨hli, hrest⟩ := hrest
    cases hw2 : Limb.Verify.walk mid midPaths with
    | none => rw [hw2] at hrest; cases hrest
    | some p2 =>
      rcases p2 with ⟨u, hmid⟩
      rw [hw2] at hrest; simp only at hrest
      cases hss : selectSub u subPath with
      | none => rw [hss] at hrest; cases hrest
      | some p3 =>
        rcases p3 with ⟨s, hsub⟩
        rw [hss] at hrest; simp only [beq_iff_eq] at hrest
        subst hrest
        exact backwards hpre
          (lambdaI_no_chain hli hmid (stateTerm m) ⟨(a0, b0), ha0, hb0⟩ hsub (state_step hmc hm))

end Parity

-- ============================================================================
-- Section 3: Mode `N` (`NestPeel`) — Parametric `Nat`-Indexed Subterm Peel
-- ============================================================================

namespace Nest

def mkA (x : Term) : Term :=
  lam (lam (lam (app (liftN 3 x) (app (app (var 2) (var 0)) (var 1)))))

def mkA1 (x y : Term) : Term :=
  lam (lam (app (liftN 2 x) (app (app (liftN 2 y) (var 0)) (var 1))))

def mkA2 (x y z : Term) : Term :=
  lam (app (lift 0 x) (app (app (lift 0 y) (var 0)) (lift 0 z)))

def isNestM (m : Term) : Bool :=
  m == lam (app (var 0) (app (var 0) (lam (lam (lam (app (var 3) (app (app (var 2) (var 0)) (var 1))))))))

theorem beta_M {m : Term} (hm : isNestM m = true) (x : Term) :
    Beta (app m x) (app x (app x (mkA x))) := by
  have hmeq : m = lam (app (var 0) (app (var 0) (lam (lam (lam (app (var 3) (app (app (var 2) (var 0)) (var 1)))))))) :=
    beq_iff_eq.mp hm
  have h : subst 0 x (app (var 0) (app (var 0) (lam (lam (lam (app (var 3) (app (app (var 2) (var 0)) (var 1)))))))) =
           app x (app x (mkA x)) := by
    simp [subst, mkA, liftN]
  conv => lhs; rw [hmeq]
  rw [← h]; exact .root

theorem beta_mkA (x y : Term) : Beta (app (mkA x) y) (mkA1 x y) := by
  have h1 : subst 2 (lift 0 (lift 0 y)) (lift 0 (lift 0 (lift 0 x))) = lift 0 (lift 0 x) := by
    rw [← lift_sub_lo _ _ (Nat.zero_le 1), ← lift_sub_lo _ _ (Nat.zero_le 0), sub_lift]
  have h : subst 0 y (lam (lam (app (liftN 3 x) (app (app (var 2) (var 0)) (var 1))))) = mkA1 x y := by
    simp [subst, mkA1, liftN, h1]
  rw [← h]; exact .root

theorem beta_mkA1 (x y z : Term) : Beta (app (mkA1 x y) z) (mkA2 x y z) := by
  have h1 : ∀ t, subst 1 (lift 0 z) (lift 0 (lift 0 t)) = lift 0 t := fun t => by
    rw [← lift_sub_lo _ _ (Nat.zero_le 0), sub_lift]
  have h : subst 0 z (lam (app (liftN 2 x) (app (app (liftN 2 y) (var 0)) (var 1)))) = mkA2 x y z := by
    simp [subst, mkA2, liftN, h1]
  rw [← h]; exact .root

theorem beta_mkA2 (x y z w : Term) : Beta (app (mkA2 x y z) w) (app x (app (app y w) z)) := by
  have h : subst 0 w (app (lift 0 x) (app (app (lift 0 y) (var 0)) (lift 0 z))) =
           app x (app (app y w) z) := by
    simp [subst, sub_lift]
  rw [← h]; exact .root

structure NestEnv where
  m  : Term
  r0 : Term

def f1 (e : NestEnv) : Term := mkA e.m
def f2 (e : NestEnv) : Term := mkA (f1 e)
def f1_f2 (e : NestEnv) : Term := mkA1 e.m (f2 e)
def termC (e : NestEnv) : Term := mkA1 e.m (f1_f2 e)
def termAC (e : NestEnv) : Term := mkA (termC e)
def mkG (e : NestEnv) (X : Term) : Term := mkA2 (f1 e) X e.r0
def mkQ (e : NestEnv) (B : Term) : Term := mkA2 (f1 e) (termAC e) B
def mkX (e : NestEnv) (B : Term) : Term := mkA2 (mkQ e B) B B
def X0 (e : NestEnv) : Term := mkA2 e.m (f1_f2 e) (termAC e)
def G0 (e : NestEnv) : Term := mkG e (X0 e)
def B0 (e : NestEnv) : Term := mkA (G0 e)

theorem steps_C_r0 (e : NestEnv) (Y : Term) :
    Steps (app (app (termC e) Y) e.r0) (app e.m (app e.m (mkG e Y))) :=
  .next (.left (beta_mkA1 e.m (f1_f2 e) Y))
    (.next (beta_mkA2 e.m (f1_f2 e) Y e.r0)
      (.next (.right (.left (beta_mkA1 e.m (f2 e) e.r0)))
        (.next (.right (beta_mkA2 e.m (f2 e) e.r0 Y))
          (.next (.right (.right (.left (beta_mkA (f1 e) Y))))
            (.next (.right (.right (beta_mkA1 (f1 e) Y e.r0))) .refl)))))

theorem steps_f1_f1_r0 (e : NestEnv) (W : Term) :
    Steps (app (f1 e) (app (app (f1 e) W) e.r0)) (mkA1 e.m (mkA2 e.m W e.r0)) :=
  .next (.right (.left (beta_mkA e.m W)))
    (.next (.right (beta_mkA1 e.m W e.r0))
      (.next (beta_mkA e.m (mkA2 e.m W e.r0)) .refl))

theorem plus_G_mkX (e : NestEnv) (B Z : Term) :
    Plus (app (mkG e (mkX e B)) Z)
         (mkA1 e.m (mkA2 e.m (mkA2 (termC e) (app (app B Z) B) B) e.r0)) := by
  have s1 := beta_mkA2 (f1 e) (mkX e B) e.r0 Z
  have s2 := beta_mkA2 (mkQ e B) B B Z
  have s3 := beta_mkA2 (f1 e) (termAC e) B (app (app B Z) B)
  have s4 := beta_mkA (termC e) (app (app B Z) B)
  have s5 := beta_mkA1 (termC e) (app (app B Z) B) B
  have s68 := steps_f1_f1_r0 e (mkA2 (termC e) (app (app B Z) B) B)
  exact beta_steps_plus s1 (.next (.right (.left s2)) (.next (.right (.left s3))
    (.next (.right (.left (.right (.left s4)))) (.next (.right (.left (.right s5))) s68))))

theorem plus_G_mkX_xy (e : NestEnv) (B Z x y : Term) :
    ∃ v, Plus (app (app (app (mkG e (mkX e B)) Z) x) y) v ∧
         Subterm (app (app (app B Z) B) y) v := by
  let W := mkA2 (termC e) (app (app B Z) B) B
  let V := mkA2 e.m W e.r0
  have p1 := plus_appL (plus_appL (plus_G_mkX e B Z) x) y
  have tail : Steps (app (app (mkA1 e.m V) x) y)
      (app e.m (app (app e.m (app (app (termC e) (app (app (app (app B Z) B) y) B)) e.r0)) x)) :=
    .next (.left (beta_mkA1 e.m V x))
      (.next (beta_mkA2 e.m V x y)
        (.next (.right (.left (beta_mkA2 e.m W e.r0 y)))
          (.next (.right (.left (.right (.left (beta_mkA2 (termC e) (app (app B Z) B) B y))))) .refl)))
  exact ⟨_, p1.trans_steps tail, .right (.left (.right (.left (.right (.left .here)))))⟩

def bn (e : NestEnv) : Nat → Term
  | 0 => B0 e
  | n + 1 => mkA2 (mkG e (mkX e (bn e n))) (B0 e) (B0 e)

abbrev gn (e : NestEnv) (n : Nat) : Term := mkG e (mkX e (bn e n))

theorem peel_gn (e : NestEnv) : ∀ (n : Nat) (Z x y : Term),
    ∃ v, Plus (app (app (app (gn e n) Z) x) y) v ∧
         Subterm (app (G0 e) (app (app Z y) (B0 e))) v := by
  intro n; induction n with
  | zero =>
    intro Z x y
    obtain ⟨v1, hp1, hsub1⟩ := plus_G_mkX_xy e (B0 e) Z x y
    have st : Steps (app (app (app (B0 e) Z) (B0 e)) y) (app (G0 e) (app (app Z y) (B0 e))) :=
      .next (.left (.left (beta_mkA (G0 e) Z)))
        (.next (.left (beta_mkA1 (G0 e) Z (B0 e))) (.next (beta_mkA2 (G0 e) Z (B0 e) y) .refl))
    obtain ⟨v2, hs2, hsub2⟩ := hsub1.steps_lift st
    exact ⟨v2, hp1.trans_steps hs2, hsub2⟩
  | succ n ih =>
    intro Z x y
    obtain ⟨v1, hp1, hsub1⟩ := plus_G_mkX_xy e (bn e (n + 1)) Z x y
    have st_arg : Steps (app (app (app (bn e (n + 1)) Z) (bn e (n + 1))) y)
                        (app (app (app (gn e n) (mkA2 (G0 e) Z (B0 e))) (bn e (n + 1))) y) :=
      .next (.left (.left (beta_mkA2 (gn e n) (B0 e) (B0 e) Z)))
        (.next (.left (.left (.right (.left (beta_mkA (G0 e) Z)))))
          (.next (.left (.left (.right (beta_mkA1 (G0 e) Z (B0 e))))) .refl))
    obtain ⟨v2, hs2, hsub2⟩ := hsub1.steps_lift st_arg
    obtain ⟨v3, hp3, hsub3⟩ := ih (mkA2 (G0 e) Z (B0 e)) (bn e (n + 1)) y
    obtain ⟨v4, hp4, hsub4⟩ := hsub2.plus_lift hp3
    have hsub_inner : Subterm (app (mkA2 (G0 e) Z (B0 e)) y) v4 :=
      (Subterm.right (.left .here)).trans (hsub3.trans hsub4)
    obtain ⟨v5, hb5, hsub5⟩ := hsub_inner.beta_lift (beta_mkA2 (G0 e) Z (B0 e) y)
    exact ⟨v5, ((hp1.trans_steps hs2).trans hp4).trans (.single hb5), hsub5⟩

theorem step_M3_gn {e : NestEnv} (hm : isNestM e.m = true) (n : Nat) :
    ∃ v, Plus (app e.m (app e.m (app e.m (gn e n)))) v ∧
         Subterm (app (G0 e) (bn e (n + 1))) v := by
  let g := gn e n
  let B := bn e n
  let U := app g (mkA g)
  let W := mkA2 (termC e) (app (app B U) B) B
  let V := mkA2 e.m W e.r0
  let D := mkA2 e.m V (mkA (mkA1 e.m V))
  let E := mkA (mkA2 e.m V D)
  have p1 : Plus (app e.m (app e.m (app e.m g))) (app e.m (app e.m (mkA1 e.m V))) :=
    plus_appR e.m (plus_appR e.m (.step (beta_M hm g) (plus_G_mkX e B U)))
  have hM2 : Steps (app e.m (mkA1 e.m V)) (mkA2 e.m V D) :=
    .next (beta_M hm (mkA1 e.m V))
      (.next (.right (beta_mkA1 e.m V (mkA (mkA1 e.m V)))) (.next (beta_mkA1 e.m V D) .refl))
  have s23 : Steps (app e.m (app e.m (mkA1 e.m V)))
                   (app (mkA2 e.m V D) (app (mkA2 e.m V D) E)) :=
    (steps_appR e.m hM2).trans (.next (beta_M hm (mkA2 e.m V D)) .refl)
  have s456 : Steps (app (mkA2 e.m V D) (app (mkA2 e.m V D) E))
                    (app (mkA2 e.m V D)
                      (app e.m (app (app e.m (app (app (termC e) (app (app (app (app B U) B) E) B)) e.r0)) D))) :=
    .next (.right (beta_mkA2 e.m V D E))
      (.next (.right (.right (.left (beta_mkA2 e.m W e.r0 E))))
        (.next (.right (.right (.left (.right (.left (beta_mkA2 (termC e) (app (app B U) B) B E)))))) .refl))
  have st_to_BUE := p1.trans_steps (s23.trans s456)
  have hsub_BUE : Subterm (app (app (app B U) B) E)
      (app (mkA2 e.m V D)
        (app e.m (app (app e.m (app (app (termC e) (app (app (app (app B U) B) E) B)) e.r0)) D))) :=
    .right (.right (.left (.right (.left (.right (.left .here))))))
  have hpeel_BUE : ∃ vB, Plus (app (app (app B U) B) E) vB ∧ Subterm (app (app U E) (B0 e)) vB := by
    cases n with
    | zero =>
      exact ⟨_, .step (.left (.left (beta_mkA (G0 e) U)))
        (.step (.left (beta_mkA1 (G0 e) U (B0 e))) (.single (beta_mkA2 (G0 e) U (B0 e) E))), .right .here⟩
    | succ m =>
      have p_pre : Plus (app (app (app (bn e (m + 1)) U) (bn e (m + 1))) E)
                        (app (app (app (gn e m) (mkA2 (G0 e) U (B0 e))) (bn e (m + 1))) E) :=
        .step (.left (.left (beta_mkA2 (gn e m) (B0 e) (B0 e) U)))
          (.step (.left (.left (.right (.left (beta_mkA (G0 e) U)))))
            (.single (.left (.left (.right (beta_mkA1 (G0 e) U (B0 e)))))))
      obtain ⟨v1, hp1, hsub1⟩ := peel_gn e m (mkA2 (G0 e) U (B0 e)) (bn e (m + 1)) E
      obtain ⟨v2, hb2, hsub2⟩ := ((Subterm.right (.left .here)).trans hsub1).beta_lift
        (beta_mkA2 (G0 e) U (B0 e) E)
      exact ⟨v2, (p_pre.trans hp1).trans (.single hb2), (Subterm.right .here).trans hsub2⟩
  obtain ⟨vB, hpB, hsubB⟩ := hpeel_BUE
  obtain ⟨v2, hp2, hsub2⟩ := hsub_BUE.plus_lift hpB
  obtain ⟨v3, hp3, hsub3⟩ := peel_gn e n (mkA g) E (B0 e)
  obtain ⟨v4, hp4, hsub4⟩ := (hsubB.trans hsub2).plus_lift hp3
  have st_bn : Steps (app (G0 e) (app (app (mkA g) (B0 e)) (B0 e))) (app (G0 e) (bn e (n + 1))) :=
    .next (.right (.left (beta_mkA g (B0 e)))) (.next (.right (beta_mkA1 g (B0 e) (B0 e))) .refl)
  obtain ⟨v5, hs5, hsub5⟩ := (hsub3.trans hsub4).steps_lift st_bn
  exact ⟨v5, ((st_to_BUE.trans hp2).trans hp4).trans_steps hs5, hsub5⟩

theorem step_G0 {e : NestEnv} (hm : isNestM e.m = true) (Z : Term) :
    ∃ v, Plus (app (G0 e) Z) v ∧ Subterm (app e.m (app e.m (app e.m (mkG e (mkX e Z))))) v := by
  have s1 := beta_mkA2 (f1 e) (X0 e) e.r0 Z
  have s2 := beta_mkA2 e.m (f1_f2 e) (termAC e) Z
  have s3 : Steps (app (app (f1_f2 e) Z) (termAC e)) (app e.m (mkQ e Z)) :=
    .next (.left (beta_mkA1 e.m (f2 e) Z))
      (.next (beta_mkA2 e.m (f2 e) Z (termAC e))
        (.next (.right (.left (beta_mkA (f1 e) (termAC e))))
          (.next (.right (beta_mkA1 (f1 e) (termAC e) Z)) .refl)))
  let A_Q := mkA (mkQ e Z)
  let W1 := mkA2 (termC e) A_Q Z
  have s5 : Steps (app (mkQ e Z) A_Q) (mkA1 e.m W1) :=
    .next (beta_mkA2 (f1 e) (termAC e) Z A_Q)
      (.next (.right (.left (beta_mkA (termC e) A_Q)))
        (.next (.right (beta_mkA1 (termC e) A_Q Z)) (.next (beta_mkA e.m W1) .refl)))
  let W2 := mkA2 (termC e) (mkA1 e.m W1) Z
  have s6 : Steps (app (mkQ e Z) (mkA1 e.m W1)) (mkA1 e.m W2) :=
    .next (beta_mkA2 (f1 e) (termAC e) Z (mkA1 e.m W1))
      (.next (.right (.left (beta_mkA (termC e) (mkA1 e.m W1))))
        (.next (.right (beta_mkA1 (termC e) (mkA1 e.m W1) Z)) (.next (beta_mkA e.m W2) .refl)))
  let D2 := mkA2 e.m W2 (mkA (mkA1 e.m W2))
  have s7 : Steps (app (app e.m (mkA1 e.m W2)) e.r0) (app e.m (app (app W2 e.r0) D2)) :=
    .next (.left (beta_M hm (mkA1 e.m W2)))
      (.next (.left (.right (beta_mkA1 e.m W2 (mkA (mkA1 e.m W2)))))
        (.next (.left (beta_mkA1 e.m W2 D2)) (.next (beta_mkA2 e.m W2 D2 e.r0) .refl)))
  have a4 : Steps (app W1 Z) (app (termC e) (mkX e Z)) :=
    .next (beta_mkA2 (termC e) A_Q Z Z)
      (.next (.right (.left (beta_mkA (mkQ e Z) Z))) (.next (.right (beta_mkA1 (mkQ e Z) Z Z)) .refl))
  have s8 : Steps (app W2 e.r0)
      (app (termC e) (app e.m (app e.m (app e.m (mkG e (mkX e Z)))))) :=
    .next (beta_mkA2 (termC e) (mkA1 e.m W1) Z e.r0)
      (.next (.right (.left (beta_mkA1 e.m W1 e.r0)))
        (.next (.right (beta_mkA2 e.m W1 e.r0 Z))
          ((steps_appR (termC e) (steps_appR e.m (steps_appL a4 e.r0))).trans
            (steps_appR (termC e) (steps_appR e.m (steps_C_r0 e (mkX e Z)))))))
  have st_Mq : Steps (app e.m (mkQ e Z)) (mkA1 e.m W2) :=
    .next (beta_M hm (mkQ e Z)) ((steps_appR (mkQ e Z) s5).trans s6)
  have st_inner := Steps.next (.left s2)
    ((steps_appL (steps_appR e.m s3) e.r0).trans
      ((steps_appL (steps_appR e.m st_Mq) e.r0).trans
        (s7.trans (steps_appR e.m (steps_appL s8 D2)))))
  exact ⟨_, beta_steps_plus s1 (steps_appR (f1 e) st_inner), .right (.right (.left (.right .here)))⟩

theorem state_step {e : NestEnv} (hm : isNestM e.m = true) (n : Nat) :
    ∃ v, Plus (app (G0 e) (bn e n)) v ∧ Subterm (app (G0 e) (bn e (n + 1))) v := by
  obtain ⟨v1, hp1, hsub1⟩ := step_G0 hm (bn e n)
  obtain ⟨v2, hp2, hsub2⟩ := step_M3_gn hm n
  obtain ⟨v3, hp3, hsub3⟩ := hsub1.plus_lift hp2
  exact ⟨v3, hp1.trans hp3, hsub2.trans hsub3⟩

def checkNest (t m r0 : Term)
    (prePaths midPaths : List Limb.Verify.Path) (subPath : Limb.Verify.Path) : Bool :=
  isClosedAt 0 m && isNestM m &&
  match Limb.Verify.walk t prePaths with
  | none => false
  | some ⟨mid, _⟩ =>
    isLambdaI mid &&
    match Limb.Verify.walk mid midPaths with
    | none => false
    | some ⟨u, _⟩ =>
      match selectSub u subPath with
      | none => false
      | some ⟨s, _⟩ =>
        let e : NestEnv := ⟨m, r0⟩
        s == app (G0 e) (bn e 0)

theorem checkNest_sound {t m r0 : Term} {prePaths midPaths subPath}
    (hc : checkNest t m r0 prePaths midPaths subPath = true) : ¬ HasNormalForm t := by
  unfold checkNest at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨_, hm⟩, hrest⟩ := hc
  cases hw1 : Limb.Verify.walk t prePaths with
  | none => rw [hw1] at hrest; cases hrest
  | some p1 =>
    rcases p1 with ⟨mid, hpre⟩
    rw [hw1] at hrest; simp only [Bool.and_eq_true] at hrest
    obtain ⟨hli, hrest⟩ := hrest
    cases hw2 : Limb.Verify.walk mid midPaths with
    | none => rw [hw2] at hrest; cases hrest
    | some p2 =>
      rcases p2 with ⟨u, hmid⟩
      rw [hw2] at hrest; simp only at hrest
      cases hss : selectSub u subPath with
      | none => rw [hss] at hrest; cases hrest
      | some p3 =>
        rcases p3 with ⟨s, hsub⟩
        rw [hss] at hrest; simp only [beq_iff_eq] at hrest
        subst hrest
        let e : NestEnv := ⟨m, r0⟩
        exact backwards hpre
          (lambdaI_no_chain hli hmid (fun n => app (G0 e) (bn e n)) 0 hsub
            (fun n => let ⟨v, hp, hs⟩ := state_step hm n; ⟨n + 1, v, hp, hs⟩))

end Nest

-- ============================================================================
-- Section 4: Unified Wire Verifier (`BLIP`) & Soundness
-- ============================================================================

/-- Wire formats:
    - Mode `P`: `BLIP P <term_blc> <m_blc> <a0> <b0> <prePaths> <midPaths> <subPath>`
    - Mode `N`: `BLIP N <term_blc> <m_blc> <r0_blc> <prePaths> <midPaths> <subPath>` -/
def verifyNonErasingPeelTerm (t : Term) (rest : List String) : Bool :=
  match rest with
  | ["P", mBits, a0S, b0S, preS, midS, subS] =>
    match parseOpenBlc mBits, a0S.toNat?, b0S.toNat?,
          parsePathList preS, parsePathList midS, parseBitPath subS with
    | some m, some a0, some b0, some pre, some mid, some sub =>
      Parity.checkParity t m a0 b0 pre mid sub
    | _, _, _, _, _, _ => false
  | ["N", mBits, r0Bits, preS, midS, subS] =>
    match parseOpenBlc mBits, parseOpenBlc r0Bits,
          parsePathList preS, parsePathList midS, parseBitPath subS with
    | some m, some r0, some pre, some mid, some sub =>
      Nest.checkNest t m r0 pre mid sub
    | _, _, _, _, _ => false
  | _ => false

theorem verifyNonErasingPeelTerm_sound {t : Term} {rest : List String}
    (hv : verifyNonErasingPeelTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyNonErasingPeelTerm at hv
  split at hv
  · split at hv
    · exact Parity.checkParity_sound hv
    · cases hv
  · split at hv
    · exact Nest.checkNest_sound hv
    · cases hv
  · cases hv

def verifyBlcNonErasingPeelLine (args : List String) : Bool :=
  match args with
  | "BLIP" :: mode :: bits :: rest =>
    match parseBlc bits with
    | none => false
    | some t => verifyNonErasingPeelTerm t (mode :: rest)
  | _ => false

theorem verifyBlcNonErasingPeelLine_sound {args : List String}
    (hv : verifyBlcNonErasingPeelLine args = true) :
    ∃ mode bits rest t, args = "BLIP" :: mode :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcNonErasingPeelLine at hv
  split at hv
  · rename_i mode bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at hv
    | some t => simp only [hp] at hv; exact ⟨mode, bits, rest, t, rfl, hp, verifyNonErasingPeelTerm_sound hv⟩
  · cases hv

end Limb.Theory.NonErasingPeel
