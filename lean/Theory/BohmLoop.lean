import Verify
import Height
import Recurrence
import Theory.LambdaI
import Theory.WordMachinesCore
import Theory.BohmLoopWeak
import Theory.BohmLoopMulti

/-!
`BohmLoop.lean` — Pure-Beta `BohmLoop` (`GenIterF`/`GenIterF2` + `GenRB-1A/1B` + `PairLoop`/`MultiHolePairLoop`, wire tag `BBL`).

Wire tag format (`BlcVerifyExt.lean` integration):
- `BBL IF <bits> <cut> <outer> <inner>`
- `BBL IF2 <bits> <cut> <outer> <inner>`
- `BBL RB1A <bits> <nl> <cut> <outer> <rigid> <inner> <pop>`
- `BBL RB1B <bits> <nl> <cut> <outer> <inner> <pop>`
- `BBL PL <bits> <lamIdx> <fuel1> <fuel2>`
- `BBL MPL <bits> <preIn> <preSteps> <subPath> <skipRo> <skipSteps> <lawIn> <lawSteps> <kBits>`

Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`), 100% pure-beta (ZERO eta).
-/
namespace Limb.Theory.BohmLoop
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify Limb.Recurrence
open Limb.Theory.WordMachines
open Limb.Theory.DecoratedChurch (parseBlc)

-- ============================================================================
-- Section 1: `GenIterF` — Erasing-Safe Church-`iterF` K-Cancellation (`Height.Stops`)
-- Closes `[0, 500M)` erasing survivors LID 347369505 & LID 347369553 (and all p >= 3).
-- ============================================================================
namespace GenIterF

structure Laws where
  f : Term
  h0 : Term
  p : Nat
  hp : 3 ≤ p
  hf : closed 0 f = true
  hh0 : closed 1 h0 = true
  lawF : ∀ x, HeadPlus (app f x) (app x (subst 0 x h0))
  lawH : ∀ a b c, HeadPlus (app (app (subst 0 a h0) b) c) (Nat.repeat (app a) p (KTerm c))

def H (L : Laws) (x : Term) : Term := subst 0 x L.h0

def iterF (L : Laws) : Nat → Term → Term
  | 0, x => x
  | k + 1, x => app L.f (iterF L k x)

theorem iterF_add (L : Laws) (a b : Nat) (x : Term) : iterF L a (iterF L b x) = iterF L (a + b) x := by
  induction a with | zero => simp [iterF] | succ a ih => simp only [iterF, Nat.succ_add, ih]
theorem iterF_steps (L : Laws) (k : Nat) {x y : Term} (s : Steps x y) : Steps (iterF L k x) (iterF L k y) := by
  induction k with | zero => exact s | succ k ih => exact ih.context (app L.f) Beta.right
theorem lawF_K (L : Laws) (x : Term) : Steps (app L.f (KTerm x)) x :=
  (L.lawF (KTerm x)).steps.trans (KTerm_step x (H L (KTerm x))).steps
theorem iterF_succ_inner (L : Laws) (k : Nat) (x : Term) : iterF L (k + 1) x = iterF L k (app L.f x) := by
  induction k with | zero => rfl | succ k ih => simp only [iterF]; exact congrArg (app L.f) ih
theorem iterF_K (L : Laws) (k : Nat) (x : Term) : Steps (iterF L (k + 1) (KTerm x)) (iterF L k x) := by
  rw [iterF_succ_inner]; exact iterF_steps L k (lawF_K L x)
theorem iterF_headForce (L : Laws) (k : Nat) (x : Term) : HeadForce (iterF L k x) x := by
  induction k with | zero => exact .refl x | succ k ih => exact ((L.lawF (iterF L k x)).headForce.trans (.appL _ _)).trans ih

def Rep (L : Laws) (m : Nat) (t : Term) : Prop :=
  ∀ u, Steps (app t u) (iterF L m u)

theorem rep_repeat (L : Laws) {m : Nat} {a : Term} (ha : Rep L m a) :
    ∀ k u, Steps (Nat.repeat (app a) k u) (iterF L (k * m) u)
  | 0, _ => by simp only [Nat.repeat, Nat.zero_mul, iterF]; exact .refl
  | k + 1, u => by
    simp only [Nat.repeat, Nat.succ_mul]
    have h1 : Steps (app a (Nat.repeat (app a) k u)) (app a (iterF L (k * m) u)) :=
      (rep_repeat L ha k u).context (app a) Beta.right
    have h2 : Steps (app a (iterF L (k * m) u)) (iterF L m (iterF L (k * m) u)) :=
      ha (iterF L (k * m) u)
    rw [iterF_add, Nat.add_comm] at h2
    exact h1.trans h2

theorem rep_F (L : Laws) : Rep L 1 L.f := fun _ => .refl

theorem rep_H (L : Laws) {m : Nat} {a : Term} (hm : 1 ≤ m) (ha : Rep L m a) (b : Term) :
    Rep L (L.p * m - 1) (app (H L a) b) := fun u => by
  have h1 : Steps (app (app (H L a) b) u) (Nat.repeat (app a) L.p (KTerm u)) := (L.lawH a b u).steps
  have h2 : Steps (Nat.repeat (app a) L.p (KTerm u)) (iterF L (L.p * m) (KTerm u)) :=
    rep_repeat L ha L.p (KTerm u)
  have h3 : 3 * 1 ≤ L.p * m := Nat.mul_le_mul L.hp hm
  have heq : L.p * m = (L.p * m - 1) + 1 := by omega
  rw [heq] at h2
  exact (h1.trans h2).trans (iterF_K L (L.p * m - 1) u)

theorem rep_FF (L : Laws) : Rep L (L.p - 1) (app L.f L.f) := fun u => by
  have h1 : Steps (app (app L.f L.f) u) (app (app L.f (H L L.f)) u) :=
    (L.lawF L.f).steps.context (fun t => app t u) Beta.left
  have h2 : Steps (app (app L.f (H L L.f)) u) (app (app (H L L.f) (H L (H L L.f))) u) :=
    (L.lawF (H L L.f)).steps.context (fun t => app t u) Beta.left
  have h3 : Steps (app (app (H L L.f) (H L (H L L.f))) u) (iterF L (L.p * 1 - 1) u) :=
    rep_H L (Nat.le_refl 1) (rep_F L) (H L (H L L.f)) u
  simpa [Nat.mul_one] using (h1.trans h2).trans h3

def tn (L : Laws) : Nat → Term
  | 0 => L.f
  | n + 1 => H L (app L.f (tn L n))

def mn (L : Laws) : Nat → Nat
  | 0 => L.p - 1
  | n + 1 => L.p * mn L n - 1

theorem mn_ge_two (L : Laws) : ∀ n, 2 ≤ mn L n
  | 0 => by have := L.hp; simp [mn]; omega
  | n + 1 => by
    have ih := mn_ge_two L n
    have hmul : 3 * 2 ≤ L.p * mn L n := Nat.mul_le_mul L.hp ih
    simp [mn]; omega

theorem rep_Ftn (L : Laws) : ∀ n, Rep L (mn L n) (app L.f (tn L n))
  | 0 => rep_FF L
  | n + 1 => fun u => by
    have ih := rep_Ftn L n
    have hge : 1 ≤ mn L n := Nat.le_trans (by decide) (mn_ge_two L n)
    have h1 : Steps (app (app L.f (tn L (n + 1))) u)
        (app (app (tn L (n + 1)) (H L (tn L (n + 1)))) u) :=
      (L.lawF (tn L (n + 1))).steps.context (fun t => app t u) Beta.left
    exact h1.trans (rep_H L hge ih (H L (tn L (n + 1))) u)

theorem chain_step (L : Laws) (n : Nat) :
    HeadStrict (app L.f (app L.f (tn L n))) (app L.f (app L.f (tn L (n + 1)))) := by
  have h1 : HeadStrict (app L.f (app L.f (tn L n)))
      (app (app L.f (tn L n)) (tn L (n + 1))) := (L.lawF (app L.f (tn L n))).headStrict
  have h2 : Steps (app (app L.f (tn L n)) (tn L (n + 1))) (iterF L (mn L n) (tn L (n + 1))) :=
    rep_Ftn L n (tn L (n + 1))
  have hge := mn_ge_two L n
  have heq : mn L n = (mn L n - 2) + 2 := by omega
  have h3 : HeadForce (iterF L (mn L n) (tn L (n + 1))) (app L.f (app L.f (tn L (n + 1)))) := by
    rw [heq, ← iterF_add]
    exact iterF_headForce L (mn L n - 2) (app L.f (app L.f (tn L (n + 1))))
  exact h1.trans_force ((HeadForce.of_steps h2).trans h3)

theorem noStops_F_FF (L : Laws) : NoStops (app L.f (app L.f L.f)) :=
  HeadStrict.noStops_chain (fun n => app L.f (app L.f (tn L n)))
    (fun n => ⟨n + 1, chain_step L n⟩) 0

theorem noStops_FFF (L : Laws) : NoStops (app (app L.f L.f) L.f) := by
  have h1 : Steps (app (app L.f L.f) L.f) (iterF L (L.p - 1) L.f) := rep_FF L L.f
  have hp := L.hp
  have heq : L.p - 1 = (L.p - 3) + 2 := by omega
  have h2 : HeadForce (iterF L (L.p - 1) L.f) (app L.f (app L.f L.f)) := by
    rw [heq, ← iterF_add]
    exact iterF_headForce L (L.p - 3) (app L.f (app L.f L.f))
  exact ((HeadForce.of_steps h1).trans h2).noStops (noStops_F_FF L)

def countAppVar0 : Term → Nat × Term
  | app (var 0) rest => let r := countAppVar0 rest; (r.1 + 1, r.2)
  | t => (0, t)

theorem countAppVar0_eq : ∀ t, Nat.repeat (app (var 0)) (countAppVar0 t).1 (countAppVar0 t).2 = t
  | var _ | lam _ => rfl
  | app (var 0) rest => by simp only [countAppVar0]; exact congrArg (app (var 0)) (countAppVar0_eq rest)
  | app (var (_ + 1)) _ | app (lam _) _ | app (app _ _) _ => rfl

theorem subst_repeat_var0 (k : Nat) (a : Term) :
    ∀ p u, subst k a (Nat.repeat (app (var k)) p u) = Nat.repeat (app a) p (subst k a u)
  | 0, _ => rfl
  | p + 1, u => by
    simp only [Nat.repeat, subst, Nat.lt_irrefl, ite_false, ite_true]
    exact congrArg (app a) (subst_repeat_var0 k a p u)

theorem subst_repeat_other {k : Nat} {a : Term} {j : Nat} (hlt : j < k) :
    ∀ p u, subst k a (Nat.repeat (app (var j)) p u) = Nat.repeat (app (var j)) p (subst k a u)
  | 0, _ => rfl
  | p + 1, u => by
    simp only [Nat.repeat, subst, hlt, ite_true]
    exact congrArg (app (var j)) (subst_repeat_other hlt p u)

def okIterFEntry (f : Term) : List Term → Bool
  | a :: b :: _ => a == f && b == f
  | [app f1 f2] => f1 == f && f2 == f
  | _ => false

def verifyIterF (t : Term) (cut outer inner : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match walkHead cut t with
  | none => false
  | some u =>
    let sp := splitApps u
    if !closed 0 sp.1 || !okIterFEntry sp.1 sp.2 then false
    else match walkHead outer (app sp.1 (var 0)) with
    | some (app (var 0) h0) =>
      if !closed 1 h0 then false
      else match walkHead inner (app (app h0 (var 1)) (var 2)) with
      | some rhs =>
        let pr := countAppVar0 rhs
        decide (3 ≤ pr.1) && (pr.2 == lam (var 3))
      | none => false
    | _ => false

theorem verifyIterF_sound {t : Term} {cut outer inner : Nat} (h : verifyIterF t cut outer inner = true) : ¬ HasNormalForm t := by
  unfold verifyIterF at h; split at h; · cases h
  rename_i hnz
  have houter : 0 < outer := by cases outer with | zero => simp at hnz | succ _ => omega
  have hinner : 0 < inner := by cases inner with | zero => simp at hnz | succ _ => omega
  cases hcut : walkHead cut t with
  | none => rw [hcut] at h; cases h
  | some u =>
    rw [hcut] at h; dsimp only at h; have hsp := splitApps_eq u
    generalize hspEq : splitApps u = sp at h hsp; rcases sp with ⟨f, args⟩; dsimp only at h hsp
    split at h; · cases h
    rename_i hchk_neg
    have hclf : closed 0 f = true := by cases hc : closed 0 f with | true => rfl | false => simp [hc] at hchk_neg
    have hEntry : okIterFEntry f args = true := by cases he : okIterFEntry f args with | true => rfl | false => simp [he] at hchk_neg
    cases hF : walkHead outer (app f (var 0)) with
    | none => rw [hF] at h; cases h
    | some v =>
      rw [hF] at h; cases v with
      | var _ | lam _ => cases h
      | app v1 h0 => cases v1 with
        | lam _ | app _ _ => cases h
        | var i => cases i with
          | succ _ => cases h
          | zero =>
            simp only [] at h; split at h; · cases h
            rename_i hclh_neg
            have hclh : closed 1 h0 = true := by cases hc : closed 1 h0 with | true => rfl | false => rw [hc] at hclh_neg; exact absurd rfl hclh_neg
            cases hH : walkHead inner (app (app h0 (var 1)) (var 2)) with
            | none => rw [hH] at h; cases h
            | some rhs =>
              rw [hH] at h; dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
              obtain ⟨hp3, htail⟩ := h
              have hrhs_eq : rhs = Nat.repeat (app (var 0)) (countAppVar0 rhs).1 (lam (var 3)) := by rw [← htail]; exact (countAppVar0_eq rhs).symm
              rw [hrhs_eq] at hH
              have hlawF : ∀ x, HeadPlus (app f x) (app x (subst 0 x h0)) := fun x => by
                simpa [subst, closed_subst (Nat.le_refl 0) hclf] using headPlus_subst (walkHead_plus houter hF) 0 x
              have hlawH : ∀ a b c, HeadPlus (app (app (subst 0 a h0) b) c) (Nat.repeat (app a) (countAppVar0 rhs).1 (KTerm c)) := fun a b c => by
                have s1 := headPlus_subst (walkHead_plus hinner hH) 2 (lift 0 (lift 0 c)); rw [subst_repeat_other (show 0 < 2 by omega)] at s1
                have s2 := headPlus_subst s1 1 (lift 0 b); rw [subst_repeat_other (show 0 < 1 by omega)] at s2
                have s3 := headPlus_subst s2 0 a; rw [subst_repeat_var0] at s3
                simp only [subst, Nat.lt_irrefl, ite_false, ite_true, show (1 : Nat) < 2 by omega,
                  closed_subst (show 1 ≤ 2 by omega) hclh, closed_subst (Nat.le_refl 1) hclh, lift_lift c (Nat.le_refl 0), sub_lift] at s3
                have hkterm : subst 1 (lift 0 a) (subst 2 (lift 0 (lift 0 b)) (lift 0 (lift 1 (lift 0 c)))) = lift 0 c := by
                  rw [lift_lift (lift 0 c) (Nat.zero_le 1), sub_lift, lift_lift c (Nat.zero_le 0), sub_lift]
                simpa [KTerm, hkterm] using s3
              let L : Laws := ⟨f, h0, (countAppVar0 rhs).1, hp3, hclf, hclh, hlawF, hlawH⟩
              have hno_u : NoStops u := by
                rw [← hsp]; cases args with
                | nil => cases hEntry
                | cons a rest => cases rest with
                  | nil => cases a with
                    | var _ | lam _ => cases hEntry
                    | app f1 f2 =>
                      simp only [okIterFEntry, Bool.and_eq_true, beq_iff_eq] at hEntry
                      rw [hEntry.1, hEntry.2]; exact noStops_F_FF L
                  | cons b rest' =>
                    simp only [okIterFEntry, Bool.and_eq_true, beq_iff_eq] at hEntry
                    rw [hEntry.1, hEntry.2]; exact (HeadForce.applyArgs (app (app f f) f) rest').noStops (noStops_FFF L)
              exact ((HeadForce.of_steps (walkHead_steps hcut)).noStops hno_u).noNormalForm

end GenIterF

-- ============================================================================
-- Section 2: `GenRB1B` — Generalized Erasing RigidBranch (`Recurrence.endless`)
-- Closes BLC 45 Row 1 (`\a. (\b. b b) (\b. b (\c. ((b (\d. c)) (b c)) a))`).
-- ============================================================================
namespace GenRB1B

structure Laws where
  nl : Nat
  f : Term
  h0 : Term
  p01 : Term
  rig : Term
  hf : closed nl f = true
  hh0 : closed (nl + 1) h0 = true
  hp01 : closed (nl + 2) p01 = true
  hrig : closed (nl + 2) rig = true
  lawF : ∀ x, Steps (app f x) (app x (subst nl x h0))
  lawH : ∀ x y, closed nl x = true → closed nl y = true →
    Steps (app (subst nl x h0) y)
      (app (app (app x (subst nl x (subst (nl + 1) y p01))) (app x y))
        (subst nl x (subst (nl + 1) y rig)))
  lawP : ∀ x y z, closed nl x = true → closed nl y = true →
    Steps (app (subst nl x (subst (nl + 1) y p01)) z) y
  lawR : ∀ x y, closed nl x = true → closed nl y = true →
    RB.NeutralStep (subst nl x (subst (nl + 1) y rig))

def H (L : Laws) (x : Term) : Term := subst L.nl x L.h0
def P (L : Laws) (x y : Term) : Term := subst L.nl x (subst (L.nl + 1) y L.p01)
def R (L : Laws) (x y : Term) : Term := subst L.nl x (subst (L.nl + 1) y L.rig)

theorem H_closed (L : Laws) {x : Term} (hx : closed L.nl x = true) : closed L.nl (H L x) = true :=
  closed_subst_drop L.hh0 hx
theorem P_closed (L : Laws) {x y : Term} (hx : closed L.nl x = true) (hy : closed L.nl y = true) :
    closed L.nl (P L x y) = true :=
  closed_subst_drop (closed_subst_drop L.hp01 (closed_mono (Nat.le_succ _) hy)) hx
theorem R_closed (L : Laws) {x y : Term} (hx : closed L.nl x = true) (hy : closed L.nl y = true) :
    closed L.nl (R L x y) = true :=
  closed_subst_drop (closed_subst_drop L.hrig (closed_mono (Nat.le_succ _) hy)) hx

def Hn (L : Laws) : Nat → Term
  | 0 => L.f
  | k + 1 => H L (Hn L k)

theorem Hn_closed (L : Laws) : ∀ k, closed L.nl (Hn L k) = true
  | 0 => L.hf
  | k + 1 => H_closed L (Hn_closed L k)

theorem PopsTo_P (L : Laws) {x y u : Term} {k : Nat}
    (hx : closed L.nl x = true) (hy : closed L.nl y = true)
    (hp : RB.PopsTo u k y) : RB.PopsTo u (k + 1) (P L x y) :=
  fun a => RB.PopsTo_of_steps (L.lawP x y a hx hy) hp

def chainQ (L : Laws) : Nat → Term → Term
  | 0, q => q
  | m + 1, q => chainQ L m (P L (Hn L m) q)

def chainArgs (L : Laws) : Nat → Term → List Term
  | 0, _ => []
  | m + 1, q => chainArgs L m (P L (Hn L m) q) ++ [app (Hn L m) q, R L (Hn L m) q]

theorem chainQ_closed (L : Laws) : ∀ m q, closed L.nl q = true → closed L.nl (chainQ L m q) = true
  | 0, _, hq => hq
  | m + 1, _, hq => chainQ_closed L m _ (P_closed L (Hn_closed L m) hq)

theorem chainQ_pops (L : Laws) {y : Term} :
    ∀ m k q, closed L.nl q = true → RB.PopsTo y k q → RB.PopsTo y (k + m) (chainQ L m q)
  | 0, _, _, _, hp => hp
  | m + 1, k, q, hq, hp => by
    have h1 := chainQ_pops L m (k + 1) (P L (Hn L m) q)
      (P_closed L (Hn_closed L m) hq) (PopsTo_P L (Hn_closed L m) hq hp)
    simpa [chainQ, Nat.add_assoc, Nat.add_comm 1 m] using h1

theorem chainArgs_length (L : Laws) : ∀ m q, (chainArgs L m q).length = 2 * m
  | 0, _ => rfl
  | m + 1, _ => by simp [chainArgs, chainArgs_length L m]; omega

theorem hn_unfold_chain (L : Laws) :
    ∀ m q xs, closed L.nl q = true →
      Steps (applyArgs (app (Hn L m) q) xs)
        (applyArgs (app L.f (chainQ L m q)) (chainArgs L m q ++ xs))
  | 0, _, _, _ => .refl
  | m + 1, q, xs, hq => by
    have s1 : Steps (applyArgs (app (H L (Hn L m)) q) xs)
        (applyArgs (app (Hn L m) (P L (Hn L m) q)) ([app (Hn L m) q, R L (Hn L m) q] ++ xs)) :=
      steps_applyArgs (L.lawH (Hn L m) q (Hn_closed L m) hq) xs
    have s2 := hn_unfold_chain L m (P L (Hn L m) q) ([app (Hn L m) q, R L (Hn L m) q] ++ xs)
      (P_closed L (Hn_closed L m) hq)
    simpa [Hn, chainQ, chainArgs, List.append_assoc] using s1.trans s2

theorem hn_pop_neutral (L : Laws) (m k : Nat) (q u : Term) (xs : List Term)
    (hq : closed L.nl q = true) (hp : RB.PopsTo u k q) (hle : k ≤ m + xs.length + 1)
    (hu : RB.NeutralStep u) : RB.NeutralStep (applyArgs (app (Hn L m) q) xs) := by
  have s1 := hn_unfold_chain L m q xs hq
  let q' := chainQ L m q
  let all := H L q' :: (chainArgs L m q ++ xs)
  have s2 : Steps (applyArgs (app L.f q') (chainArgs L m q ++ xs)) (applyArgs q' all) :=
    steps_applyArgs (L.lawF q') _
  have hlenA : all.length = 2 * m + xs.length + 1 := by simp [all, chainArgs_length]
  have hk : k + m ≤ all.length := by omega
  have hpop : Steps (applyArgs q' (all.take (k + m))) u :=
    RB.PopsTo_applyArgs (by rw [List.length_take_of_le hk]; exact chainQ_pops L m k q hq hp)
  have s3 : Steps (applyArgs q' all) (applyArgs u (all.drop (k + m))) := by
    have hsp : applyArgs q' all = applyArgs (applyArgs q' (all.take (k + m))) (all.drop (k + m)) := by
      rw [← applyArgs_append, List.take_append_drop]
    rw [hsp]; exact steps_applyArgs hpop _
  exact (hu.applyArgs _).of_steps ((s1.trans s2).trans s3)

def SafeY (L : Laws) (y : Term) : Prop :=
  ∀ a, closed L.nl a = true → RB.NeutralStep a → RB.NeutralStep (app y a)

theorem safeY_hn (L : Laws) (k : Nat) : SafeY L (Hn L k) :=
  fun _ ha hna => hn_pop_neutral L k 0 _ _ [] ha .refl (by omega) hna

theorem chainArgs_odd (L : Laws) :
    ∀ m q i, closed L.nl q = true → i < m →
      ∃ u, (chainArgs L m q)[2 * i + 1]? = some u ∧ closed L.nl u = true ∧ RB.NeutralStep u
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, q, i, hq, hi => by
    simp only [chainArgs]
    by_cases hlt : i < m
    · obtain ⟨u, hget, hcl, hnu⟩ := chainArgs_odd L m (P L (Hn L m) q) i (P_closed L (Hn_closed L m) hq) hlt
      have hidx : 2 * i + 1 < (chainArgs L m (P L (Hn L m) q)).length := by rw [chainArgs_length]; omega
      rw [List.getElem?_append_left hidx]
      exact ⟨u, hget, hcl, hnu⟩
    · have him : i = m := by omega
      subst him
      have hlen : (chainArgs L i (P L (Hn L i) q)).length = 2 * i := chainArgs_length L i _
      rw [List.getElem?_append_right (by omega), hlen]
      have hsub : 2 * i + 1 - 2 * i = 1 := by omega
      rw [hsub]
      exact ⟨R L (Hn L i) q, rfl, R_closed L (Hn_closed L i) hq, L.lawR (Hn L i) q (Hn_closed L i) hq⟩

theorem chainArgs_even (L : Laws) {y : Term} :
    ∀ m k q i, closed L.nl q = true → RB.PopsTo y k q → i < m →
      ∃ qi, (chainArgs L m q)[2 * i]? = some (app (Hn L i) qi) ∧
        closed L.nl qi = true ∧ RB.PopsTo y (k + (m - 1 - i)) qi
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, k, q, i, hq, hp, hi => by
    simp only [chainArgs]
    by_cases hlt : i < m
    · obtain ⟨qi, hget, hcl, hpi⟩ := chainArgs_even L m (k + 1) (P L (Hn L m) q) i
        (P_closed L (Hn_closed L m) hq) (PopsTo_P L (Hn_closed L m) hq hp) hlt
      have hidx : 2 * i < (chainArgs L m (P L (Hn L m) q)).length := by rw [chainArgs_length]; omega
      rw [List.getElem?_append_left hidx]
      exact ⟨qi, hget, hcl, by simpa [show k + 1 + (m - 1 - i) = k + (m - i) by omega] using hpi⟩
    · have him : i = m := by omega
      subst him
      have hlen : (chainArgs L i (P L (Hn L i) q)).length = 2 * i := chainArgs_length L i _
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      exact ⟨q, rfl, hq, by simpa using hp⟩

theorem hn_pop_to_elem (L : Laws) {y : Term} (hy : SafeY L y) (m k : Nat) (q a : Term)
    (hq : closed L.nl q = true) (hp : RB.PopsTo y k q)
    (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (helem : (chainArgs L m q)[k + m - 1]? = some a)
    (ha_cl : closed L.nl a = true) (ha_n : RB.NeutralStep a) :
    RB.NeutralStep (app (Hn L m) q) := by
  have s1 := hn_unfold_chain L m q [] hq
  simp only [List.append_nil] at s1
  let q' := chainQ L m q
  let args := chainArgs L m q
  let all := H L q' :: args
  have s2 : Steps (applyArgs (app L.f q') args) (applyArgs q' all) := steps_applyArgs (L.lawF q') args
  have hlenA : args.length = 2 * m := chainArgs_length L m q
  have hidx : k + m - 1 < args.length := by omega
  have hdrop : all.drop (k + m) = args.drop (k + m - 1) := by
    have : k + m = (k + m - 1) + 1 := by omega
    rw [this]; rfl
  have hget : args[k + m - 1] = a := by
    rw [List.getElem?_eq_getElem hidx] at helem; exact Option.some.inj helem
  have hcons : args.drop (k + m - 1) = a :: args.drop (k + m) := by
    rw [List.drop_eq_getElem_cons hidx, hget, show k + m - 1 + 1 = k + m by omega]
  have hpop : Steps (applyArgs q' (all.take (k + m))) y :=
    RB.PopsTo_applyArgs (by rw [List.length_take_of_le (by simp [all, hlenA]; omega)]; exact chainQ_pops L m k q hq hp)
  have s3 : Steps (applyArgs q' all) (applyArgs (app y a) (args.drop (k + m))) := by
    have hsp : applyArgs q' all = applyArgs (applyArgs q' (all.take (k + m))) (all.drop (k + m)) := by
      rw [← applyArgs_append, List.take_append_drop]
    rw [hsp, hdrop, hcons]
    exact steps_applyArgs hpop (a :: args.drop (k + m))
  exact ((hy a ha_cl ha_n).applyArgs _).of_steps ((s1.trans s2).trans s3)

theorem rb1b_diag (L : Laws) {y : Term} (hy : SafeY L y) (m : Nat) (q : Term)
    (hm : 1 ≤ m) (hq : closed L.nl q = true) (hp : RB.PopsTo y m q) :
    RB.NeutralStep (app (Hn L m) q) := by
  obtain ⟨u, hget, hcl, hnu⟩ := chainArgs_odd L m q (m - 1) hq (by omega)
  have hidx : 2 * (m - 1) + 1 = m + m - 1 := by omega
  rw [hidx] at hget
  exact hn_pop_to_elem L hy m m q u hq hp hm (Nat.le_refl m) hget hcl hnu

theorem rb1b_left_neutral (L : Laws) {y : Term} (hy : SafeY L y) (m : Nat) (q : Term)
    (hm : 1 ≤ m) (hq : closed L.nl q = true) (hp : RB.PopsTo y 1 q) :
    RB.NeutralStep (app (Hn L m) q) := by
  by_cases hodd : m % 2 = 1
  · obtain ⟨u, hget, hcl, hnu⟩ := chainArgs_odd L m q (m / 2) hq (by omega)
    have hidx : 2 * (m / 2) + 1 = 1 + m - 1 := by omega
    rw [hidx] at hget
    exact hn_pop_to_elem L hy m 1 q u hq hp (Nat.le_refl 1) hm hget hcl hnu
  · have hi_lt : m / 2 < m := by omega
    have hi_pos : 1 ≤ m / 2 := by omega
    obtain ⟨qi, hget, hcl, hpi⟩ := chainArgs_even L m 1 q (m / 2) hq hp hi_lt
    have hidx : 2 * (m / 2) = 1 + m - 1 := by omega
    rw [hidx] at hget
    have hpi' : RB.PopsTo y (m / 2) qi := by
      simpa [show 1 + (m - 1 - m / 2) = m / 2 by omega] using hpi
    have hna : RB.NeutralStep (app (Hn L (m / 2)) qi) := rb1b_diag L hy (m / 2) qi hi_pos hcl hpi'
    have hcl_a : closed L.nl (app (Hn L (m / 2)) qi) = true := by simp [closed, Hn_closed L (m / 2), hcl]
    exact hn_pop_to_elem L hy m 1 q (app (Hn L (m / 2)) qi) hq hp (Nat.le_refl 1) hm hget hcl_a hna

/-- State `(k, m)` denotes `Hn L (m + 1) (Hn L (k + 2))`. -/
def stateTerm (L : Laws) : Nat × Nat → Term
  | (k, m) => app (Hn L (m + 1)) (Hn L (k + 2))

theorem state_step_pos (L : Laws) (k m : Nat) :
    ∃ u r, Steps (stateTerm L (k, m + 1)) (app (app u (stateTerm L (k, m))) r) ∧
      Limb.Recurrence.Neutral u := by
  have s1 := L.lawH (Hn L (m + 1)) (Hn L (k + 2)) (Hn_closed L (m + 1)) (Hn_closed L (k + 2))
  obtain ⟨u, su, nu⟩ := rb1b_left_neutral L (safeY_hn L (k + 2)) (m + 1) _
    (Nat.succ_pos m) (P_closed L (Hn_closed L (m + 1)) (Hn_closed L (k + 2)))
    (PopsTo_P L (Hn_closed L (m + 1)) (Hn_closed L (k + 2)) .refl)
  exact ⟨u, R L (Hn L (m + 1)) (Hn L (k + 2)),
    s1.trans ((su.context (fun t => app t _) Beta.left).context (fun t => app t _) Beta.left), nu⟩

theorem hn_pop1_to_head (L : Laws) (m : Nat) (q y : Term) (hq : closed L.nl q = true) (hp : RB.PopsTo y 1 q) :
    ∃ rest, Steps (app (Hn L m) q) (applyArgs y rest) := by
  have s1 := hn_unfold_chain L m q [] hq; simp only [List.append_nil] at s1
  let q' := chainQ L m q; let all := H L q' :: chainArgs L m q
  have s2 : Steps (applyArgs (app L.f q') (chainArgs L m q)) (applyArgs q' all) := steps_applyArgs (L.lawF q') _
  have hlenA : all.length = 2 * m + 1 := by simp [all, chainArgs_length]
  have hpop : Steps (applyArgs q' (all.take (1 + m))) y :=
    RB.PopsTo_applyArgs (by rw [List.length_take_of_le (by omega)]; exact chainQ_pops L m 1 q hq hp)
  have s3 : Steps (applyArgs q' all) (applyArgs y (all.drop (1 + m))) := by
    rw [show applyArgs q' all = applyArgs (applyArgs q' (all.take (1 + m))) (all.drop (1 + m)) by rw [← applyArgs_append, List.take_append_drop]]
    exact steps_applyArgs hpop _
  exact ⟨all.drop (1 + m), (s1.trans s2).trans s3⟩

theorem needs_applyArgs {s u : Term} {d : Nat} (hu : Limb.Recurrence.Neutral u) (hn : Limb.Recurrence.Needs s d u) :
    ∀ (xs : List Term), Limb.Recurrence.Needs s (d + xs.length) (applyArgs u xs)
  | [] => by simpa [applyArgs] using hn
  | a :: xs => by
    simpa [applyArgs, Nat.add_assoc, Nat.add_comm 1 xs.length] using needs_applyArgs (.ap hu) (.funPart hu hn) xs

theorem state_step_zero (L : Laws) (k : Nat) :
    ∃ v d, Steps (stateTerm L (k, 0)) v ∧ Limb.Recurrence.Needs (stateTerm L (k + 1, k)) (d + 1) v := by
  let y := Hn L (k + 2); have hy_cl : closed L.nl y = true := Hn_closed L (k + 2)
  let q := app L.f y; have hq_cl : closed L.nl q = true := by simp [q, closed, L.hf, hy_cl]
  have s2 : Steps (app L.f (P L L.f y)) y := (L.lawF _).trans (L.lawP L.f y _ L.hf hy_cl)
  have s3 : Steps (stateTerm L (k, 0)) (app (app y q) (R L L.f y)) :=
    (L.lawH L.f y L.hf hy_cl).trans ((s2.context (fun t => app t q) Beta.left).context (fun t => app t _) Beta.left)
  have s4 := L.lawH (Hn L (k + 1)) q (Hn_closed L (k + 1)) hq_cl
  obtain ⟨rest, s5⟩ := hn_pop1_to_head L (k + 1) (P L (Hn L (k + 1)) q) q
    (P_closed L (Hn_closed L (k + 1)) hq_cl) (PopsTo_P L (Hn_closed L (k + 1)) hq_cl .refl)
  obtain ⟨u, r, s7, nu⟩ := state_step_pos L (k + 1) k
  have sHead := s5.trans (steps_applyArgs ((L.lawF y).trans s7) rest)
  let allRest := rest ++ [app (Hn L (k + 1)) q, R L (Hn L (k + 1)) q, R L L.f y]
  have sAll : Steps (stateTerm L (k, 0)) (applyArgs (app (app u (stateTerm L (k + 1, k))) r) allRest) := by
    have hb : Steps (app (app (app (app (Hn L (k + 1)) (P L (Hn L (k + 1)) q)) (app (Hn L (k + 1)) q)) (R L (Hn L (k + 1)) q)) (R L L.f y))
        (applyArgs (app (app u (stateTerm L (k + 1, k))) r) allRest) := by
      simpa [allRest, applyArgs_append, applyArgs] using
        ((sHead.context (fun t => app t (app (Hn L (k + 1)) q)) Beta.left).context (fun t => app t (R L (Hn L (k + 1)) q)) Beta.left).context (fun t => app t (R L L.f y)) Beta.left
    exact (s3.trans (s4.context (fun t => app t (R L L.f y)) Beta.left)).trans hb
  have hbase : Limb.Recurrence.Needs (stateTerm L (k + 1, k)) 2 (app (app u (stateTerm L (k + 1, k))) r) := .funPart (.ap nu) (.arg nu .here)
  have hneed := needs_applyArgs (.ap (.ap nu)) hbase allRest
  exact ⟨_, 1 + allRest.length, sAll, by simpa [show (1 + allRest.length) + 1 = 2 + allRest.length by omega] using hneed⟩

theorem state_noNormalForm (L : Laws) (s0 : Nat × Nat) : ¬ HasNormalForm (stateTerm L s0) := by
  apply Limb.Recurrence.endless (stateTerm L); intro ⟨k, m⟩; cases m with
  | zero => obtain ⟨v, d, sv, hv⟩ := state_step_zero L k; exact ⟨(k + 1, k), v, d, sv, hv⟩
  | succ m => obtain ⟨u, r, su, nu⟩ := state_step_pos L k m; exact ⟨(k, m), app (app u (stateTerm L (k, m))) r, 1, su, .funPart (.ap nu) (.arg nu .here)⟩

theorem noNormalForm_ff (L : Laws) : ¬ HasNormalForm (app L.f L.f) :=
  backwards ((L.lawF L.f).trans (L.lawF (H L L.f))) (state_noNormalForm L (0, 0))

def verifyRB1B (t : Term) (nl cut outer inner pop : Nat) : Bool :=
  if nl == 0 || outer == 0 || inner == 0 || pop == 0 || cut > 32 || outer > 32 || inner > 32 || pop > 32 then false
  else match stripLams nl t with
  | none => false
  | some body => match walkHead cut body with
    | some (app f f') =>
      if f == f' && closed nl f then
        match walkHead outer (app f (var nl)) with
        | some (app (var x0) h0) =>
          if x0 == nl && closed (nl + 1) h0 then
            match walkHead inner (app h0 (var (nl + 1))) with
            | some (app (app (app (var x1) p01) pad) rig) =>
              if x1 == nl && pad == app (var nl) (var (nl + 1)) && closed (nl + 2) p01
                  && closed (nl + 2) rig && isRigidHead nl rig then
                walkHead pop (app p01 (var (nl + 2))) == some (var (nl + 1))
              else false
            | _ => false
          else false
        | _ => false
      else false
    | _ => false

theorem verifyRB1B_sound {t : Term} {nl cut outer inner pop : Nat} (h : verifyRB1B t nl cut outer inner pop = true) : ¬ HasNormalForm t := by
  unfold verifyRB1B at h; split at h; · cases h
  cases hsl : stripLams nl t with
  | none => simp [hsl] at h
  | some body =>
    simp only [hsl] at h; cases hcut : walkHead cut body with
    | none => simp [hcut] at h
    | some u =>
      simp only [hcut] at h; cases u with
      | var _ | lam _ => simp at h
      | app f f' =>
        simp only [] at h; split at h
        · rename_i hfc; simp only [Bool.and_eq_true, beq_iff_eq] at hfc; obtain ⟨rfl, hfcl⟩ := hfc
          cases hout : walkHead outer (app f (var nl)) with
          | none => simp [hout] at h
          | some v =>
            simp only [hout] at h; cases v with
            | var _ | lam _ => simp at h
            | app x0t h0 => cases x0t with
              | lam _ | app _ _ => simp at h
              | var x0 =>
                simp only [] at h; split at h
                · rename_i hhc; simp only [Bool.and_eq_true, beq_iff_eq] at hhc; obtain ⟨hx0, hh0⟩ := hhc; subst hx0
                  cases hin : walkHead inner (app h0 (var (x0 + 1))) with
                  | none => simp [hin] at h
                  | some w =>
                    simp only [hin] at h; cases w with
                    | var _ | lam _ => simp at h
                    | app w1 rig => cases w1 with
                      | var _ | lam _ => simp at h
                      | app w2 pad => cases w2 with
                        | var _ | lam _ => simp at h
                        | app x1t p01 => cases x1t with
                          | lam _ | app _ _ => simp at h
                          | var x1 =>
                            simp only [] at h; split at h
                            · rename_i hpc; simp only [Bool.and_eq_true, beq_iff_eq] at hpc
                              obtain ⟨⟨⟨⟨hx1, hpad⟩, hp01⟩, hrig⟩, hrh⟩ := hpc; rw [hx1] at hin; subst hpad
                              have hpop : walkHead pop (app p01 (var (x0 + 2))) = some (var (x0 + 1)) := by simpa [beq_iff_eq] using h
                              let L : Laws := {
                                nl := x0, f := f, h0 := h0, p01 := p01, rig := rig, hf := hfcl, hh0 := hh0, hp01 := hp01, hrig := hrig
                                lawF := fun x => by simpa [subst, closed_subst (Nat.le_refl x0) hfcl] using steps_subst (walkHead_steps hout) x0 x
                                lawH := fun x y _ hy => by
                                  simpa [subst, show x0 < x0 + 1 by omega, closed_subst (Nat.le_refl (x0 + 1)) hh0, closed_subst (Nat.le_refl x0) hy] using
                                    steps_subst (steps_subst (walkHead_steps hin) (x0 + 1) y) x0 x
                                lawP := fun x y z _ hy => by
                                  have s := steps_subst (steps_subst (steps_subst (walkHead_steps hpop) (x0 + 2) (lift x0 (lift x0 z))) (x0 + 1) y) x0 x
                                  simp only [subst, Nat.lt_irrefl, ite_false, ite_true, show x0 + 1 < x0 + 2 by omega,
                                    closed_subst (Nat.le_refl (x0 + 2)) hp01, closed_subst (Nat.le_refl x0) hy] at s
                                  rw [lift_lift z (Nat.le_refl x0), sub_lift, sub_lift] at s; exact s
                                lawR := fun x y _ _ => by
                                  have aux : ∀ u k a, k ≥ x0 → isRigidHead x0 u = true → isRigidHead x0 (subst k a u) = true := by
                                    intro u; induction u with
                                    | var i => intro k a hge hi; simp only [isRigidHead, decide_eq_true_eq] at hi; simp [subst, show i < k by omega, isRigidHead, hi]
                                    | lam _ => intro _ _ _ hi; cases hi
                                    | app u1 u2 ih1 _ => intro k a hge hi; exact ih1 k a hge hi
                                  exact ⟨subst x0 x (subst (x0 + 1) y rig), .refl, isRigidHead_neutral (Nat.le_refl x0) (aux rig (x0 + 1) y (Nat.le_succ x0) hrh)⟩
                              }
                              exact stripLams_noNormalForm hsl (backwards (walkHead_steps hcut) (noNormalForm_ff L))
                            · cases h
                · cases h
        · cases h

end GenRB1B

-- ============================================================================
-- Section 2B: `GenIterF2` — Erasing `p = 2, K(b (K c))` K-Tower (`Recurrence.endless`)
-- Closes `[500M, 1B)` erasing survivors LID 977225505 & LID 977225553.
-- ============================================================================
namespace GenIterF2

structure Laws where
  f : Term
  h0 : Term
  hf : closed 0 f = true
  hh0 : closed 1 h0 = true
  lawF : ∀ x, Steps (app f x) (app x (subst 0 x h0))
  lawH : ∀ a b, Steps (app (subst 0 a h0) b)
    (lam (app (lift 0 a) (app (lift 0 a) (KTerm (app (lift 0 b) (KTerm (var 0)))))))

def H (L : Laws) (x : Term) : Term := subst 0 x L.h0
def iterF (L : Laws) : Nat → Term → Term | 0, x => x | k + 1, x => app L.f (iterF L k x)
def Kpow : Nat → Term → Term | 0, x => x | k + 1, x => KTerm (Kpow k x)

theorem closed_lift_ge {d k : Nat} {t : Term} (hle : d ≤ k) (h : closed d t = true) : lift k t = t := by
  induction t generalizing d k with
  | var i => simp only [closed, decide_eq_true_eq] at h; simp [lift, show i < k by omega]
  | lam b ih => simp only [closed] at h; exact congrArg lam (ih (Nat.succ_le_succ hle) h)
  | app f a ihf iha => simp only [closed, Bool.and_eq_true] at h; exact app_eq (ihf hle h.1) (iha hle h.2)

theorem iterF_add (L : Laws) (a b : Nat) (x : Term) : iterF L a (iterF L b x) = iterF L (a + b) x := by
  induction a with | zero => simp [iterF] | succ a ih => simp only [iterF, Nat.succ_add, ih]
theorem iterF_succ_in (L : Laws) (k : Nat) (x : Term) : iterF L (k + 1) x = iterF L k (app L.f x) := by
  induction k with | zero => rfl | succ k ih => exact congrArg (app L.f) ih
theorem iterF_steps (L : Laws) (k : Nat) {x y : Term} (s : Steps x y) : Steps (iterF L k x) (iterF L k y) := by
  induction k with | zero => exact s | succ k ih => exact ih.context (app L.f) Beta.right
theorem Kpow_add (a b : Nat) (x : Term) : Kpow a (Kpow b x) = Kpow (a + b) x := by
  induction a with | zero => simp [Kpow] | succ a ih => simp only [Kpow, Nat.succ_add, ih]
theorem Kpow_steps (k : Nat) {x y : Term} (s : Steps x y) : Steps (Kpow k x) (Kpow k y) := by
  induction k with | zero => exact s | succ k ih => exact (Limb.Theory.LambdaI.steps_lift ih 0).context lam Beta.body
theorem closed_iterF (L : Laws) (k : Nat) {x : Term} (hx : closed 0 x = true) : closed 0 (iterF L k x) = true := by
  induction k with | zero => exact hx | succ k ih => simp [iterF, closed, L.hf, ih]
theorem Kpow_needs (k : Nat) {x : Term} (hx : closed 0 x = true) : Limb.Recurrence.Needs x k (Kpow k x) := by
  induction k with
  | zero => exact .here
  | succ k ih =>
    have hcl : closed 0 (Kpow k x) = true := by
      clear ih; induction k with | zero => exact hx | succ m ihm => simp [Kpow, KTerm, closed, closed_lift_ge (Nat.zero_le 0) ihm, closed_mono (Nat.zero_le 1) ihm]
    simpa [Kpow, KTerm, closed_lift_ge (Nat.zero_le 0) hcl] using Limb.Recurrence.Needs.under ih
theorem lawF_K (L : Laws) (x : Term) : Steps (app L.f (KTerm x)) x :=
  (L.lawF (KTerm x)).trans (KTerm_step x (H L (KTerm x))).steps
theorem iterF_Kpow (L : Laws) (a b : Nat) (x : Term) : Steps (iterF L (a + b) (Kpow b x)) (iterF L a x) := by
  induction b with
  | zero => exact .refl
  | succ b ih => rw [show a + (b + 1) = (a + b) + 1 by omega, iterF_succ_in]; exact (iterF_steps L (a + b) (lawF_K L _)).trans ih

theorem lawH_app (L : Laws) (a b c : Term) : Steps (app (app (H L a) b) c) (app a (app a (KTerm (app b (KTerm c))))) := by
  have h1 := (L.lawH a b).context (fun t => app t c) Beta.left
  have h2 : Beta (app (lam (app (lift 0 a) (app (lift 0 a) (KTerm (app (lift 0 b) (KTerm (var 0))))))) c)
      (app a (app a (KTerm (app b (KTerm c))))) := by
    have hr : Beta _ (subst 0 c (app (lift 0 a) (app (lift 0 a) (KTerm (app (lift 0 b) (KTerm (var 0))))))) := .root
    have hk : subst 0 c (KTerm (app (lift 0 b) (KTerm (var 0)))) = KTerm (app b (KTerm c)) := by
      simp only [KTerm, subst, lift, Nat.lt_irrefl, ite_false, ite_true, show ¬ (2 < 2) by omega]
      rw [lift_lift b (Nat.zero_le 0), sub_lift, lift_lift c (Nat.zero_le 0)]
    simpa only [subst, sub_lift, hk] using hr
  exact h1.trans (.next h2 .refl)

theorem lawH_K (L : Laws) (a u d : Term) : Steps (app (app (H L a) (KTerm u)) d) (app a (app a (KTerm u))) :=
  (lawH_app L a (KTerm u) d).trans (((Kpow_steps 1 (KTerm_step u (KTerm d)).steps).context (app a) Beta.right).context (app a) Beta.right)

def KRep (L : Laws) (r : Nat) (t : Term) : Prop := ∀ u, Steps (app t u) (Kpow r (iterF L (r + 1) u))
theorem krep_aaK (L : Laws) {r : Nat} {a : Term} (ha : KRep L r a) (z : Term) :
    Steps (app a (app a (KTerm z))) (Kpow r (iterF L (r + 1) z)) := by
  have s1 : Steps (app a (KTerm z)) (Kpow r (iterF L r z)) := (ha (KTerm z)).trans (Kpow_steps r (iterF_Kpow L r 1 z))
  have s2 : Steps (app a (Kpow r (iterF L r z))) (Kpow r (iterF L (r + 1) z)) := by
    have h := (ha (Kpow r (iterF L r z))).trans (Kpow_steps r (by simpa [show 1 + r = r + 1 by omega] using iterF_Kpow L 1 r (iterF L r z)))
    simpa [iterF_add, show 1 + r = r + 1 by omega] using h
  exact (s1.context (app a) Beta.right).trans s2

theorem krep_FF (L : Laws) : KRep L 1 (app L.f L.f) := fun u => by
  let X := app (H L (H L L.f)) (KTerm u)
  have h1 := ((L.lawF L.f).trans (L.lawF (H L L.f))).context (fun t => app t u) Beta.left
  have h2 := (lawH_app L L.f (H L (H L L.f)) u).trans ((lawF_K L X).context (app L.f) Beta.right)
  have h3 := (L.lawF X).trans (lawH_K L (H L L.f) u (H L X))
  have h4 := L.lawH L.f (app (H L L.f) (KTerm u))
  have hfl : lift 0 L.f = L.f := closed_lift_ge (Nat.zero_le 0) L.hf
  have hHfl : lift 0 (H L L.f) = H L L.f := closed_lift_ge (Nat.zero_le 0) (closed_subst_drop L.hh0 L.hf)
  have hsub : Steps (app (app (H L L.f) (KTerm (lift 0 u))) (KTerm (var 0))) (app L.f (lift 0 u)) :=
    (lawH_K L L.f (lift 0 u) (KTerm (var 0))).trans ((lawF_K L (lift 0 u)).context (app L.f) Beta.right)
  have h5 : Steps (lam (app (lift 0 L.f) (app (lift 0 L.f) (KTerm (app (lift 0 (app (H L L.f) (KTerm u))) (KTerm (var 0)))))))
      (KTerm (app L.f (app L.f u))) := by
    have hl : lift 0 (app (H L L.f) (KTerm u)) = app (H L L.f) (KTerm (lift 0 u)) := by simp only [lift, hHfl, KTerm, lift_lift u (Nat.zero_le 0)]
    rw [hfl, hl]
    have s := ((((Kpow_steps 1 hsub).context (app L.f) Beta.right).context (app L.f) Beta.right).trans ((lawF_K L (app L.f (lift 0 u))).context (app L.f) Beta.right)).context lam Beta.body
    simpa [Kpow, KTerm, iterF, lift, hfl] using s
  exact (((h1.trans h2).trans h3).trans h4).trans h5

theorem krep_step (L : Laws) {r : Nat} {a : Term} (hr : 1 ≤ r) (ha : KRep L r a) :
    KRep L (r + 1) (app L.f (H L a)) := fun u => by
  let X := app (H L (H L a)) (KTerm u)
  have h1 := (((L.lawF (H L a)).context (fun t => app t u) Beta.left).trans (lawH_app L a (H L (H L a)) u)).trans (krep_aaK L ha X)
  have hFX : Steps (app L.f (app L.f X)) (app a (app a (KTerm (app a (app a (KTerm u)))))) := by
    have s1 := (L.lawF (app L.f X)).trans (((L.lawF X).trans (lawH_K L (H L a) u (H L X))).context (fun t => app t (H L (app L.f X))) Beta.left)
    have s2 := (lawH_app L a (app (H L a) (KTerm u)) (H L (app L.f X))).trans
      (((Kpow_steps 1 (lawH_K L a u (KTerm (H L (app L.f X))))).context (app a) Beta.right).context (app a) Beta.right)
    exact s1.trans s2
  have hinner : Steps (app a (app a (KTerm (app a (app a (KTerm u)))))) (Kpow r (iterF L (r + 2) u)) := by
    have s1 := ((Kpow_steps 1 (krep_aaK L ha u)).context (app a) Beta.right).context (app a) Beta.right
    have s2 : Steps (app a (Kpow (r + 1) (iterF L (r + 1) u))) (Kpow r (iterF L (r + 1) u)) :=
      (ha _).trans (Kpow_steps r (by simpa [Nat.zero_add, iterF] using iterF_Kpow L 0 (r + 1) (iterF L (r + 1) u)))
    have s3 : Steps (app a (Kpow r (iterF L (r + 1) u))) (Kpow r (iterF L (r + 2) u)) :=
      (ha _).trans (Kpow_steps r (by
        simpa [iterF_add, show 1 + r = r + 1 by omega, show 1 + (r + 1) = r + 2 by omega] using iterF_Kpow L 1 r (iterF L (r + 1) u)))
    exact (s1.trans (s2.context (app a) Beta.right)).trans s3
  have h2 : Steps (iterF L (r + 1) X) (KTerm (iterF L (r + 2) u)) := by
    rw [show r + 1 = (r - 1) + 2 by omega, ← iterF_add]
    have s := iterF_steps L (r - 1) (hFX.trans hinner)
    have ht : Kpow r (iterF L (r + 2) u) = Kpow (r - 1) (KTerm (iterF L (r + 2) u)) := by rw [show r = (r - 1) + 1 by omega, ← Kpow_add]; rfl
    rw [ht] at s; exact s.trans (by simpa [Nat.zero_add, iterF] using iterF_Kpow L 0 (r - 1) (KTerm (iterF L (r + 2) u)))
  have hkr : Kpow r (KTerm (iterF L (r + 2) u)) = Kpow (r + 1) (iterF L (r + 1 + 1) u) := Kpow_add r 1 (iterF L (r + 2) u)
  exact hkr ▸ h1.trans (Kpow_steps r h2)

def an (L : Laws) : Nat → Term | 0 => app L.f L.f | n + 1 => app L.f (H L (an L n))
theorem an_closed (L : Laws) : ∀ n, closed 0 (an L n) = true
  | 0 => by simp [an, closed, L.hf] | n + 1 => by simp [an, H, closed, L.hf, closed_subst_drop L.hh0 (an_closed L n)]
theorem an_krep (L : Laws) : ∀ n, KRep L (n + 1) (an L n)
  | 0 => krep_FF L | n + 1 => krep_step L (Nat.succ_pos n) (an_krep L n)
def stateTerm (L : Laws) : Nat × Nat → Term | (k, d) => iterF L (k + 1) (an L (k + d))
theorem noNormalForm_F_FF (L : Laws) : ¬ HasNormalForm (app L.f (app L.f L.f)) := by
  apply Limb.Recurrence.endless (stateTerm L) _ (0, 0)
  rintro ⟨k, d⟩; let n := k + d
  have s1 : Steps (stateTerm L (k, d)) (iterF L k (Kpow (n + 1) (stateTerm L (n, 1)))) := by
    change Steps (iterF L (k + 1) (an L n)) _; rw [iterF_succ_in]
    refine iterF_steps L k ((L.lawF (an L n)).trans ?_)
    simpa [H, stateTerm, an, iterF_succ_in, show n + 1 + 1 = (n + 1) + 1 by omega] using an_krep L n (H L (an L n))
  have s2 : Steps (iterF L k (Kpow (n + 1) (stateTerm L (n, 1)))) (Kpow (d + 1) (stateTerm L (n, 1))) := by
    have hk : Kpow (n + 1) (stateTerm L (n, 1)) = Kpow k (Kpow (d + 1) (stateTerm L (n, 1))) := by rw [Kpow_add]; exact congrArg (fun m => Kpow m _) (by omega)
    rw [hk]; simpa [Nat.zero_add, iterF] using iterF_Kpow L 0 k (Kpow (d + 1) (stateTerm L (n, 1)))
  exact ⟨(n, 1), Kpow (d + 1) (stateTerm L (n, 1)), d, s1.trans s2, Kpow_needs (d + 1) (closed_iterF L (n + 1) (an_closed L (n + 1)))⟩

theorem noNormalForm_FFF (L : Laws) : ¬ HasNormalForm (app (app L.f L.f) L.f) := by
  have hcl : closed 0 (app L.f (app L.f L.f)) = true := by simp [closed, L.hf]
  have hnf : ¬ HasNormalForm (lam (app L.f (app L.f L.f))) := stripLams_noNormalForm (n := 1) (by rfl) (noNormalForm_F_FF L)
  exact backwards (krep_FF L L.f) (by simpa [Kpow, KTerm, iterF, closed_lift_ge (Nat.zero_le 0) hcl] using hnf)

def verifyIterF2 (t : Term) (cut outer inner : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match walkHead cut t with
  | none => false
  | some u =>
    let sp := splitApps u
    if !closed 0 sp.1 || !(sp.2 == [sp.1, sp.1] || sp.2 == [app sp.1 sp.1]) then false
    else match walkHead outer (app sp.1 (var 0)) with
    | some (app (var 0) h0) =>
      if !closed 1 h0 then false
      else walkHead inner (app h0 (var 1)) == some (lam (app (var 1) (app (var 1) (lam (app (var 3) (lam (var 2)))))))
    | _ => false

theorem verifyIterF2_sound {t : Term} {cut outer inner : Nat} (h : verifyIterF2 t cut outer inner = true) : ¬ HasNormalForm t := by
  unfold verifyIterF2 at h; split at h; · cases h
  cases hcut : walkHead cut t with
  | none => simp [hcut] at h
  | some u =>
    simp only [hcut] at h; have hsp := splitApps_eq u
    generalize hspEq : splitApps u = sp at h hsp; rcases sp with ⟨f, args⟩; dsimp only at h hsp
    split at h; · cases h
    rename_i hchk; have hclf : closed 0 f = true := by cases hc : closed 0 f <;> simp_all
    have hent : args = [f, f] ∨ args = [app f f] := by
      simp only [hclf, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hchk
      by_cases h1 : args = [f, f]
      · exact Or.inl h1
      · by_cases h2 : args = [app f f]
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ hchk
    cases hF : walkHead outer (app f (var 0)) with
    | none => simp [hF] at h
    | some v =>
      simp only [hF] at h; cases v with
      | var _ | lam _ => cases h
      | app v1 h0 => cases v1 with
        | lam _ | app _ _ => cases h
        | var i => cases i with
          | succ _ => cases h
          | zero =>
            cases hclh : closed 1 h0 with
            | false => simp [hclh] at h
            | true =>
              simp only [hclh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have hH : walkHead inner (app h0 (var 1)) =
                  some (lam (app (var 1) (app (var 1) (lam (app (var 3) (lam (var 2))))))) := beq_iff_eq.mp h
              let L : Laws := {
                f := f, h0 := h0, hf := hclf, hh0 := hclh
                lawF := fun x => by simpa [subst, closed_subst (Nat.le_refl 0) hclf] using steps_subst (walkHead_steps hF) 0 x
                lawH := fun a b => by
                  have s := steps_subst (steps_subst (walkHead_steps hH) 1 (lift 0 b)) 0 a
                  have hb : subst 2 (lift 0 (lift 0 a)) (lift 0 (lift 0 (lift 0 b))) = lift 0 (lift 0 b) := by
                    rw [show lift 0 (lift 0 (lift 0 b)) = lift 2 (lift 0 (lift 0 b)) by
                      rw [congrArg (lift 0) (lift_lift b (Nat.zero_le 0)), lift_lift (lift 0 b) (Nat.zero_le 1)], sub_lift]
                  simp only [subst, Nat.lt_irrefl, ite_false, ite_true, show (1 : Nat) < 2 by omega,
                    show (2 : Nat) < 4 by omega, show (2 : Nat) < 3 by omega, closed_subst (Nat.le_refl 1) hclh, sub_lift, hb] at s
                  simpa [KTerm, lift] using s
              }
              exact backwards (walkHead_steps hcut) (by
                rw [← hsp]; rcases hent with rfl | rfl
                · exact noNormalForm_FFF L
                · exact noNormalForm_F_FF L)

end GenIterF2

-- ============================================================================
-- Section 3: Unified `BohmLoopCert`, Wire Tag `BBL`, & Live `#guard` Suite
-- ============================================================================
inductive BohmLoopCert where
  | iterF (cut outer inner : Nat)
  | iterF2 (cut outer inner : Nat)
  | rb1A (nl cut outer rigid inner pop : Nat)
  | rb1B (nl cut outer inner pop : Nat)
  | pairLoop (lamIdx fuel1 fuel2 : Nat)
  | multiPairLoop (preIn : Bool) (preSteps : Nat) (subPath : String)
      (skipRo : Bool) (skipSteps : Nat) (lawIn : Bool) (lawSteps : Nat) (kBits : String)

def parseBohmLoopCert (mode : String) (params : List String) : Option BohmLoopCert :=
  match mode, params with
  | "IF", [cutS, outS, inS] => do return .iterF (← cutS.toNat?) (← outS.toNat?) (← inS.toNat?)
  | "IF2", [cutS, outS, inS] => do return .iterF2 (← cutS.toNat?) (← outS.toNat?) (← inS.toNat?)
  | "RB1A", [nlS, cutS, outS, rigS, inS, popS] => do
    return .rb1A (← nlS.toNat?) (← cutS.toNat?) (← outS.toNat?) (← rigS.toNat?) (← inS.toNat?) (← popS.toNat?)
  | "RB1B", [nlS, cutS, outS, inS, popS] => do
    return .rb1B (← nlS.toNat?) (← cutS.toNat?) (← outS.toNat?) (← inS.toNat?) (← popS.toNat?)
  | "PL", [idxS, f1S, f2S] => do return .pairLoop (← idxS.toNat?) (← f1S.toNat?) (← f2S.toNat?)
  | "MPL", [preInS, preSS, subP, roS, skipSS, lawInS, lawSS, kBits] => do
    let pIn ← match preInS with | "0" => some false | "1" => some true | _ => none
    let ro ← match roS with | "0" => some false | "1" => some true | _ => none
    let lIn ← match lawInS with | "0" => some false | "1" => some true | _ => none
    return .multiPairLoop pIn (← preSS.toNat?) subP ro (← skipSS.toNat?) lIn (← lawSS.toNat?) kBits
  | _, _ => none

def verifyBohmLoopCert (t : Term) : BohmLoopCert → Bool
  | .iterF cut outer inner => GenIterF.verifyIterF t cut outer inner
  | .iterF2 cut outer inner => GenIterF2.verifyIterF2 t cut outer inner
  | .rb1A nl cut outer rigid inner pop => RB.verifyRB t nl cut outer rigid inner pop
  | .rb1B nl cut outer inner pop => GenRB1B.verifyRB1B t nl cut outer inner pop
  | .pairLoop lamIdx fuel1 fuel2 => BohmLoopWeak.verifyPairLoop t lamIdx fuel1 fuel2
  | .multiPairLoop preIn preS subP ro skipS lawIn lawS kBits =>
    BohmLoopMulti.verifyMultiHolePairLoop t preIn preS subP ro skipS lawIn lawS kBits

theorem verifyBohmLoopCert_sound {t : Term} {cert : BohmLoopCert}
    (h : verifyBohmLoopCert t cert = true) : ¬ HasNormalForm t := by
  cases cert with
  | iterF _ _ _ => exact GenIterF.verifyIterF_sound h
  | iterF2 _ _ _ => exact GenIterF2.verifyIterF2_sound h
  | rb1A _ _ _ _ _ _ => exact RB.verifyRB_sound h
  | rb1B _ _ _ _ _ => exact GenRB1B.verifyRB1B_sound h
  | pairLoop _ _ _ => exact BohmLoopWeak.verifyPairLoop_sound h
  | multiPairLoop _ _ _ _ _ _ _ _ => exact BohmLoopMulti.verifyMultiHolePairLoop_sound h

def verifyBohmLoopTerm (mode : String) (t : Term) (params : List String) : Bool :=
  match parseBohmLoopCert mode params with
  | none => false
  | some cert => verifyBohmLoopCert t cert

theorem verifyBohmLoopTerm_sound {mode : String} {t : Term} {params : List String}
    (h : verifyBohmLoopTerm mode t params = true) : ¬ HasNormalForm t := by
  unfold verifyBohmLoopTerm at h
  cases hp : parseBohmLoopCert mode params with
  | none => simp [hp] at h
  | some cert => simp [hp] at h; exact verifyBohmLoopCert_sound h

def verifyBlcBohmLoop (bits : String) (cert : BohmLoopCert) : Bool :=
  match parseBlc bits with
  | none => false
  | some t => verifyBohmLoopCert t cert

theorem verifyBlcBohmLoop_sound {bits : String} {cert : BohmLoopCert} {t : Term}
    (hp : parseBlc bits = some t)
    (hv : verifyBlcBohmLoop bits cert = true) : ¬ HasNormalForm t := by
  unfold verifyBlcBohmLoop at hv
  rw [hp] at hv
  exact verifyBohmLoopCert_sound hv

def verifyBlcBohmLoopLine (args : List String) : Bool :=
  match args with
  | "BBL" :: mode :: bits :: params =>
    match parseBlc bits with
    | none => false
    | some t => verifyBohmLoopTerm mode t params
  | _ => false

theorem verifyBlcBohmLoopLine_sound {args : List String}
    (h : verifyBlcBohmLoopLine args = true) :
    ∃ mode bits params t,
      args = "BBL" :: mode :: bits :: params ∧
      parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcBohmLoopLine at h
  split at h
  · rename_i mode bits params
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t =>
      simp [hp] at h
      exact ⟨mode, bits, params, t, rfl, hp, verifyBohmLoopTerm_sound h⟩
  · cases h

-- Live `#guard` verifications on REAL newly closed LIDs/BLCs + WM_Row1_RB + W_22/Mech-II!
#guard verifyBlcBohmLoop "01000101101010000110000001111001111001111000110" (.iterF 1 1 2) == true -- LID 347369505
#guard verifyBlcBohmLoop "01000110011010000110000001111001111001111000110" (.iterF 1 1 2) == true -- LID 347369553
#guard verifyBlcBohmLoop "000100011010000110000101011100011001110101110" (.rb1B 1 1 1 1 1) == true -- BLC 45 R1
#guard verifyBlcBohmLoop "00010001101000010110000101110001100111010110" (.rb1A 1 1 1 0 1 1) == true -- WM_Row1_RB
#guard verifyBlcBohmLoop "00000100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000111111111100111010101001110101001000000011110011101010" (.pairLoop 11 100 50) == true -- M2_W22_AL_Am_B (W_22)
#guard verifyBlcBohmLoop "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101010" (.pairLoop 11 100 50) == true -- M2_AL_AA_B
#guard verifyBlcBohmLoop "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101001000000011110011101010" (.pairLoop 11 100 50) == true -- M2_AL_AA_BB

-- Wire-line `BBL` `#guard`s across modes (`IF`, `IF2`, `RB1A`, `RB1B`, `PL`)
#guard verifyBlcBohmLoopLine ["BBL", "IF", "01000101101010000110000001111001111001111000110", "1", "1", "2"] == true
#guard verifyBlcBohmLoopLine ["BBL", "IF2", "01000101101010000110000001111001111000011110001110", "1", "1", "1"] == true -- LID 977225505
#guard verifyBlcBohmLoopLine ["BBL", "IF2", "01000110011010000110000001111001111000011110001110", "1", "1", "1"] == true -- LID 977225553
#guard verifyBlcBohmLoopLine ["BBL", "RB1A", "00010001101000010110000101110001100111010110", "1", "1", "1", "0", "1", "1"] == true
#guard verifyBlcBohmLoopLine ["BBL", "RB1B", "000100011010000110000101011100011001110101110", "1", "1", "1", "1", "1"] == true
#guard verifyBlcBohmLoopLine ["BBL", "PL", "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101010", "11", "100", "50"] == true

-- Negative controls (`== false`)
#guard verifyBlcBohmLoop "0010" (.iterF 1 1 2) == false && verifyBlcBohmLoop "0010" (.iterF2 1 1 1) == false -- I
#guard verifyBlcBohmLoop "0100000111001110100000011100111010" (.iterF 1 1 2) == false && verifyBlcBohmLoop "0100000111001110100000011100111010" (.iterF2 1 1 1) == false -- c2 c2
#guard verifyBlcBohmLoop "01000110100001100110000001100001011110101110" (.iterF 1 1 2) == false -- LID 421127865
#guard verifyBlcBohmLoop "000001000000011110011110000111110011110011101001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000111111110011101010011101001000000011110011101010" (.pairLoop 11 100 50) == false -- P_ALmB
#guard verifyBlcBohmLoop "0001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000100000001111001111000011111001111001110100111010100100000001111001110101001110101001110101001000000011110011101001000000011110011101010" (.pairLoop 11 100 50) == false -- R2_ALLALAB_BB

end Limb.Theory.BohmLoop

