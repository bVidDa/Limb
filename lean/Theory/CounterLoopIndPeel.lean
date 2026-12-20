import Verify
import Height
import Theory.SimpleTypes
import Theory.CounterLoopCore

/-!
`CounterLoopIndPeel.lean` — Exponential Inductive-Peel Counter Verifier (`BCL S4C/S4D/S4E`).

Complements `KrivineParam` (`BKP`) on exponential self-applying counters with
auxiliary cascades, K-cancellation, and ordered-identity peeling:
- Mode `S4C` (`AuxInd`): cascading aux-peel `x_n aux1 →* M`, `x_n aux2 →* aux1`, `x_n x_n →* aux1`.
- Mode `S4D` (`KCancelInd`): mutual K-cancellation `k ≤ m → x_k (K x_m) →* x_m`, `k < m → x_m (K x_k) aux →* x_k`.
- Mode `S4E` (`OrdIdInd`): ordered-identity self-app `p ≤ q → x_p x_q →* aux`, `p > q → x_p x_q →* x_q`.

Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms
only (`[propext, Classical.choice, Quot.sound]`), 100% pure-beta (zero eta).
-/
namespace Limb.Theory.CounterLoop.IndPeel
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify Limb.Theory.SimpleTypes Limb.Theory.CounterLoop
open Limb.Theory.WordMachines
private abbrev parseBlc := Limb.Theory.DecoratedChurch.parseBlc

-- ============================================================================
-- Section 1: Substitution Congruence & Commutation Helpers
-- ============================================================================

private theorem beta_lift_at {a b : Term} (hb : Beta a b) (k : Nat) :
    Beta (lift k a) (lift k b) := by
  induction hb generalizing k with
  | root =>
    simp only [lift]
    rw [lift_sub_hi _ _ (Nat.zero_le k)]
    exact .root
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
  | body _ ih => exact .body (ih (k + 1))

theorem beta_subst_arg (k : Nat) {a b : Term} (hb : Beta a b) (t : Term) :
    Steps (subst k a t) (subst k b t) := by
  induction t generalizing k a b with
  | var i =>
    simp only [subst]; split; exact .refl; split; exact .next hb .refl; exact .refl
  | lam body ih =>
    simp only [subst]
    exact (ih (k + 1) (beta_lift_at hb 0)).context lam Beta.body
  | app f u ihf ihu =>
    simp only [subst]
    exact ((ihf k hb).context (fun x => app x _) Beta.left).trans
      ((ihu k hb).context (app _) Beta.right)

theorem steps_subst_arg (k : Nat) {a b : Term} (hs : Steps a b) (t : Term) :
    Steps (subst k a t) (subst k b t) := by
  induction hs with
  | refl => exact .refl
  | next hb _ ih => exact (beta_subst_arg k hb t).trans ih

theorem subst_pull_next {k : Nat} {x : Term} (hx : closed k x = true) (a t : Term) :
    subst k x (subst (k + 1) a t) = subst k (subst k x a) (subst k x t) := by
  induction t generalizing k x a with
  | var i =>
    simp only [subst]
    rcases Nat.lt_trichotomy i k with hlt | heq | hgt
    · simp [subst, hlt, show i < k + 1 by omega]
    · subst i
      simp only [Nat.lt_succ_self, ↓reduceIte, subst, Nat.lt_irrefl]
      exact (closed_subst (Nat.le_refl k) hx).symm
    · rcases Nat.lt_trichotomy i (k + 1) with h1 | h2 | h3
      · omega
      · subst i
        simp [subst, show ¬ (k + 1 < k) by omega]
      · simp [subst, show ¬ (i < k + 1) by omega, show i ≠ k + 1 by omega,
              show ¬ (i < k) by omega, show i ≠ k by omega,
              show ¬ (i - 1 < k) by omega, show i - 1 ≠ k by omega]
  | lam b ih =>
    simp only [subst]
    congr 1
    rw [ih (closed_lift_succ hx), ← lift_sub_lo a x (Nat.zero_le k)]
  | app f u ihf ihu =>
    simp only [subst]
    exact app_eq (ihf hx a) (ihu hx a)

theorem subst0_subst1_subst2_pull {x y : Term}
    (hx : closed 0 x = true) (hy : closed 0 y = true) (a t : Term) :
    subst 0 x (subst 1 y (subst 2 a t)) =
      subst 0 (subst 0 x (subst 1 y a)) (subst 0 x (subst 1 y t)) := by
  have hy1 : closed 1 y = true := closed_mono (Nat.zero_le 1) hy
  rw [subst_pull_next hy1 a t, subst_pull_next hx (subst 1 y a) (subst 1 y t)]

-- ============================================================================
-- Section 2: Mode `AuxInd` (`S4C`: Cascading Aux-Peel)
-- ============================================================================

structure AuxCert where
  cut : Nat
  kOut0 : Nat
  kOut : Nat
  kA0 : Nat
  kAs : Nat
  kB1 : Nat
  kBs1 : Nat
  kBs2 : Nat
  kMA1 : Nat
  kA11 : Nat
  kA21 : Nat
  kC1 : Nat
  kCs1 : Nat
  kCs2 : Nat
  M : Term
  base : Term
  aux1 : Term
  aux2 : Term
  w0 : Term

def verifyAux (t : Term) (c : AuxCert) : Bool :=
  if !(closed 0 c.M && closed 0 c.base && closed 0 c.aux1 && closed 0 c.aux2 && closed 1 c.w0) ||
     c.kOut0 == 0 || c.kOut == 0 then false
  else
    let x1 := subst 0 c.base c.w0
    let entryOk := match walkHead c.cut t with
      | some u => hasHeadPrefix (app c.M c.base) u
      | none => false
    let out0Ok := walkHead c.kOut0 (app c.M c.base) == some (app c.M x1)
    let outOk := walkHead c.kOut (app c.M (var 0)) ==
      some (app (app (var 0) (app (var 0) (var 0))) c.w0)
    let a0Ok := walkLo c.kA0 (app c.base c.aux1) == some c.M
    let asOk := walkLo c.kAs (app c.w0 c.aux1) == some (app (var 0) c.aux1)
    let b1Ok := walkLo c.kB1 (app x1 c.aux2) == some c.aux1
    let bs1Ok := walkLo c.kBs1 (app c.w0 c.aux2) ==
      some (app c.aux2 (app (app c.aux2 (var 0)) c.aux1))
    let bs2Ok := walkLo c.kBs2 (app (app c.aux2 (var 0)) c.aux1) ==
      some (app (app (var 0) (app (app (var 0) c.aux1) c.aux1)) c.aux1)
    let ma1Ok := walkLo c.kMA1 (app c.M c.aux1) == some c.aux2
    let a11Ok := walkLo c.kA11 (app c.aux1 c.aux1) == some c.aux1
    let a21Ok := walkLo c.kA21 (app c.aux2 c.aux1) == some c.aux1
    let c1Ok := walkLo c.kC1 (app x1 x1) == some c.aux1
    let cs1Ok := walkLo c.kCs1 (app c.w0 c.w0) ==
      some (app c.w0 (app (app c.w0 (var 0)) c.aux1))
    let cs2Ok := walkLo c.kCs2 (app (app c.w0 (var 0)) c.aux1) ==
      some (app (app (var 0) (app (app (var 0) (var 0)) c.aux1)) c.aux1)
    entryOk && out0Ok && outOk && a0Ok && asOk && b1Ok && bs1Ok && bs2Ok &&
      ma1Ok && a11Ok && a21Ok && c1Ok && cs1Ok && cs2Ok

theorem verifyAux_sound {t : Term} {c : AuxCert} (hv : verifyAux t c = true) :
    ¬ HasNormalForm t := by
  unfold verifyAux at hv
  split at hv
  · cases hv
  · rename_i hpre
    dsimp only at hv
    have hcl : (closed 0 c.M && closed 0 c.base && closed 0 c.aux1 && closed 0 c.aux2 && closed 1 c.w0) = true := by
      revert hpre; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux1 <;>
        cases closed 0 c.aux2 <;> cases closed 1 c.w0 <;> simp
    have hM : closed 0 c.M = true := by revert hcl; cases closed 0 c.M <;> simp
    have haux1 : closed 0 c.aux1 = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux1 <;> simp
    have haux2 : closed 0 c.aux2 = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux1 <;> cases closed 0 c.aux2 <;> simp
    have hkOut0Pos : 0 < c.kOut0 := by
      have : c.kOut0 ≠ 0 := by intro h0; simp [hcl, h0] at hpre
      omega
    have hkOutPos : 0 < c.kOut := by
      have : c.kOut ≠ 0 := by intro h0; simp [hcl, h0] at hpre
      omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEntry, hOut0⟩, hOut⟩, hA0⟩, hAs⟩, hB1⟩, hBs1⟩, hBs2⟩, hMA1⟩, hA11⟩, hA21⟩, hC1⟩, hCs1⟩, hCs2⟩ := hv
    cases hcut : walkHead c.cut t with
    | none => rw [hcut] at hEntry; cases hEntry
    | some u =>
      rw [hcut] at hEntry
      let x : Nat → Term := fun n => Nat.rec c.base (fun _ acc => subst 0 acc c.w0) n
      have hA : ∀ n, Steps (app (x n) c.aux1) c.M := by
        intro n
        induction n with
        | zero => exact walkLo_steps hA0
        | succ n ih =>
          have hs := steps_subst (walkLo_steps hAs) 0 (x n)
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux1] at hs
          exact hs.trans ih
      have hB : ∀ n, Steps (app (x (n + 1)) c.aux2) c.aux1 := by
        intro n
        induction n with
        | zero => exact walkLo_steps hB1
        | succ n ih =>
          have s1 := steps_subst (walkLo_steps hBs1) 0 (x (n + 1))
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux1,
            closed_subst (Nat.le_refl 0) haux2] at s1
          have s2 := steps_subst (walkLo_steps hBs2) 0 (x (n + 1))
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux1,
            closed_subst (Nat.le_refl 0) haux2] at s2
          have t1 : Steps (app (app (x (n + 1)) c.aux1) c.aux1) c.aux2 :=
            ((hA (n + 1)).context (fun f => app f c.aux1) Beta.left).trans (walkLo_steps hMA1)
          have t2 : Steps (app (x (n + 1)) (app (app (x (n + 1)) c.aux1) c.aux1)) c.aux1 :=
            (t1.context (app (x (n + 1))) Beta.right).trans ih
          have t3 : Steps (app (app (x (n + 1)) (app (app (x (n + 1)) c.aux1) c.aux1)) c.aux1) c.aux1 :=
            (t2.context (fun f => app f c.aux1) Beta.left).trans (walkLo_steps hA11)
          exact s1.trans (((s2.trans t3).context (app c.aux2) Beta.right).trans (walkLo_steps hA21))
      have hC : ∀ n, Steps (app (x (n + 1)) (x (n + 1))) c.aux1 := by
        intro n
        induction n with
        | zero => exact walkLo_steps hC1
        | succ n ih =>
          have s1 := steps_subst (walkLo_steps hCs1) 0 (x (n + 1))
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux1] at s1
          have s2 := steps_subst (walkLo_steps hCs2) 0 (x (n + 1))
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux1] at s2
          have t1 : Steps (app (app (x (n + 1)) (x (n + 1))) c.aux1) c.aux1 :=
            (ih.context (fun f => app f c.aux1) Beta.left).trans (walkLo_steps hA11)
          have t2 : Steps (app (x (n + 1)) (app (app (x (n + 1)) (x (n + 1))) c.aux1)) c.M :=
            (t1.context (app (x (n + 1))) Beta.right).trans (hA (n + 1))
          have t3 : Steps (app (app (x (n + 1)) (app (app (x (n + 1)) (x (n + 1))) c.aux1)) c.aux1) c.aux2 :=
            (t2.context (fun f => app f c.aux1) Beta.left).trans (walkLo_steps hMA1)
          exact s1.trans (((s2.trans t3).context (app (x (n + 2))) Beta.right).trans (hB (n + 1)))
      have hchain : NoStops (app c.M c.base) :=
        HeadStrict.noStops_chain (fun n => app c.M (x n))
          (fun n => by
            refine ⟨n + 1, ?_⟩
            cases n with
            | zero => exact (walkHead_plus hkOut0Pos hOut0).headStrict
            | succ n =>
              have hout := headPlus_subst (walkHead_plus hkOutPos hOut) 0 (x (n + 1))
              simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM] at hout
              have hst1 : Steps (app (x (n + 1)) (app (x (n + 1)) (x (n + 1)))) c.M :=
                ((hC n).context (app (x (n + 1))) Beta.right).trans (hA (n + 1))
              have hst2 : Steps (app (app (x (n + 1)) (app (x (n + 1)) (x (n + 1)))) (x (n + 2)))
                  (app c.M (x (n + 2))) :=
                hst1.context (fun f => app f (x (n + 2))) Beta.left
              exact hout.headStrict.trans_force (HeadForce.of_steps hst2))
          0
      exact ((HeadForce.of_steps (walkHead_steps hcut)).trans (hasHeadPrefix_force hEntry)
        |>.noStops hchain).noNormalForm

-- ============================================================================
-- Section 3: Mode `KCancelInd` (`S4D`: Mutual K-Cancellation Counter)
-- ============================================================================

structure KCancelCert where
  cut : Nat
  kOut : Nat
  kBaseK : Nat
  kWK : Nat
  kWApp : Nat
  kWAux : Nat
  kAuxK : Nat
  kMAuxK : Nat
  M : Term
  aux : Term
  w0 : Term

def verifyKCancel (t : Term) (c : KCancelCert) : Bool :=
  if !(closed 0 c.M && closed 0 c.aux && closed 1 c.w0) || c.kOut == 0 then false
  else
    let k0 := lam (var 1)
    let k1 := lam (var 2)
    let entryOk := match walkHead c.cut t with
      | some u => hasHeadPrefix (app c.M c.M) u
      | none => false
    let outOk := walkHead c.kOut (app c.M (var 0)) == some (app (var 0) c.w0)
    let baseKOk := walkLo c.kBaseK (app c.M k0) == some (var 0)
    let wKOk := walkLo c.kWK (app c.w0 k1) == some (app (app (app (var 1) k0) c.aux) k1)
    let wAppOk := walkLo c.kWApp (app c.w0 (var 1)) ==
      some (app (app (app (app (var 1) k1) k0) c.aux) (var 1))
    let wAuxOk := walkLo c.kWAux (app c.w0 c.aux) == some c.aux
    let auxKOk := walkLo c.kAuxK (app (app c.aux k0) c.aux) == some (var 0)
    let mAuxKOk := walkLo c.kMAuxK (app (app (app c.M c.aux) (lam c.M)) c.aux) == some c.M
    entryOk && outOk && baseKOk && wKOk && wAppOk && wAuxOk && auxKOk && mAuxKOk

theorem verifyKCancel_sound {t : Term} {c : KCancelCert} (hv : verifyKCancel t c = true) :
    ¬ HasNormalForm t := by
  unfold verifyKCancel at hv
  split at hv
  · cases hv
  · rename_i hpre
    dsimp only at hv
    have hcl : (closed 0 c.M && closed 0 c.aux && closed 1 c.w0) = true := by
      revert hpre; cases closed 0 c.M <;> cases closed 0 c.aux <;> cases closed 1 c.w0 <;> simp
    have hM : closed 0 c.M = true := by revert hcl; cases closed 0 c.M <;> simp
    have haux : closed 0 c.aux = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.aux <;> simp
    have hw0 : closed 1 c.w0 = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.aux <;> cases closed 1 c.w0 <;> simp
    have hkOutPos : 0 < c.kOut := by
      have : c.kOut ≠ 0 := by intro h0; simp [hcl, h0] at hpre
      omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hEntry, hOut⟩, hBaseK⟩, hWK⟩, hWApp⟩, hWAux⟩, hAuxK⟩, hMAuxK⟩ := hv
    cases hcut : walkHead c.cut t with
    | none => rw [hcut] at hEntry; cases hEntry
    | some u =>
      rw [hcut] at hEntry
      let x : Nat → Term := fun n => Nat.rec c.M (fun _ acc => subst 0 acc c.w0) n
      have hxCl : ∀ n, closed 0 (x n) = true := by
        intro n; induction n with
        | zero => exact hM
        | succ _ ih => exact closed_subst_drop hw0 ih
      have hBaseK_of : ∀ y, closed 0 y = true → Steps (app c.M (lam y)) y := by
        intro y hy
        have hs := steps_subst (walkLo_steps hBaseK) 0 y
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM,
          closed_lift_eq (Nat.le_refl 0) hy] at hs
        exact hs
      have hAuxK_of : ∀ y, closed 0 y = true → Steps (app (app c.aux (lam y)) c.aux) y := by
        intro y hy
        have hs := steps_subst (walkLo_steps hAuxK) 0 y
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux,
          closed_lift_eq (Nat.le_refl 0) hy] at hs
        exact hs
      have hWAux_of : ∀ n, Steps (app (x (n + 1)) c.aux) c.aux := by
        intro n
        have hs := steps_subst (walkLo_steps hWAux) 0 (x n)
        simp only [subst, closed_subst (Nat.le_refl 0) haux] at hs
        exact hs
      have hWK_of : ∀ n y, closed 0 y = true →
          Steps (app (x (n + 1)) (lam y)) (app (app (app y (lam (x n))) c.aux) (lam y)) := by
        intro n y hy
        have hs := steps_subst (steps_subst (walkLo_steps hWK) 1 y) 0 (x n)
        have hw0_1 : subst 1 y c.w0 = c.w0 := closed_subst (Nat.le_refl 1) hw0
        have haux_1 : subst 1 y c.aux = c.aux := closed_subst (Nat.zero_le 1) haux
        have haux_0 : subst 0 (x n) c.aux = c.aux := closed_subst (Nat.le_refl 0) haux
        have hy_l : lift 0 y = y := closed_lift_eq (Nat.le_refl 0) hy
        have hy_0 : subst 0 (x n) y = y := closed_subst (Nat.le_refl 0) hy
        have hy_1 : subst 1 (x n) y = y := closed_subst (Nat.zero_le 1) hy
        have hxn_l : lift 0 (x n) = x n := closed_lift_eq (Nat.le_refl 0) (hxCl n)
        simp only [subst, ↓reduceIte, show (1 : Nat) < 1 + 1 by omega,
          show ¬ (2 < 2) by omega, show ¬ (1 < 1) by omega,
          hw0_1, haux_1, haux_0, hy_l, hy_0, hy_1, hxn_l] at hs
        exact hs
      have hWApp_of : ∀ n y, closed 0 y = true →
          Steps (app (x (n + 1)) y) (app (app (app (app y (lam y)) (lam (x n))) c.aux) y) := by
        intro n y hy
        have hs := steps_subst (steps_subst (walkLo_steps hWApp) 1 y) 0 (x n)
        have hw0_1 : subst 1 y c.w0 = c.w0 := closed_subst (Nat.le_refl 1) hw0
        have haux_1 : subst 1 y c.aux = c.aux := closed_subst (Nat.zero_le 1) haux
        have haux_0 : subst 0 (x n) c.aux = c.aux := closed_subst (Nat.le_refl 0) haux
        have hy_l : lift 0 y = y := closed_lift_eq (Nat.le_refl 0) hy
        have hy_0 : subst 0 (x n) y = y := closed_subst (Nat.le_refl 0) hy
        have hy_1 : subst 1 (x n) y = y := closed_subst (Nat.zero_le 1) hy
        have hxn_l : lift 0 (x n) = x n := closed_lift_eq (Nat.le_refl 0) (hxCl n)
        simp only [subst, ↓reduceIte, show (1 : Nat) < 1 + 1 by omega,
          show ¬ (2 < 2) by omega, show ¬ (1 < 1) by omega,
          hw0_1, haux_1, haux_0, hy_l, hy_0, hy_1, hxn_l] at hs
        exact hs
      have hmut : ∀ m, (∀ k, k < m → Steps (app (app (x m) (lam (x k))) c.aux) (x k)) ∧
          (∀ k, k ≤ m → Steps (app (x k) (lam (x m))) (x m)) := by
        intro m
        induction m with
        | zero =>
          refine ⟨fun k hk => by omega, fun k hk => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; exact hBaseK_of c.M hM
        | succ m ih =>
          have hgt : ∀ k, k < m + 1 → Steps (app (app (x (m + 1)) (lam (x k))) c.aux) (x k) := by
            intro k hk
            have s1 := (hWK_of m (x k) (hxCl k)).context (fun f => app f c.aux) Beta.left
            have s2 := (ih.2 k (by omega)).context
              (fun f => app (app (app f c.aux) (lam (x k))) c.aux) (fun h => Beta.left (Beta.left (Beta.left h)))
            cases m with
            | zero =>
              have hk0 : k = 0 := by omega
              subst hk0
              exact s1.trans (s2.trans (walkLo_steps hMAuxK))
            | succ m' =>
              have s3 := (hWAux_of m').context (fun f => app (app f (lam (x k))) c.aux)
                (fun h => Beta.left (Beta.left h))
              exact s1.trans (s2.trans (s3.trans (hAuxK_of (x k) (hxCl k))))
          have hle : ∀ k, k ≤ m + 1 → Steps (app (x k) (lam (x (m + 1)))) (x (m + 1)) := by
            intro k hk
            induction k with
            | zero => exact hBaseK_of (x (m + 1)) (hxCl (m + 1))
            | succ k ihk =>
              have s1 := hWK_of k (x (m + 1)) (hxCl (m + 1))
              have s2 := (hgt k (by omega)).context (fun f => app f (lam (x (m + 1)))) Beta.left
              exact s1.trans (s2.trans (ihk (by omega)))
          exact ⟨hgt, hle⟩
      have hpeel : ∀ k m, k < m → Steps (app (x k) (x m)) (app c.M (x m)) := by
        intro k m hkm
        induction k with
        | zero => exact .refl
        | succ k ihk =>
          have s1 := hWApp_of k (x m) (hxCl m)
          have s2 := ((hmut m).2 m (Nat.le_refl m)).context
            (fun f => app (app (app f (lam (x k))) c.aux) (x m)) (fun h => Beta.left (Beta.left (Beta.left h)))
          have s3 := ((hmut m).1 k (by omega)).context (fun f => app f (x m)) Beta.left
          exact s1.trans (s2.trans (s3.trans (ihk (by omega))))
      have hchain : NoStops (app c.M c.M) :=
        HeadStrict.noStops_chain (fun n => app c.M (x n))
          (fun n => by
            refine ⟨n + 1, ?_⟩
            have hout := headPlus_subst (walkHead_plus hkOutPos hOut) 0 (x n)
            simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM] at hout
            exact hout.headStrict.trans_force (HeadForce.of_steps (hpeel n (n + 1) (Nat.lt_succ_self n))))
          0
      exact ((HeadForce.of_steps (walkHead_steps hcut)).trans (hasHeadPrefix_force hEntry)
        |>.noStops hchain).noNormalForm

-- ============================================================================
-- Section 4: Mode `OrdIdInd` (`S4E`: Ordered-Identity Self-App Counter)
-- ============================================================================

structure OrdIdCert where
  cut : Nat
  kOut : Nat
  kWM : Nat
  kBase : Nat
  kWBase : Nat
  kWAux : Nat
  kAuxApp : Nat
  kWApp : Nat
  M : Term
  base : Term
  aux : Term
  w0 : Term

def verifyOrdId (t : Term) (c : OrdIdCert) : Bool :=
  if !(closed 0 c.M && closed 0 c.base && closed 0 c.aux && closed 1 c.w0) || c.kOut == 0 then false
  else
    let entryOk := match walkHead c.cut t with
      | some u => hasHeadPrefix (app (app c.M c.base) c.M) u
      | none => false
    let outOk := walkHead c.kOut (app c.M (var 0)) == some (app (app (var 0) (var 0)) c.w0)
    let wMOk := walkLo c.kWM (app c.w0 c.M) == some (app (app c.M (app c.M (var 0))) c.M)
    let baseOk := walkLo c.kBase (app c.base (var 0)) == some c.aux
    let wBaseOk := walkLo c.kWBase (app c.w0 c.base) == some c.base
    let wAuxOk := walkLo c.kWAux (app c.w0 c.aux) == some (app (var 0) c.aux)
    let auxAppOk := walkLo c.kAuxApp (app c.aux (var 0)) == some (var 0)
    let wAppOk := walkLo c.kWApp (app c.w0 (var 1)) ==
      some (app (app (var 1) (app (var 1) (var 0))) (var 1))
    entryOk && outOk && wMOk && baseOk && wBaseOk && wAuxOk && auxAppOk && wAppOk

theorem verifyOrdId_sound {t : Term} {c : OrdIdCert} (hv : verifyOrdId t c = true) :
    ¬ HasNormalForm t := by
  unfold verifyOrdId at hv
  split at hv
  · cases hv
  · rename_i hpre
    dsimp only at hv
    have hcl : (closed 0 c.M && closed 0 c.base && closed 0 c.aux && closed 1 c.w0) = true := by
      revert hpre; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux <;>
        cases closed 1 c.w0 <;> simp
    have hM : closed 0 c.M = true := by revert hcl; cases closed 0 c.M <;> simp
    have hbase : closed 0 c.base = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.base <;> simp
    have haux : closed 0 c.aux = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux <;> simp
    have hw0 : closed 1 c.w0 = true := by
      revert hcl; cases closed 0 c.M <;> cases closed 0 c.base <;> cases closed 0 c.aux <;>
        cases closed 1 c.w0 <;> simp
    have hkOutPos : 0 < c.kOut := by
      have : c.kOut ≠ 0 := by intro h0; simp [hcl, h0] at hpre
      omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hEntry, hOut⟩, hWM⟩, hBase⟩, hWBase⟩, hWAux⟩, hAuxApp⟩, hWApp⟩ := hv
    cases hcut : walkHead c.cut t with
    | none => rw [hcut] at hEntry; cases hEntry
    | some u =>
      rw [hcut] at hEntry
      let x : Nat → Term := fun n => Nat.rec c.base (fun _ acc => subst 0 acc c.w0) n
      have hxCl : ∀ n, closed 0 (x n) = true := by
        intro n; induction n with
        | zero => exact hbase
        | succ _ ih => exact closed_subst_drop hw0 ih
      have hBase_of : ∀ y, Steps (app c.base y) c.aux := by
        intro y
        have hs := steps_subst (walkLo_steps hBase) 0 y
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hbase,
          closed_subst (Nat.le_refl 0) haux] at hs
        exact hs
      have hAux_of : ∀ y, Steps (app c.aux y) y := by
        intro y
        have hs := steps_subst (walkLo_steps hAuxApp) 0 y
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux] at hs
        exact hs
      have hXAux : ∀ n, Steps (app (x n) c.aux) c.aux := by
        intro n; induction n with
        | zero => exact hBase_of c.aux
        | succ n ih =>
          have hs := steps_subst (walkLo_steps hWAux) 0 (x n)
          simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) haux] at hs
          exact hs.trans ih
      have hWBase_of : ∀ n, Steps (app (x (n + 1)) c.base) c.base := by
        intro n
        have hs := steps_subst (walkLo_steps hWBase) 0 (x n)
        simp only [subst, closed_subst (Nat.le_refl 0) hbase] at hs
        exact hs
      have hWApp_of : ∀ n y, closed 0 y = true →
          Steps (app (x (n + 1)) y) (app (app y (app y (x n))) y) := by
        intro n y hy
        have hs := steps_subst (steps_subst (walkLo_steps hWApp) 1 y) 0 (x n)
        have hw0_1 : subst 1 y c.w0 = c.w0 := closed_subst (Nat.le_refl 1) hw0
        have hy_0 : subst 0 (x n) y = y := closed_subst (Nat.le_refl 0) hy
        simp only [subst, ↓reduceIte, show ¬ (1 < 1) by omega, hw0_1, hy_0] at hs
        exact hs
      have hord : ∀ s p q, p + q ≤ s →
          (p ≤ q → Steps (app (x p) (x q)) c.aux) ∧
          (q < p → Steps (app (x p) (x q)) (x q)) := by
        intro s
        induction s with
        | zero =>
          intro p q hpq
          have hp0 : p = 0 := by omega
          have hq0 : q = 0 := by omega
          subst hp0; subst hq0
          exact ⟨fun _ => hBase_of c.base, fun h => by omega⟩
        | succ s ih =>
          intro p q hpq
          cases p with
          | zero => exact ⟨fun _ => hBase_of (x q), fun h => by omega⟩
          | succ p' =>
            cases q with
            | zero => exact ⟨fun h => by omega, fun _ => hWBase_of p'⟩
            | succ q' =>
              have hstep := hWApp_of p' (x (q' + 1)) (hxCl (q' + 1))
              constructor
              · intro hle
                have h1 := (ih (q' + 1) p' (by omega)).2 (by omega)
                have s1 := (h1.context (app (x (q' + 1))) Beta.right).context
                  (fun f => app f (x (q' + 1))) Beta.left
                have s2 := h1.context (fun f => app f (x (q' + 1))) Beta.left
                have s3 := (ih p' (q' + 1) (by omega)).1 (by omega)
                exact hstep.trans (s1.trans (s2.trans s3))
              · intro hgt
                have h1 := (ih (q' + 1) p' (by omega)).1 (by omega)
                have s1 := (h1.context (app (x (q' + 1))) Beta.right).context
                  (fun f => app f (x (q' + 1))) Beta.left
                have s2 := (hXAux (q' + 1)).context (fun f => app f (x (q' + 1))) Beta.left
                exact hstep.trans (s1.trans (s2.trans (hAux_of (x (q' + 1)))))
      have hMx : ∀ n, Steps (app c.M (x n)) (x (n + 1)) := by
        intro n
        have hout := steps_subst (walkHead_steps hOut) 0 (x n)
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM] at hout
        have hxx := (hord (n + n) n n (Nat.le_refl _)).1 (Nat.le_refl n)
        have s1 := hxx.context (fun f => app f (x (n + 1))) Beta.left
        exact hout.trans (s1.trans (hAux_of (x (n + 1))))
      have hchain : NoStops (app (app c.M c.base) c.M) :=
        HeadStrict.noStops_chain (fun n => app (app c.M (x n)) c.M)
          (fun n => by
            refine ⟨n + 1, ?_⟩
            have hout := headPlus_subst (walkHead_plus hkOutPos hOut) 0 (x n)
            simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM] at hout
            obtain ⟨v, hv, hvs⟩ := hout
            have houtM : HeadPlus (app (app c.M (x n)) c.M)
                (app (app (app (x n) (x n)) (x (n + 1))) c.M) :=
              ⟨app v c.M, .left hv, hvs.context (fun f => app f c.M) Beta.left⟩
            have hxx := (hord (n + n) n n (Nat.le_refl _)).1 (Nat.le_refl n)
            have s1 : Steps (app (app (app (x n) (x n)) (x (n + 1))) c.M) (app (x (n + 1)) c.M) :=
              (hxx.context (fun f => app (app f (x (n + 1))) c.M)
                (fun h => Beta.left (Beta.left h))).trans
                ((hAux_of (x (n + 1))).context (fun f => app f c.M) Beta.left)
            have s2 : Steps (app (x (n + 1)) c.M) (app (app c.M (app c.M (x n))) c.M) := by
              have hs := steps_subst (walkLo_steps hWM) 0 (x n)
              simp only [subst, Nat.lt_irrefl, ↓reduceIte, closed_subst (Nat.le_refl 0) hM] at hs
              exact hs
            have s3 : Steps (app (app c.M (app c.M (x n))) c.M) (app (app c.M (x (n + 1))) c.M) :=
              ((hMx n).context (app c.M) Beta.right).context (fun f => app f c.M) Beta.left
            exact houtM.headStrict.trans_force (HeadForce.of_steps (s1.trans (s2.trans s3))))
          0
      exact ((HeadForce.of_steps (walkHead_steps hcut)).trans (hasHeadPrefix_force hEntry)
        |>.noStops hchain).noNormalForm

-- ============================================================================
-- Section 5: Wire Parser (`BCL S4C|S4D|S4E <bits> ...`), Soundness & `#guard`s
-- ============================================================================

inductive IndPeelCert where
  | s4c (c : AuxCert)
  | s4d (c : KCancelCert)
  | s4e (c : OrdIdCert)

def parseIndPeelCert (mode : String) (rest : List String) : Option IndPeelCert :=
  match mode, rest with
  | "S4C", [cutS, ko0S, koS, ka0S, kasS, kb1S, kbs1S, kbs2S, kma1S, ka11S, ka21S, kc1S, kcs1S, kcs2S,
            mS, bS, a1S, a2S, wS] => do
    return .s4c {
      cut := ← cutS.toNat?, kOut0 := ← ko0S.toNat?, kOut := ← koS.toNat?,
      kA0 := ← ka0S.toNat?, kAs := ← kasS.toNat?, kB1 := ← kb1S.toNat?,
      kBs1 := ← kbs1S.toNat?, kBs2 := ← kbs2S.toNat?, kMA1 := ← kma1S.toNat?,
      kA11 := ← ka11S.toNat?, kA21 := ← ka21S.toNat?, kC1 := ← kc1S.toNat?,
      kCs1 := ← kcs1S.toNat?, kCs2 := ← kcs2S.toNat?,
      M := ← parseBlc mS, base := ← parseBlc bS, aux1 := ← parseBlc a1S,
      aux2 := ← parseBlc a2S, w0 := ← parseOpenBlc 1 wS
    }
  | "S4D", [cutS, koS, kbkS, kwkS, kwaS, kwxS, kaxS, kmxS, mS, axS, wS] => do
    return .s4d {
      cut := ← cutS.toNat?, kOut := ← koS.toNat?, kBaseK := ← kbkS.toNat?,
      kWK := ← kwkS.toNat?, kWApp := ← kwaS.toNat?, kWAux := ← kwxS.toNat?,
      kAuxK := ← kaxS.toNat?, kMAuxK := ← kmxS.toNat?,
      M := ← parseBlc mS, aux := ← parseBlc axS, w0 := ← parseOpenBlc 1 wS
    }
  | "S4E", [cutS, koS, kwmS, kbS, kwbS, kwxS, kxaS, kwaS, mS, bS, axS, wS] => do
    return .s4e {
      cut := ← cutS.toNat?, kOut := ← koS.toNat?, kWM := ← kwmS.toNat?,
      kBase := ← kbS.toNat?, kWBase := ← kwbS.toNat?, kWAux := ← kwxS.toNat?,
      kAuxApp := ← kxaS.toNat?, kWApp := ← kwaS.toNat?,
      M := ← parseBlc mS, base := ← parseBlc bS, aux := ← parseBlc axS,
      w0 := ← parseOpenBlc 1 wS
    }
  | _, _ => none

def verifyIndPeelTerm (mode : String) (t : Term) (rest : List String) : Bool :=
  match parseIndPeelCert mode rest with
  | none => false
  | some (.s4c c) => verifyAux t c
  | some (.s4d c) => verifyKCancel t c
  | some (.s4e c) => verifyOrdId t c

theorem verifyIndPeelTerm_sound {mode : String} {t : Term} {rest : List String}
    (h : verifyIndPeelTerm mode t rest = true) : ¬ HasNormalForm t := by
  unfold verifyIndPeelTerm at h
  cases hp : parseIndPeelCert mode rest with
  | none => simp [hp] at h
  | some cert =>
    simp only [hp] at h
    cases cert with
    | s4c _ => exact verifyAux_sound h
    | s4d _ => exact verifyKCancel_sound h
    | s4e _ => exact verifyOrdId_sound h

def verifyBlcIndPeelLine (args : List String) : Bool :=
  match args with
  | "BCL" :: mode :: bits :: rest =>
    match parseBlc bits with
    | none => false
    | some t => verifyIndPeelTerm mode t rest
  | _ => false

theorem verifyBlcIndPeelLine_sound {args : List String}
    (h : verifyBlcIndPeelLine args = true) :
    ∃ mode bits rest t,
      args = "BCL" :: mode :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcIndPeelLine at h
  split at h
  · rename_i mode bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t => simp [hp] at h; exact ⟨mode, bits, rest, t, rfl, hp, verifyIndPeelTerm_sound h⟩
  · cases h

-- Live `#guard`s on all 3 targets (`5278649517`, `15986962665`, `9613938741`):
#guard verifyBlcIndPeelLine [
  "BCL", "S4C", "0100011000110000101100110100001100101101100010",
  "1", "2", "1", "1", "3", "34", "1", "1", "4", "1", "4", "59", "1", "1",
  "000101100110100001100101101100010", "00000101100110100001100101101100010",
  "0010", "00011001011000100010", "0001100101101100010"
] == true

#guard verifyBlcIndPeelLine [
  "BCL", "S4D", "010001101000011000010101011000110001110001010",
  "1", "1", "2", "2", "1", "5", "2", "9",
  "00011000010101011000110001110001010", "0010", "00010101011000110001110001010"
] == true

#guard verifyBlcIndPeelLine [
  "BCL", "S4E", "010001011000001010000101101000010110011011010",
  "1", "1", "1", "1", "3", "3", "1", "1",
  "000101101000010110011011010", "000010", "0010", "00010110011011010"
] == true

-- Negative `#guard`s on normalizing controls (`I`, `c2 c2`, `523469097`, `558284841`):
#guard verifyBlcIndPeelLine ["BCL", "S4D", "0010", "1", "1", "2", "2", "1", "5", "2", "9", "00011000010101011000110001110001010", "0010", "00010101011000110001110001010"] == false
#guard verifyBlcIndPeelLine ["BCL", "S4E", "0100000111001110100000011100111010", "1", "1", "1", "1", "3", "3", "1", "1", "000101101000010110011011010", "000010", "0010", "00010110011011010"] == false
#guard verifyBlcIndPeelLine ["BCL", "S4C", "010001101000011000011100000011100111001111010", "1", "2", "1", "1", "3", "34", "1", "1", "4", "1", "4", "59", "1", "1", "000101100110100001100101101100010", "00000101100110100001100101101100010", "0010", "00011001011000100010", "0001100101101100010"] == false
#guard verifyBlcIndPeelLine ["BCL", "S4D", "010001101000011000011100111001100000011110001110", "1", "1", "2", "2", "1", "5", "2", "9", "00011000010101011000110001110001010", "0010", "00010101011000110001110001010"] == false

end Limb.Theory.CounterLoop.IndPeel
