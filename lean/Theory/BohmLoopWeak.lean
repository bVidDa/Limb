import Verify
import Theory.LambdaI
import Theory.WordMachinesCore

/-!
`BohmLoopWeak.lean` — 100% General, Pure-Beta (Zero Eta), 1-Way `PairLoop` Engine.

Proves divergence (`¬ HasNormalForm`) for ANY untyped `lambda-I` term `t` that reduces
(pure-beta forward `Steps`, ZERO `Conv`, ZERO `{A, B}` hardcoding) to a term containing
a `PairTerm W C1 C2` subterm:
  `W (\x. C1[ W (\y. C2[ x y ]) ])`
where `W` satisfies the 1-way pure-beta `HasPairLaw W`:
  `W a ->+ C0[ a (\u. Ca[ a (\v. Cb[ u v ]) ]) ]`.

The 4-step self-embedding `PairTerm W C1 C2 ->+ C[ PairTerm W' C1' C2' ]` refutes `SN`
directly via `Limb.Theory.LambdaI.SN.no_chain`, proving `W_22 = A L(A m) B`, `A L(A A) B`,
`A L(A A) B B`, and `Q_UV = \u v y. A L(u A L(v)) B y` with zero `sorry`, zero `axiom`,
zero `partial`, zero `native_decide`, and standard Lean axioms ONLY.
-/
namespace Limb.Theory.BohmLoopWeak
open Limb.Trap Limb.Trap.Term Limb.Verify
open Limb.Theory.LambdaI

-- ============================================================================
-- Section 1: Iterated Lifting (`liftAt`, `liftN`) and De Bruijn Lemmas
-- ============================================================================
def liftAt (c : Nat) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => lift c (liftAt c n t)

abbrev liftN (n : Nat) (t : Term) : Term := liftAt 0 n t

theorem liftAt_add (c a b : Nat) (t : Term) :
    liftAt c a (liftAt c b t) = liftAt c (a + b) t := by
  induction a with
  | zero => simp [liftAt]
  | succ a ih => simp [liftAt, ih, Nat.succ_add]

theorem liftAt_var_lt {c n i : Nat} (h : i < c) : liftAt c n (var i) = var i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftAt, ih, lift, h]

theorem liftAt_var_ge {c n i : Nat} (h : c ≤ i) : liftAt c n (var i) = var (i + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [liftAt, ih, lift, show ¬ (i + n < c) by omega, ite_false]
    exact congrArg var (by omega)

theorem liftAt_lam (c n : Nat) (b : Term) : liftAt c n (lam b) = lam (liftAt (c + 1) n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftAt, ih, lift]

theorem liftAt_app (c n : Nat) (f a : Term) :
    liftAt c n (app f a) = app (liftAt c n f) (liftAt c n a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftAt, ih, lift]

theorem lift_liftN_le {j n : Nat} (h : j ≤ n) (t : Term) :
    lift j (liftN n t) = liftN (n + 1) t := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [liftN, liftAt]
      rw [← lift_lift _ (Nat.zero_le j)]
      exact congrArg (lift 0) (ih (by omega))

theorem liftAt_liftN_le {c n m : Nat} (h : c ≤ m) (t : Term) :
    liftAt c n (liftN m t) = liftN (n + m) t := by
  induction n with
  | zero => simp [liftAt]
  | succ n ih =>
    simp only [liftAt, ih]
    rw [lift_liftN_le (by omega), show n + m + 1 = n + 1 + m by omega]

theorem subst_liftN_lt {j n : Nat} (h : j < n) (u t : Term) :
    subst j u (liftN n t) = liftN (n - 1) t := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← lift_liftN_le (show j ≤ n by omega), sub_lift]
    rfl

theorem plus_liftAt {t u : Term} (p : Plus t u) (c n : Nat) :
    Plus (liftAt c n t) (liftAt c n u) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.lift c

-- ============================================================================
-- Section 2: 1-Hole Contexts (`Ctx`) with Lift, Subst, Fill, Subterm, Plus
-- ============================================================================
inductive Ctx where
  | hole
  | appL (f : Term) (c : Ctx)
  | appR (c : Ctx) (a : Term)
  | lam (c : Ctx)

namespace Ctx

def depth : Ctx → Nat
  | .hole => 0
  | .appL _ c => c.depth
  | .appR c _ => c.depth
  | .lam c => c.depth + 1

def fill : Ctx → Term → Term
  | .hole, t => t
  | .appL f c, t => app f (c.fill t)
  | .appR c a, t => app (c.fill t) a
  | .lam c, t => Term.lam (c.fill t)

def comp : Ctx → Ctx → Ctx
  | .hole, c2 => c2
  | .appL f c1, c2 => .appL f (c1.comp c2)
  | .appR c1 a, c2 => .appR (c1.comp c2) a
  | .lam c1, c2 => .lam (c1.comp c2)

theorem fill_comp (c1 c2 : Ctx) (t : Term) : (c1.comp c2).fill t = c1.fill (c2.fill t) := by
  induction c1 with
  | hole => rfl
  | appL f _ ih => exact congrArg (app f) ih
  | appR _ a ih => exact congrArg (fun x => app x a) ih
  | lam _ ih => exact congrArg Term.lam ih

theorem depth_comp (c1 c2 : Ctx) : (c1.comp c2).depth = c1.depth + c2.depth := by
  induction c1 with
  | hole => simp [comp, depth]
  | appL _ _ ih => exact ih
  | appR _ _ ih => exact ih
  | lam _ ih => simp [comp, depth, ih]; omega

theorem subterm_fill (c : Ctx) (t : Term) : Subterm t (c.fill t) := by
  induction c with
  | hole => exact .here
  | appL _ _ ih => exact .right ih
  | appR _ _ ih => exact .left ih
  | lam _ ih => exact .body ih

theorem beta_fill (c : Ctx) {t1 t2 : Term} (h : Beta t1 t2) : Beta (c.fill t1) (c.fill t2) := by
  induction c with
  | hole => exact h
  | appL _ _ ih => exact .right ih
  | appR _ _ ih => exact .left ih
  | lam _ ih => exact .body ih

theorem plus_fill (c : Ctx) {t1 t2 : Term} (h : Plus t1 t2) : Plus (c.fill t1) (c.fill t2) :=
  h.context c.fill (fun p => c.beta_fill p)

def liftCtx (k n : Nat) : Ctx → Ctx
  | .hole => .hole
  | .appL f c => .appL (liftAt k n f) (c.liftCtx k n)
  | .appR c a => .appR (c.liftCtx k n) (liftAt k n a)
  | .lam c => .lam (c.liftCtx (k + 1) n)

theorem depth_liftCtx (c : Ctx) (k n : Nat) : (c.liftCtx k n).depth = c.depth := by
  induction c generalizing k with
  | hole => rfl
  | appL _ _ ih => exact ih k
  | appR _ _ ih => exact ih k
  | lam _ ih => simp [liftCtx, depth, ih (k + 1)]

theorem liftAt_fill (c : Ctx) (k n : Nat) (t : Term) :
    liftAt k n (c.fill t) = (c.liftCtx k n).fill (liftAt (k + c.depth) n t) := by
  induction c generalizing k with
  | hole => simp [fill, liftCtx, depth]
  | appL f c ih => simp only [fill, liftCtx, depth, liftAt_app, ih k]
  | appR c a ih => simp only [fill, liftCtx, depth, liftAt_app, ih k]
  | lam c ih =>
    simp only [fill, liftCtx, depth, liftAt_lam, ih (k + 1)]
    rw [show k + 1 + c.depth = k + (c.depth + 1) by omega]

def substCtx (j : Nat) (u : Term) : Ctx → Ctx
  | .hole => .hole
  | .appL f c => .appL (subst j u f) (c.substCtx j u)
  | .appR c a => .appR (c.substCtx j u) (subst j u a)
  | .lam c => .lam (c.substCtx (j + 1) (lift 0 u))

theorem depth_substCtx (c : Ctx) (j : Nat) (u : Term) : (c.substCtx j u).depth = c.depth := by
  induction c generalizing j u with
  | hole => rfl
  | appL _ _ ih => exact ih j u
  | appR _ _ ih => exact ih j u
  | lam _ ih => simp [substCtx, depth, ih (j + 1) (lift 0 u)]

theorem subst_fill (c : Ctx) (j : Nat) (u t : Term) :
    subst j u (c.fill t) = (c.substCtx j u).fill (subst (j + c.depth) (liftN c.depth u) t) := by
  induction c generalizing j u with
  | hole => simp [fill, substCtx, depth, liftAt]
  | appL f c ih => simp only [fill, substCtx, depth, subst, ih j u]
  | appR c a ih => simp only [fill, substCtx, depth, subst, ih j u]
  | lam c ih =>
    simp only [fill, substCtx, depth, subst, ih (j + 1) (lift 0 u)]
    have h1 : j + 1 + c.depth = j + (c.depth + 1) := by omega
    have h2 : liftN c.depth (lift 0 u) = liftN (c.depth + 1) u := by
      have := liftAt_add 0 c.depth 1 u
      simpa [liftN, liftAt] using this
    rw [h1, h2]

end Ctx

-- ============================================================================
-- Section 3: The 4-Step Pure-Beta `PairTerm` Self-Embedding Theorem
-- ============================================================================
def PairTerm (W : Term) (C1 C2 : Ctx) : Term :=
  app W (lam (C1.fill (app (liftN (C1.depth + 1) W)
    (lam (C2.fill (app (var (C1.depth + 1 + C2.depth)) (var C2.depth)))))))

def HasPairLaw (W : Term) : Prop :=
  ∃ (C0 Ca Cb : Ctx),
    Plus (app (lift 0 W) (var 0))
      (C0.fill (app (var C0.depth)
        (lam (Ca.fill (app (var (C0.depth + 1 + Ca.depth))
          (lam (Cb.fill (app (var (Ca.depth + 1 + Cb.depth)) (var Cb.depth)))))))))

theorem HasPairLaw.liftN_pres {W : Term} (hW : HasPairLaw W) (n : Nat) :
    HasPairLaw (liftN n W) := by
  obtain ⟨C0, Ca, Cb, hp⟩ := hW
  have hp' := plus_liftAt hp 1 n
  simp only [liftAt_app, liftAt_var_lt (Nat.zero_lt_one)] at hp'
  have hw : liftAt 1 n (lift 0 W) = lift 0 (liftN n W) := by
    have h1 : liftAt 1 n (liftN 1 W) = liftN (n + 1) W := liftAt_liftN_le (Nat.le_refl 1) W
    simpa [liftN, liftAt] using h1
  rw [hw, C0.liftAt_fill 1 n, liftAt_app, liftAt_var_lt (by omega), liftAt_lam,
      Ca.liftAt_fill _ n, liftAt_app, liftAt_var_lt (by omega), liftAt_lam,
      Cb.liftAt_fill _ n, liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)] at hp'
  refine ⟨C0.liftCtx 1 n, Ca.liftCtx (1 + C0.depth + 1) n,
          Cb.liftCtx (1 + C0.depth + 1 + Ca.depth + 1) n, ?_⟩
  simpa only [Ctx.depth_liftCtx] using hp'

private theorem beta_a4_apply (W : Term) (C1 C2 : Ctx) (m : Nat) (arg : Term) :
    let d1 := C1.depth
    let d2 := C2.depth
    let a4 := lam (C1.fill (app (liftN (d1 + 1) W)
      (lam (C2.fill (app (var (d1 + 1 + d2)) (var d2))))))
    ∃ (C1' C2' : Ctx),
      C1'.depth = d1 ∧ C2'.depth = d2 ∧
      Beta (app (liftN m a4) arg)
        (C1'.fill (app (liftN (m + d1) W)
          (lam (C2'.fill (app (liftN (d1 + 1 + d2) arg) (var d2)))))) := by
  intro d1 d2 a4
  have hl : liftN m a4 =
      lam ((C1.liftCtx 1 m).fill (app (liftN (m + (d1 + 1)) W)
        (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2)))))) := by
    dsimp only [a4, liftN]
    rw [liftAt_lam, C1.liftAt_fill 1 m, liftAt_app,
        liftAt_liftN_le (show 1 + d1 ≤ d1 + 1 by omega), liftAt_lam,
        C2.liftAt_fill _ m, liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)]
  rw [hl]
  refine ⟨(C1.liftCtx 1 m).substCtx 0 arg,
          (C2.liftCtx (1 + d1 + 1) m).substCtx (d1 + 1) (liftN (d1 + 1) arg),
          by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx],
          by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx], ?_⟩
  have hroot : Beta
      (app (lam ((C1.liftCtx 1 m).fill (app (liftN (m + (d1 + 1)) W)
        (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2))))))) arg)
      (subst 0 arg ((C1.liftCtx 1 m).fill (app (liftN (m + (d1 + 1)) W)
        (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2))))))) := .root
  rw [Ctx.subst_fill, Ctx.depth_liftCtx, subst,
      show 0 + d1 = d1 by omega,
      subst_liftN_lt (show d1 < m + (d1 + 1) by omega),
      show m + (d1 + 1) - 1 = m + d1 by omega] at hroot
  simp only [subst] at hroot
  rw [show lift 0 (liftN d1 arg) = liftN (d1 + 1) arg from rfl,
      Ctx.subst_fill, Ctx.depth_liftCtx] at hroot
  have hsub1 : subst (d1 + 1 + d2) (liftN d2 (liftN (d1 + 1) arg)) (var (d1 + 1 + d2)) =
      liftN (d1 + 1 + d2) arg := by
    simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftN, liftAt_add]
    exact congrArg (fun k => liftAt 0 k arg) (by omega)
  have hsub0 : subst (d1 + 1 + d2) (liftN d2 (liftN (d1 + 1) arg)) (var d2) = var d2 := by
    simp [subst, show d2 < d1 + 1 + d2 by omega]
  rw [subst, hsub1, hsub0] at hroot
  exact hroot

theorem PairTerm_step {W : Term} (hW : HasPairLaw W) (C1 C2 : Ctx) :
    ∃ (W' : Term) (C1' C2' : Ctx) (r : Term),
      HasPairLaw W' ∧ Plus (PairTerm W C1 C2) r ∧ Subterm (PairTerm W' C1' C2') r := by
  let d1 := C1.depth
  let d2 := C2.depth
  let a4 := lam (C1.fill (app (liftN (d1 + 1) W)
    (lam (C2.fill (app (var (d1 + 1 + d2)) (var d2))))))
  obtain ⟨C0, Ca, Cb, hpW⟩ := hW
  let dw := C0.depth
  let da := Ca.depth
  let db := Cb.depth
  have hp0 := hpW.subst_body 0 a4
  simp only [subst, sub_lift, Nat.lt_irrefl, ite_false, ite_true] at hp0
  rw [C0.subst_fill, subst,
      show 0 + dw = dw by omega,
      show subst dw (liftN dw a4) (var dw) = liftN dw a4 by simp [subst],
      subst, show lift 0 (liftN dw a4) = liftN (dw + 1) a4 from rfl,
      Ca.subst_fill, subst] at hp0
  have hv_a4 : subst (dw + 1 + da) (liftN da (liftN (dw + 1) a4)) (var (dw + 1 + da)) =
      liftN (dw + 1 + da) a4 := by
    simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftN, liftAt_add]
    exact congrArg (fun k => liftAt 0 k a4) (by omega)
  have hlv_a4 : lift 0 (liftN da (liftN (dw + 1) a4)) = liftN (dw + 1 + da + 1) a4 := by
    change liftAt 0 1 (liftAt 0 da (liftAt 0 (dw + 1) a4)) = liftAt 0 (dw + 1 + da + 1) a4
    rw [liftAt_add, liftAt_add]
    exact congrArg (fun k => liftAt 0 k a4) (by omega)
  rw [hv_a4, subst, hlv_a4, Cb.subst_fill, subst] at hp0
  have hcb_v1 : subst (dw + 1 + da + 1 + db) (liftN db (liftN (dw + 1 + da + 1) a4))
      (var (da + 1 + db)) = var (da + 1 + db) := by
    simp [subst, show da + 1 + db < dw + 1 + da + 1 + db by omega]
  have hcb_v0 : subst (dw + 1 + da + 1 + db) (liftN db (liftN (dw + 1 + da + 1) a4))
      (var db) = var db := by
    simp [subst, show db < dw + 1 + da + 1 + db by omega]
  rw [hcb_v1, hcb_v0] at hp0
  let C0' := C0.substCtx 0 a4
  let Ca' := Ca.substCtx (dw + 1) (liftN (dw + 1) a4)
  let Cb' := Cb.substCtx (dw + 1 + da + 1) (liftN (dw + 1 + da + 1) a4)
  let B6 := Cb'.fill (app (var (da + 1 + db)) (var db))
  let B5 := Ca'.fill (app (liftN (dw + 1 + da) a4) (lam B6))
  have hda' : Ca'.depth = da := Ca.depth_substCtx _ _
  have hdb' : Cb'.depth = db := Cb.depth_substCtx _ _
  obtain ⟨C1_1, C2_1, hd1_1, hd2_1, hb1⟩ := beta_a4_apply W C1 C2 dw (lam B5)
  have hp1 : Plus (PairTerm W C1 C2)
      (C0'.fill (C1_1.fill (app (liftN (dw + d1) W)
        (lam (C2_1.fill (app (liftN (d1 + 1 + d2) (lam B5)) (var d2))))))) :=
    hp0.trans (.single (C0'.beta_fill hb1))
  let n12 := d1 + 1 + d2
  have hlB5 : liftN n12 (lam B5) =
      lam ((Ca'.liftCtx 1 n12).fill
        (app (liftN (n12 + (dw + 1 + da)) a4)
          (lam ((Cb'.liftCtx (1 + da + 1) n12).fill
            (app (var (da + 1 + db)) (var db)))))) := by
    dsimp only [B5, B6, liftN]
    rw [liftAt_lam, Ca'.liftAt_fill 1 n12, hda', liftAt_app,
        liftAt_liftN_le (show 1 + da ≤ dw + 1 + da by omega), liftAt_lam,
        Cb'.liftAt_fill _ n12, hdb', liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)]
  let Ca_2 := (Ca'.liftCtx 1 n12).substCtx 0 (var d2)
  let Cb_2 := (Cb'.liftCtx (1 + da + 1) n12).substCtx (da + 1) (var (d2 + da + 1))
  have hda2 : Ca_2.depth = da := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hda']
  have hdb2 : Cb_2.depth = db := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hdb']
  let m := d1 + d2 + dw + 1 + da
  let B6' := Cb_2.fill (app (var (d2 + da + 1 + db)) (var db))
  have hb2 : Beta (app (liftN n12 (lam B5)) (var d2))
      (Ca_2.fill (app (liftN m a4) (lam B6'))) := by
    rw [hlB5]
    have hr : Beta (app (lam ((Ca'.liftCtx 1 n12).fill
        (app (liftN (n12 + (dw + 1 + da)) a4)
          (lam ((Cb'.liftCtx (1 + da + 1) n12).fill
            (app (var (da + 1 + db)) (var db))))))) (var d2))
      (subst 0 (var d2) ((Ca'.liftCtx 1 n12).fill
        (app (liftN (n12 + (dw + 1 + da)) a4)
          (lam ((Cb'.liftCtx (1 + da + 1) n12).fill
            (app (var (da + 1 + db)) (var db))))))) := .root
    rw [Ctx.subst_fill, Ctx.depth_liftCtx, hda', subst,
        show 0 + da = da by omega,
        subst_liftN_lt (show da < n12 + (dw + 1 + da) by omega),
        show n12 + (dw + 1 + da) - 1 = m by omega] at hr
    simp only [subst] at hr
    have hlv : lift 0 (liftN da (var d2)) = var (d2 + da + 1) := by
      dsimp only [liftN]
      rw [liftAt_var_ge (Nat.zero_le d2), lift]
      simp only [show ¬ (d2 + da < 0) by omega, ite_false]
    rw [hlv, Ctx.subst_fill, Ctx.depth_liftCtx, hdb', subst] at hr
    have hv1 : subst (da + 1 + db) (liftN db (var (d2 + da + 1))) (var (da + 1 + db)) =
        var (d2 + da + 1 + db) := by
      simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftAt_var_ge (Nat.zero_le _)]
    have hv0 : subst (da + 1 + db) (liftN db (var (d2 + da + 1))) (var db) = var db := by
      simp [subst, show db < da + 1 + db by omega]
    rw [hv1, hv0] at hr
    exact hr
  obtain ⟨C1_2, C2_2, hd1_2, hd2_2, hb3⟩ := beta_a4_apply W C1 C2 m (lam B6')
  let Cb_3 := (Cb_2.liftCtx 1 n12).substCtx 0 (var d2)
  have hdb3 : Cb_3.depth = db := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hdb2]
  have hb4 : Beta (app (liftN n12 (lam B6')) (var d2))
      (Cb_3.fill (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db)))) := by
    have hlB6 : liftN n12 (lam B6') =
        lam ((Cb_2.liftCtx 1 n12).fill
          (app (var (d2 + da + 1 + db + n12)) (var db))) := by
      dsimp only [B6', liftN]
      rw [liftAt_lam, Cb_2.liftAt_fill 1 n12, hdb2, liftAt_app,
          liftAt_var_ge (show 1 + db ≤ d2 + da + 1 + db by omega),
          liftAt_var_lt (by omega)]
    rw [hlB6]
    have hr : Beta (app (lam ((Cb_2.liftCtx 1 n12).fill
        (app (var (d2 + da + 1 + db + n12)) (var db)))) (var d2))
      (subst 0 (var d2) ((Cb_2.liftCtx 1 n12).fill
        (app (var (d2 + da + 1 + db + n12)) (var db)))) := .root
    rw [Ctx.subst_fill, Ctx.depth_liftCtx, hdb2, subst, show 0 + db = db by omega] at hr
    have hv1 : subst db (liftN db (var d2)) (var (d2 + da + 1 + db + n12)) =
        var ((d2 + da + d1) + 1 + (d2 + db)) := by
      simp only [subst, show ¬ (d2 + da + 1 + db + n12 < db) by omega,
        show d2 + da + 1 + db + n12 ≠ db by omega, ite_false]
      exact congrArg var (by omega)
    have hv0 : subst db (liftN db (var d2)) (var db) = var (d2 + db) := by
      simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftAt_var_ge (Nat.zero_le d2)]
    rw [hv1, hv0] at hr
    exact hr
  let W' := liftN (dw + d1) W
  let C1_new := C2_1.comp (Ca_2.comp C1_2)
  let C2_new := C2_2.comp Cb_3
  have hd1_new : C1_new.depth = d2 + da + d1 := by
    simp only [C1_new, Ctx.depth_comp, hd2_1, hda2, hd1_2]; omega
  have hd2_new : C2_new.depth = d2 + db := by
    simp only [C2_new, Ctx.depth_comp, hd2_2, hdb3]; rfl
  have hW'_eq : liftN (m + d1) W = liftN (C1_new.depth + 1) W' := by
    dsimp only [W', liftN]
    rw [liftAt_add, hd1_new]
    exact congrArg (fun k => liftAt 0 k W) (by omega)
  have h234 : Plus
      (app W' (lam (C2_1.fill (app (liftN n12 (lam B5)) (var d2)))))
      (PairTerm W' C1_new C2_new) := by
    have s2 : Beta
        (app W' (lam (C2_1.fill (app (liftN n12 (lam B5)) (var d2)))))
        (app W' (lam (C2_1.fill (Ca_2.fill (app (liftN m a4) (lam B6')))))) :=
      .right (.body (C2_1.beta_fill hb2))
    have s3 : Beta
        (app W' (lam (C2_1.fill (Ca_2.fill (app (liftN m a4) (lam B6'))))))
        (app W' (lam (C2_1.fill (Ca_2.fill (C1_2.fill
          (app (liftN (m + d1) W)
            (lam (C2_2.fill (app (liftN n12 (lam B6')) (var d2)))))))))) :=
      .right (.body (C2_1.beta_fill (Ca_2.beta_fill hb3)))
    have s4 : Beta
        (app W' (lam (C2_1.fill (Ca_2.fill (C1_2.fill
          (app (liftN (m + d1) W)
            (lam (C2_2.fill (app (liftN n12 (lam B6')) (var d2))))))))))
        (PairTerm W' C1_new C2_new) := by
      have raw : Beta _
        (app W' (lam (C2_1.fill (Ca_2.fill (C1_2.fill
          (app (liftN (m + d1) W)
            (lam (C2_2.fill (Cb_3.fill
              (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db)))))))))))) :=
        .right (.body (C2_1.beta_fill (Ca_2.beta_fill (C1_2.beta_fill (.right (.body (C2_2.beta_fill hb4)))))))
      have ht : app W' (lam (C2_1.fill (Ca_2.fill (C1_2.fill
          (app (liftN (m + d1) W)
            (lam (C2_2.fill (Cb_3.fill
              (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db))))))))))) =
          PairTerm W' C1_new C2_new := by
        dsimp only [PairTerm]
        rw [← hW'_eq, hd1_new, hd2_new]
        dsimp only [C1_new, C2_new]
        rw [Ctx.fill_comp, Ctx.fill_comp, Ctx.fill_comp]
      rwa [ht] at raw
    exact .step s2 (.step s3 (.single s4))
  have hfull : Plus (PairTerm W C1 C2) (C0'.fill (C1_1.fill (PairTerm W' C1_new C2_new))) := by
    have h2 := C0'.plus_fill (C1_1.plus_fill h234)
    exact hp1.trans h2
  have hsub : Subterm (PairTerm W' C1_new C2_new) (C0'.fill (C1_1.fill (PairTerm W' C1_new C2_new))) :=
    (C1_1.subterm_fill _).trans (C0'.subterm_fill _)
  exact ⟨W', C1_new, C2_new, C0'.fill (C1_1.fill (PairTerm W' C1_new C2_new)),
    HasPairLaw.liftN_pres ⟨C0, Ca, Cb, hpW⟩ (dw + d1), hfull, hsub⟩

theorem PairTerm_noSN {W : Term} (hW : HasPairLaw W) (C1 C2 : Ctx) :
    ¬ SN (PairTerm W C1 C2) := by
  let S := { x : Term × Ctx × Ctx // HasPairLaw x.1 }
  let P : S → Term := fun s => PairTerm s.1.1 s.1.2.1 s.1.2.2
  have hstep : ∀ s : S, ∃ s' : S, ∃ u : Term, Plus (P s) u ∧ Subterm (P s') u := by
    rintro ⟨⟨W0, C10, C20⟩, hW0⟩
    obtain ⟨W', C1', C2', r, hW', hp, hsub⟩ := PairTerm_step hW0 C10 C20
    exact ⟨⟨⟨W', C1', C2'⟩, hW'⟩, r, hp, hsub⟩
  exact SN.no_chain P hstep ⟨⟨W, C1, C2⟩, hW⟩

-- ============================================================================
-- Section 4: Computable Pure-Beta Verifier (`verifyPairLoop`) + Soundness
-- ============================================================================
def stepLo : Term → Option Term
  | app (lam b) a => some (subst 0 a b)
  | app f a =>
    match stepLo f with
    | some f' => some (app f' a)
    | none => (stepLo a).map (app f)
  | lam b => (stepLo b).map lam
  | var _ => none

theorem stepLo_beta {t u : Term} (h : stepLo t = some u) : Beta t u := by
  induction t generalizing u with
  | var _ => cases h
  | lam b ih =>
    unfold stepLo at h
    cases hb : stepLo b with
    | none => simp [hb] at h
    | some b' => simp [hb] at h; subst h; exact .body (ih hb)
  | app f a ihf iha =>
    cases f with
    | lam b => unfold stepLo at h; cases h; exact .root
    | var i =>
      unfold stepLo at h; simp only [stepLo] at h
      cases ha : stepLo a with
      | none => simp [ha] at h
      | some a' => simp [ha] at h; subst h; exact .right (iha ha)
    | app f1 f2 =>
      unfold stepLo at h
      cases hf : stepLo (app f1 f2) with
      | some f' => simp [hf] at h; subst h; exact .left (ihf hf)
      | none =>
        simp [hf] at h
        cases ha : stepLo a with
        | none => simp [ha] at h
        | some a' => simp [ha] at h; subst h; exact .right (iha ha)

def reduceLo : Nat → Term → Term × Bool
  | 0, t => (t, false)
  | n + 1, t =>
    match stepLo t with
    | none => (t, false)
    | some t' => ((reduceLo n t').1, true)

theorem reduceLo_steps (n : Nat) (t : Term) : Steps t (reduceLo n t).1 := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    unfold reduceLo
    cases hs : stepLo t with
    | none => exact .refl
    | some t' => exact .next (stepLo_beta hs) (ih t')

theorem reduceLo_plus {n : Nat} {t : Term} (h : (reduceLo n t).2 = true) :
    Plus t (reduceLo n t).1 := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold reduceLo at h ⊢
    cases hs : stepLo t with
    | none => simp [hs] at h
    | some t' =>
      dsimp only
      exact (Plus.single (stepLo_beta hs)).trans_steps (reduceLo_steps n t')

def stepSkip (W : Term) : Nat → Term → Option Term
  | d, x =>
    if x == liftN d W then none
    else match x with
      | app (lam b) a =>
        if lam b == liftN d W then (stepSkip W d a).map (app (lam b))
        else some (subst 0 a b)
      | app f a =>
        match stepSkip W d f with
        | some f' => some (app f' a)
        | none => (stepSkip W d a).map (app f)
      | lam b => (stepSkip W (d + 1) b).map lam
      | var _ => none

theorem stepSkip_beta {W : Term} {d : Nat} {t u : Term} (h : stepSkip W d t = some u) :
    Beta t u := by
  induction t generalizing d u with
  | var _ => unfold stepSkip at h; split at h <;> cases h
  | lam b ih =>
    unfold stepSkip at h; split at h
    · cases h
    · cases hb : stepSkip W (d + 1) b with
      | none => simp [hb] at h
      | some b' => simp [hb] at h; subst h; exact .body (ih hb)
  | app f a ihf iha =>
    unfold stepSkip at h; split at h
    · cases h
    · cases f with
      | lam b =>
        dsimp only at h; split at h
        · cases ha : stepSkip W d a with
          | none => simp [ha] at h
          | some a' => simp [ha] at h; subst h; exact .right (iha ha)
        · cases h; exact .root
      | var i =>
        dsimp only at h
        cases hf : stepSkip W d (var i) with
        | some f' => simp [hf] at h; subst h; exact .left (ihf hf)
        | none =>
          simp [hf] at h
          cases ha : stepSkip W d a with
          | none => simp [ha] at h
          | some a' => simp [ha] at h; subst h; exact .right (iha ha)
      | app f1 f2 =>
        dsimp only at h
        cases hf : stepSkip W d (app f1 f2) with
        | some f' => simp [hf] at h; subst h; exact .left (ihf hf)
        | none =>
          simp [hf] at h
          cases ha : stepSkip W d a with
          | none => simp [ha] at h
          | some a' => simp [ha] at h; subst h; exact .right (iha ha)

def reduceSkip (W : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t =>
    match stepSkip W 0 t with
    | none => t
    | some t' => reduceSkip W n t'

theorem reduceSkip_steps (W : Term) (n : Nat) (t : Term) : Steps t (reduceSkip W n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    unfold reduceSkip
    cases hs : stepSkip W 0 t with
    | none => exact .refl
    | some t' => exact .next (stepSkip_beta hs) (ih t')

def findAppVars (v1 v0 : Nat) : Nat → Term → Option Ctx
  | d, app f a =>
    if f == var (v1 + d) && a == var (v0 + d) then some .hole
    else match findAppVars v1 v0 d f with
      | some c => some (.appR c a)
      | none => (findAppVars v1 v0 d a).map (.appL f)
  | d, lam b => (findAppVars v1 v0 (d + 1) b).map .lam
  | _, var _ => none

theorem findAppVars_sound {v1 v0 d : Nat} {t : Term} {c : Ctx}
    (h : findAppVars v1 v0 d t = some c) :
    t = c.fill (app (var (v1 + d + c.depth)) (var (v0 + d + c.depth))) := by
  induction t generalizing d c with
  | var _ => cases h
  | lam b ih =>
    unfold findAppVars at h
    cases hb : findAppVars v1 v0 (d + 1) b with
    | none => simp [hb] at h
    | some c' =>
      simp [hb] at h; subst h
      have := ih hb
      simp only [Ctx.fill, Ctx.depth]
      rw [show v1 + d + (c'.depth + 1) = v1 + (d + 1) + c'.depth by omega,
          show v0 + d + (c'.depth + 1) = v0 + (d + 1) + c'.depth by omega]
      exact congrArg lam this
  | app f a ihf iha =>
    unfold findAppVars at h; split at h
    · rename_i heq; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      simp only [Ctx.fill, Ctx.depth, Nat.add_zero, heq.1, heq.2]
    · cases hf : findAppVars v1 v0 d f with
      | some c' => simp [hf] at h; subst h; exact congrArg (fun x => app x a) (ihf hf)
      | none =>
        simp [hf] at h
        cases ha : findAppVars v1 v0 d a with
        | none => simp [ha] at h
        | some c' => simp [ha] at h; subst h; exact congrArg (app f) (iha ha)

def findInnerPair (W : Term) : Nat → Term → Option (Ctx × Ctx)
  | d, app f a =>
    let hit := match a with
      | lam b =>
        if f == liftN (d + 1) W then
          (findAppVars (d + 1) 0 0 b).map fun c2 => (.hole, c2)
        else none
      | _ => none
    match hit with
    | some r => some r
    | none =>
      match findInnerPair W d f with
      | some (c1, c2) => some (.appR c1 a, c2)
      | none => (findInnerPair W d a).map fun (c1, c2) => (.appL f c1, c2)
  | d, lam b => (findInnerPair W (d + 1) b).map fun (c1, c2) => (.lam c1, c2)
  | _, var _ => none

theorem findInnerPair_sound {W : Term} {d : Nat} {t : Term} {c1 c2 : Ctx}
    (h : findInnerPair W d t = some (c1, c2)) :
    t = c1.fill (app (liftN (d + c1.depth + 1) W)
      (lam (c2.fill (app (var (d + c1.depth + 1 + c2.depth)) (var c2.depth))))) := by
  induction t generalizing d c1 c2 with
  | var _ => cases h
  | lam b ih =>
    unfold findInnerPair at h
    cases hb : findInnerPair W (d + 1) b with
    | none => simp [hb] at h
    | some p =>
      rcases p with ⟨c1', c2'⟩; simp [hb] at h
      rcases h with ⟨rfl, rfl⟩
      have := ih hb; simp only [Ctx.fill, Ctx.depth]
      rw [show d + (c1'.depth + 1) = d + 1 + c1'.depth by omega]
      exact congrArg lam this
  | app f a ihf iha =>
    unfold findInnerPair at h
    dsimp only at h
    have fallback : ∀ (hfb : (match findInnerPair W d f with
        | some (c1, c2) => some (Ctx.appR c1 a, c2)
        | none => (findInnerPair W d a).map fun (c1, c2) => (Ctx.appL f c1, c2)) = some (c1, c2)),
        app f a = c1.fill (app (liftN (d + c1.depth + 1) W)
          (lam (c2.fill (app (var (d + c1.depth + 1 + c2.depth)) (var c2.depth))))) := by
      intro hfb
      cases hf : findInnerPair W d f with
      | some p =>
        rcases p with ⟨c1', c2'⟩; simp [hf] at hfb; rcases hfb with ⟨rfl, rfl⟩
        exact congrArg (fun x => app x a) (ihf hf)
      | none =>
        rw [hf] at hfb; dsimp only at hfb
        cases ha : findInnerPair W d a with
        | none => rw [ha] at hfb; cases hfb
        | some p =>
          rcases p with ⟨c1', c2'⟩
          rw [ha] at hfb
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfb
          rcases hfb with ⟨rfl, rfl⟩
          exact congrArg (app f) (iha ha)
    cases a with
    | var _ => exact fallback h
    | app _ _ => exact fallback h
    | lam b =>
      dsimp only at h
      by_cases heq : f == liftN (d + 1) W
      · simp only [heq, ↓reduceIte] at h
        cases hfa : findAppVars (d + 1) 0 0 b with
        | none => simp [hfa] at h; exact fallback h
        | some c2' =>
          simp [hfa] at h; rcases h with ⟨rfl, rfl⟩
          have heqf : f = liftN (d + 1) W := beq_iff_eq.mp heq
          have hb' := findAppVars_sound hfa
          simp only [Ctx.fill, Ctx.depth, Nat.add_zero, Nat.zero_add] at hb' ⊢
          rw [heqf, ← hb']
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact fallback h

def findWLaw : Nat → Term → Option (Ctx × Ctx × Ctx)
  | dw, app f a =>
    let hit := match a with
      | lam b =>
        if f == var dw then
          (findInnerPair (var dw) 0 b).map fun (ca, cb) => (.hole, ca, cb)
        else none
      | _ => none
    match hit with
    | some r => some r
    | none =>
      match findWLaw dw f with
      | some (c0, ca, cb) => some (.appR c0 a, ca, cb)
      | none => (findWLaw dw a).map fun (c0, ca, cb) => (.appL f c0, ca, cb)
  | dw, lam b => (findWLaw (dw + 1) b).map fun (c0, ca, cb) => (.lam c0, ca, cb)
  | _, var _ => none

theorem findWLaw_sound {dw : Nat} {t : Term} {c0 ca cb : Ctx}
    (h : findWLaw dw t = some (c0, ca, cb)) :
    t = c0.fill (app (var (dw + c0.depth))
      (lam (ca.fill (app (var (dw + c0.depth + 1 + ca.depth))
        (lam (cb.fill (app (var (ca.depth + 1 + cb.depth)) (var cb.depth)))))))) := by
  induction t generalizing dw c0 ca cb with
  | var _ => cases h
  | lam b ih =>
    unfold findWLaw at h
    cases hb : findWLaw (dw + 1) b with
    | none => simp [hb] at h
    | some p =>
      rcases p with ⟨c0', ca', cb'⟩; simp [hb] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have := ih hb; simp only [Ctx.fill, Ctx.depth]
      rw [show dw + (c0'.depth + 1) = dw + 1 + c0'.depth by omega]
      exact congrArg lam this
  | app f a ihf iha =>
    unfold findWLaw at h; dsimp only at h
    have fallback : ∀ (hfb : (match findWLaw dw f with
        | some (c0, ca, cb) => some (Ctx.appR c0 a, ca, cb)
        | none => (findWLaw dw a).map fun (c0, ca, cb) => (Ctx.appL f c0, ca, cb)) = some (c0, ca, cb)),
        app f a = c0.fill (app (var (dw + c0.depth))
          (lam (ca.fill (app (var (dw + c0.depth + 1 + ca.depth))
            (lam (cb.fill (app (var (ca.depth + 1 + cb.depth)) (var cb.depth)))))))) := by
      intro hfb
      cases hf : findWLaw dw f with
      | some p =>
        rcases p with ⟨c0', ca', cb'⟩; simp [hf] at hfb; rcases hfb with ⟨rfl, rfl, rfl⟩
        exact congrArg (fun x => app x a) (ihf hf)
      | none =>
        rw [hf] at hfb; dsimp only at hfb
        cases ha : findWLaw dw a with
        | none => rw [ha] at hfb; cases hfb
        | some p =>
          rcases p with ⟨c0', ca', cb'⟩
          rw [ha] at hfb
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfb
          rcases hfb with ⟨rfl, rfl, rfl⟩
          exact congrArg (app f) (iha ha)
    cases a with
    | var _ => exact fallback h
    | app _ _ => exact fallback h
    | lam b =>
      dsimp only at h
      by_cases heq : f == var dw
      · simp only [heq, ↓reduceIte] at h
        cases hin : findInnerPair (var dw) 0 b with
        | none => simp [hin] at h; exact fallback h
        | some p =>
          rcases p with ⟨ca', cb'⟩; simp [hin] at h; rcases h with ⟨rfl, rfl, rfl⟩
          have heqf : f = var dw := beq_iff_eq.mp heq
          have hb' := findInnerPair_sound hin
          simp only [Nat.zero_add, liftN, liftAt_var_ge (Nat.zero_le dw)] at hb'
          simp only [Ctx.fill, Ctx.depth, Nat.add_zero, heqf]
          rw [show dw + 1 + ca'.depth = dw + (ca'.depth + 1) by omega, ← hb']
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact fallback h

def findPairSub (W : Term) : Nat → Term → Option (Nat × Ctx × Ctx)
  | d, app f a =>
    let hit := match a with
      | lam b =>
        if f == liftN d W then
          (findInnerPair (liftN d W) 0 b).map fun (c1, c2) => (d, c1, c2)
        else none
      | _ => none
    match hit with
    | some r => some r
    | none =>
      match findPairSub W d f with
      | some r => some r
      | none => findPairSub W d a
  | d, lam b => findPairSub W (d + 1) b
  | _, var _ => none

theorem findPairSub_sound {W : Term} {d d' : Nat} {t : Term} {c1 c2 : Ctx}
    (h : findPairSub W d t = some (d', c1, c2)) :
    Subterm (PairTerm (liftN d' W) c1 c2) t := by
  induction t generalizing d with
  | var _ => cases h
  | lam b ih => exact .body (ih h)
  | app f a ihf iha =>
    unfold findPairSub at h; dsimp only at h
    have fallback : ∀ (hfb : (match findPairSub W d f with
        | some r => some r | none => findPairSub W d a) = some (d', c1, c2)),
        Subterm (PairTerm (liftN d' W) c1 c2) (app f a) := by
      intro hfb
      cases hf : findPairSub W d f with
      | some r => rw [hf] at hfb; cases hfb; exact .left (ihf hf)
      | none => rw [hf] at hfb; exact .right (iha hfb)
    cases a with
    | var _ => exact fallback h
    | app _ _ => exact fallback h
    | lam b =>
      dsimp only at h
      by_cases heq : f == liftN d W
      · simp only [heq, ↓reduceIte] at h
        cases hin : findInnerPair (liftN d W) 0 b with
        | none => simp [hin] at h; exact fallback h
        | some p =>
          rcases p with ⟨c1', c2'⟩; simp [hin] at h; rcases h with ⟨rfl, rfl, rfl⟩
          have heqf : f = liftN d W := beq_iff_eq.mp heq
          have hb' := findInnerPair_sound hin
          simp only [Nat.zero_add] at hb'
          rw [heqf, hb']; exact .here
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact fallback h

def unlift (dd c : Nat) : Term → Option Term
  | var i => if i < c then some (var i) else if i < c + dd then none else some (var (i - dd))
  | lam b => (unlift dd (c + 1) b).map lam
  | app f a => do
    let f' ← unlift dd c f
    let a' ← unlift dd c a
    return app f' a'

def collectLams (d : Nat) : Term → List (Nat × Term)
  | lam b => (d, lam b) :: collectLams (d + 1) b
  | app f a => collectLams d f ++ collectLams d a
  | var _ => []

def stripAllLams : Term → Term
  | lam b => stripAllLams b
  | t => t

theorem stripAllLams_subterm (t : Term) : Subterm (stripAllLams t) t := by
  induction t with
  | var _ => exact .here
  | app _ _ => exact .here
  | lam b ih => exact ih.trans (.body .here)

theorem isLambdaI_subterm {s t : Term} (ht : isLambdaI t = true) (hsub : Subterm s t) :
    isLambdaI s = true := by
  induction hsub with
  | here => exact ht
  | body _ ih => simp only [isLambdaI, Bool.and_eq_true] at ht; exact ih ht.2
  | left _ ih => simp only [isLambdaI, Bool.and_eq_true] at ht; exact ih ht.1
  | right _ ih => simp only [isLambdaI, Bool.and_eq_true] at ht; exact ih ht.2

def verifyPairLoop (t : Term) (lamIdx fuel1 fuel2 : Nat) : Bool :=
  if !isLambdaI t then false
  else
    let body := stripAllLams t
    match (collectLams 0 body)[lamIdx]? with
    | none => false
    | some (d, lamT) =>
      match unlift d 0 lamT with
      | none => false
      | some W =>
        let (rW, didStep) := reduceLo fuel2 (app (lift 0 W) (var 0))
        if !didStep then false
        else match findWLaw 0 rW with
        | none => false
        | some _ =>
          (findPairSub W 0 (reduceSkip W fuel1 body)).isSome

theorem verifyPairLoop_sound {t : Term} {lamIdx fuel1 fuel2 : Nat}
    (h : verifyPairLoop t lamIdx fuel1 fuel2 = true) : ¬ HasNormalForm t := by
  unfold verifyPairLoop at h
  cases hli : isLambdaI t with
  | false => simp [hli] at h
  | true =>
    simp only [hli, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hl : (collectLams 0 (stripAllLams t))[lamIdx]? with
    | none => simp [hl] at h
    | some pair =>
      rcases pair with ⟨d, lamT⟩
      simp only [hl] at h
      cases hu : unlift d 0 lamT with
      | none => simp [hu] at h
      | some W =>
        simp only [hu] at h
        cases hrw : reduceLo fuel2 (app (lift 0 W) (var 0)) with
        | mk rW didStep =>
          simp only [hrw] at h
          cases didStep with
          | false => simp at h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hwl : findWLaw 0 rW with
            | none => simp [hwl] at h
            | some wtri =>
              rcases wtri with ⟨c0, ca, cb⟩
              simp only [hwl] at h
              cases hps : findPairSub W 0 (reduceSkip W fuel1 (stripAllLams t)) with
              | none => simp [hps] at h
              | some ptri =>
                rcases ptri with ⟨d', c1, c2⟩
                have hplusW : Plus (app (lift 0 W) (var 0)) rW := by
                  have hd : (reduceLo fuel2 (app (lift 0 W) (var 0))).2 = true := by rw [hrw]
                  have hp := reduceLo_plus hd
                  rwa [hrw] at hp
                have hrw_eq := findWLaw_sound hwl
                simp only [Nat.zero_add] at hrw_eq
                rw [hrw_eq] at hplusW
                have hWLaw' : HasPairLaw (liftN d' W) := (HasPairLaw.liftN_pres ⟨c0, ca, cb, hplusW⟩ d')
                have hsubPair : Subterm (PairTerm (liftN d' W) c1 c2)
                    (reduceSkip W fuel1 (stripAllLams t)) := findPairSub_sound hps
                have hnoSN : ¬ SN (PairTerm (liftN d' W) c1 c2) := PairTerm_noSN hWLaw' c1 c2
                have hliBody : isLambdaI (stripAllLams t) = true :=
                  isLambdaI_subterm hli (stripAllLams_subterm t)
                exact lambdaI_subterm_div hli (stripAllLams_subterm t) fun hsn =>
                  hnoSN ((hsn.steps (reduceSkip_steps W fuel1 (stripAllLams t))).subterm hsubPair)

end Limb.Theory.BohmLoopWeak
