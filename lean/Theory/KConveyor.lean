import Verify
import Height
import Theory.DecoratedChurch
import Theory.WordMachinesCore
import Theory.CounterLoopIndPeel

/-!
`KConveyor.lean` — Multi-Slot Swap-Conveyor Realizability Engine (`BKC`).

Proves pure-β divergence (`¬ HasNormalForm t`) for self-applying `λK` conveyor towers
(e.g. `A = λx. x (W x)`) using an exact indexed-list realizability invariant:
  `GoodProp h`: `∃ N ≥ 2, ∀ a, ∃ args` (`args.length = r * N`),
    `HStep true (app h (wrapK p a)) (applyArgs a args)` ∧
    `∀ j < N, ∀ c, Good c → Steps a (wrapL j c) → ∃ u, args[r * j]? = some (wrapK p u) ∧ Good u`.

Under `C(h) (wrapK p a) →+ (G h)^q (L a)` (`q ≥ 2`, `G h x →+ h (wrapK p x)`, `L x u₁..uᵣ →+ x`),
the indexed depth sequence `[0, 1, ..., N-1]` is an exact fixed point with `N' = q * N - 1`.

Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `unsafe`,
zero `native_decide`, zero `ofReduceBool`, standard Lean axioms only.
-/
namespace Limb.Theory.KConveyor
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify
open Limb.Theory.WordMachines Limb.Theory.DecoratedChurch
open Limb.Theory.CounterLoop.IndPeel (steps_subst_arg)

-- Section 1: `HStep`, `lift0`, `wrapK`, `wrapL`, & Pure-β Helpers

inductive HStep : Bool → Term → Term → Prop where
  | ofSteps : Steps t u → HStep false t u
  | ofHead  : Head t u → HStep true t u
  | trans   : HStep s1 t u → HStep s2 u v → HStep (s1 || s2) t v

theorem HStep.refl (t : Term) : HStep false t t := .ofSteps .refl

theorem HStep.steps : ∀ {s t u}, HStep s t u → Steps t u
  | _, _, _, .ofSteps p => p
  | _, _, _, .ofHead h => .next h.beta .refl
  | _, _, _, .trans p q => p.steps.trans q.steps

theorem HStep.appL (a : Term) : ∀ {s f g}, HStep s f g → HStep s (app f a) (app g a)
  | _, _, _, .ofSteps p => .ofSteps (p.context (fun x => app x a) Beta.left)
  | _, _, _, .ofHead h => .ofHead (.left h)
  | _, _, _, .trans p q => .trans (p.appL a) (q.appL a)

theorem HStep.applyArgs {s f g} (h : HStep s f g) (rest : List Term) :
    HStep s (applyArgs f rest) (applyArgs g rest) := by
  induction rest generalizing f g with
  | nil => exact h
  | cons a _ ih => exact ih (h.appL a)

theorem HStep.stops : ∀ {s t u}, HStep s t u → ∀ {k}, Stops t k →
    ∃ j, (if s then j < k else j ≤ k) ∧ Stops u j
  | _, _, _, .ofSteps p, _, hs => let ⟨j, hj, hst⟩ := hs.mono p; ⟨j, hj, hst⟩
  | _, _, _, .ofHead h, _, hs => let ⟨j, hj, hst⟩ := hs.tail h; ⟨j, hj, hst⟩
  | _, _, _, .trans (s1 := s1) (s2 := s2) p q, _, hs => by
    obtain ⟨j1, h1, hs1⟩ := p.stops hs
    obtain ⟨j2, h2, hs2⟩ := q.stops hs1
    refine ⟨j2, ?_, hs2⟩
    cases s1 <;> cases s2 <;> simp at h1 h2 ⊢ <;> omega

theorem stops_applyArgs_head {f : Term} {args : List Term} {k : Nat}
    (hs : Stops (applyArgs f args) k) : ∃ j, j ≤ k ∧ Stops f j := by
  induction args generalizing f k with
  | nil => exact ⟨k, Nat.le_refl _, hs⟩
  | cons _ _ ih =>
    obtain ⟨j1, h1, hs1⟩ := ih hs
    obtain ⟨j2, h2, hs2⟩ := Height.project hs1 rfl
    exact ⟨j2, Nat.le_trans h2 h1, hs2⟩

theorem applyArgs_append (f : Term) (a b : List Term) :
    applyArgs f (a ++ b) = applyArgs (applyArgs f a) b := by
  induction a generalizing f with
  | nil => rfl
  | cons x _ ih => exact ih (app f x)

theorem steps_applyArgs_head {f g : Term} (h : Steps f g) (args : List Term) :
    Steps (applyArgs f args) (applyArgs g args) := by
  induction args generalizing f g with
  | nil => exact h
  | cons a _ ih => exact ih (h.context (fun x => app x a) Beta.left)

def lift0 : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lift 0 (lift0 k t)

def wrapK : Nat → Term → Term
  | 0, t => t
  | p + 1, t => lam (lift 0 (wrapK p t))

def wrapL (lBody : Term) : Nat → Term → Term
  | 0, c => c
  | j + 1, c => subst 0 (wrapL lBody j c) lBody

theorem wrapL_add (lBody : Term) (a b : Nat) (c : Term) :
    wrapL lBody (a + b) c = wrapL lBody a (wrapL lBody b c) := by
  induction a with
  | zero => simp [wrapL]
  | succ a ih => simp [Nat.succ_add, wrapL, ih]

theorem steps_wrapL (lBody : Term) (j : Nat) {a b : Term} (hs : Steps a b) :
    Steps (wrapL lBody j a) (wrapL lBody j b) := by
  induction j with
  | zero => exact hs
  | succ _ ih => exact steps_subst_arg 0 ih lBody

theorem lift_lift0 {cut d : Nat} (hle : cut ≤ d) (t : Term) :
    lift cut (lift0 d t) = lift0 (d + 1) t := by
  induction d generalizing cut with
  | zero => cases cut with | zero => rfl | succ _ => omega
  | succ d ih =>
    cases cut with
    | zero => rfl
    | succ cut =>
      simp only [lift0]
      rw [← lift_lift (lift0 d t) (Nat.zero_le cut)]
      exact congrArg (lift 0) (ih (Nat.le_of_succ_le_succ hle))

theorem beta_lift {a b : Term} (hb : Beta a b) (k : Nat) : Beta (lift k a) (lift k b) := by
  induction hb generalizing k with
  | root => simp only [lift]; rw [lift_sub_hi _ _ (Nat.zero_le k)]; exact .root
  | body _ ih => exact .body (ih (k + 1))
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)

theorem steps_lift (k : Nat) {a b : Term} (h : Steps a b) : Steps (lift k a) (lift k b) := by
  induction h with
  | refl => exact .refl
  | next hb _ ih => exact .next (beta_lift hb k) ih

theorem steps_lift0 (d : Nat) {a b : Term} (h : Steps a b) : Steps (lift0 d a) (lift0 d b) := by
  induction d with
  | zero => exact h
  | succ _ ih => exact steps_lift 0 ih

theorem steps_wrapK (p : Nat) {a b : Term} (h : Steps a b) : Steps (wrapK p a) (wrapK p b) := by
  induction p with
  | zero => exact h
  | succ _ ih => exact (steps_lift 0 ih).context lam Beta.body

-- Section 2: `MultiSlotSpec`, `Good`, `GoodProp`, & Exact `N → q*N - 1` Step Theorem

structure MultiSlotSpec where
  cBody : Term
  gBody : Term
  lBody : Term
  p     : Nat
  r     : Nat
  q     : Nat

inductive Good (cBody h0 : Term) : Term → Prop where
  | seed : Good cBody h0 h0
  | step : Good cBody h0 h → Good cBody h0 (subst 0 h cBody)
  | back : Steps t u → Good cBody h0 u → Good cBody h0 t

def GoodProp (sp : MultiSlotSpec) (h0 : Term) (h : Term) : Prop :=
  ∃ N ≥ 2, ∀ a, ∃ args : List Term, args.length = sp.r * N ∧
    HStep true (app h (wrapK sp.p a)) (applyArgs a args) ∧
    ∀ j, j < N → ∀ c, Good sp.cBody h0 c → Steps a (wrapL sp.lBody j c) →
      ∃ u, args[sp.r * j]? = some (wrapK sp.p u) ∧ Good sp.cBody h0 u

def iterApp (g : Term) : Nat → Term → Term
  | 0, x => x
  | m + 1, x => app g (iterApp g m x)

theorem wrapL_eat_many {lBody : Term} {r : Nat}
    (habs : ∀ x (us : List Term), us.length = r → HStep true (applyArgs (subst 0 x lBody) us) x) :
    ∀ m c (args : List Term), args.length = r * m →
      Steps (applyArgs (wrapL lBody m c) args) c := by
  intro m; induction m with
  | zero =>
    intro c args hlen
    cases args with
    | nil => exact .refl
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro c args hlen
    have hsplit : args = args.take r ++ args.drop r := (List.take_append_drop r args).symm
    have htlen : (args.take r).length = r := by
      rw [List.length_take, hlen, Nat.mul_add, Nat.mul_one]; exact Nat.min_eq_left (by omega)
    have hdlen : (args.drop r).length = r * m := by
      rw [List.length_drop, hlen, Nat.mul_add, Nat.mul_one]; omega
    rw [hsplit, applyArgs_append]
    have h1 : HStep true (applyArgs (wrapL lBody (m + 1) c) (args.take r)) (wrapL lBody m c) :=
      habs (wrapL lBody m c) (args.take r) htlen
    exact (steps_applyArgs_head h1.steps (args.drop r)).trans (ih c (args.drop r) hdlen)

theorem step_goodProp {sp : MultiSlotSpec} {h0 : Term}
    (hq : 2 ≤ sp.q) (hr : 1 ≤ sp.r)
    (habs : ∀ x (us : List Term), us.length = sp.r → HStep true (applyArgs (subst 0 x sp.lBody) us) x)
    (hG : ∀ h x, HStep true (app (subst 0 h sp.gBody) x) (app h (wrapK sp.p x)))
    (hC : ∀ h a, HStep true (app (subst 0 h sp.cBody) (wrapK sp.p a))
      (iterApp (subst 0 h sp.gBody) sp.q (subst 0 a sp.lBody)))
    {h : Term} (hh : GoodProp sp h0 h) :
    GoodProp sp h0 (subst 0 h sp.cBody) := by
  obtain ⟨N, hN, hprop⟩ := hh
  have hiter : ∀ m, 1 ≤ m → ∀ a, ∃ args : List Term,
      args.length = sp.r * (m * N - 1) ∧
      HStep true (iterApp (subst 0 h sp.gBody) m (subst 0 a sp.lBody)) (applyArgs a args) ∧
      ∀ j, j < m * N - 1 → ∀ c, Good sp.cBody h0 c → Steps a (wrapL sp.lBody j c) →
        ∃ u, args[sp.r * j]? = some (wrapK sp.p u) ∧ Good sp.cBody h0 u := by
    intro m; induction m with
    | zero => intro h0'; omega
    | succ m ih =>
      intro _ a
      cases m with
      | zero =>
        obtain ⟨args0, hlen0, hst0, hslot0⟩ := hprop (subst 0 a sp.lBody)
        have h1 := hG h (subst 0 a sp.lBody)
        have htlen : (args0.take sp.r).length = sp.r := by
          rw [List.length_take, hlen0]
          exact Nat.min_eq_left (Nat.le_trans (by simp) (Nat.mul_le_mul_left sp.r (by omega : 1 ≤ N)))
        have hdlen : (args0.drop sp.r).length = sp.r * (1 * N - 1) := by
          rw [List.length_drop, hlen0]; simp only [Nat.one_mul]; rw [Nat.mul_sub]; simp
        have h2 : HStep true (applyArgs (subst 0 a sp.lBody) args0) (applyArgs a (args0.drop sp.r)) := by
          have h2' := (habs a (args0.take sp.r) htlen).applyArgs (args0.drop sp.r)
          rwa [← applyArgs_append, List.take_append_drop] at h2'
        refine ⟨args0.drop sp.r, hdlen, by simpa [iterApp] using HStep.trans (HStep.trans h1 hst0) h2, ?_⟩
        intro j hj c hgc hsa
        obtain ⟨u, hget, hu⟩ := hslot0 (j + 1) (by omega) c hgc (steps_subst_arg 0 hsa sp.lBody)
        refine ⟨u, ?_, hu⟩
        rw [List.getElem?_drop, show sp.r + sp.r * j = sp.r * (j + 1) by rw [Nat.mul_add]; omega]
        exact hget
      | succ m' =>
        have hm : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
        let X := iterApp (subst 0 h sp.gBody) (m' + 1) (subst 0 a sp.lBody)
        obtain ⟨argsM, hlenM, hstM, hslotM⟩ := hprop X
        obtain ⟨argsPrev, hlenPrev, hstPrev, hslotPrev⟩ := ih hm a
        have h1 := hG h X
        have hcomb : HStep true (iterApp (subst 0 h sp.gBody) (m' + 1 + 1) (subst 0 a sp.lBody))
            (applyArgs a (argsPrev ++ argsM)) := by
          rw [applyArgs_append]
          simpa [iterApp, X] using HStep.trans (HStep.trans h1 hstM) (hstPrev.applyArgs argsM)
        have hmN_pos : 1 ≤ (m' + 1) * N := Nat.le_trans (by decide) (Nat.mul_le_mul hm (by omega : 1 ≤ N))
        have hmN_add : (m' + 1 + 1) * N = (m' + 1) * N + N := by rw [Nat.add_mul, Nat.one_mul]
        have htot_len : (argsPrev ++ argsM).length = sp.r * ((m' + 1 + 1) * N - 1) := by
          rw [List.length_append, hlenPrev, hlenM, ← Nat.mul_add]; congr 1; omega
        refine ⟨argsPrev ++ argsM, htot_len, hcomb, ?_⟩
        intro j hj c hgc hsa
        by_cases hlt : j < (m' + 1) * N - 1
        · obtain ⟨u, hget, hu⟩ := hslotPrev j hlt c hgc hsa
          refine ⟨u, ?_, hu⟩
          rw [List.getElem?_append_left (by rw [hlenPrev]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega))]
          exact hget
        · let j' := j - ((m' + 1) * N - 1)
          have hj_eq : j = ((m' + 1) * N - 1) + j' := by omega
          have hsa_split : Steps a (wrapL sp.lBody ((m' + 1) * N - 1) (wrapL sp.lBody j' c)) := by
            rw [← wrapL_add, ← hj_eq]; exact hsa
          have hX_steps : Steps X (wrapL sp.lBody j' c) :=
            (hstPrev.steps.trans (steps_applyArgs_head hsa_split argsPrev)).trans
              (wrapL_eat_many habs ((m' + 1) * N - 1) (wrapL sp.lBody j' c) argsPrev hlenPrev)
          obtain ⟨u, hget, hu⟩ := hslotM j' (by omega) c hgc hX_steps
          refine ⟨u, ?_, hu⟩
          rw [List.getElem?_append_right (by rw [hlenPrev]; exact Nat.mul_le_mul_left sp.r (by omega)), hlenPrev]
          rw [show sp.r * j - sp.r * ((m' + 1) * N - 1) = sp.r * j' by rw [← Nat.mul_sub]]; exact hget
  have hqN : 4 ≤ sp.q * N := Nat.le_trans (by decide) (Nat.mul_le_mul hq hN)
  refine ⟨sp.q * N - 1, by omega, fun a => ?_⟩
  obtain ⟨args, hlen, hst, hslot⟩ := hiter sp.q (by omega) a
  exact ⟨args, hlen, by simpa using HStep.trans (hC h a) hst, hslot⟩

theorem good_eval_all {sp : MultiSlotSpec} {h0 : Term}
    (hseed : GoodProp sp h0 h0)
    (hstep : ∀ h, GoodProp sp h0 h → GoodProp sp h0 (subst 0 h sp.cBody)) :
    ∀ h, Good sp.cBody h0 h → GoodProp sp h0 h := by
  intro h hg
  induction hg with
  | seed => exact hseed
  | step _ ih => exact hstep _ ih
  | back hs _ ih =>
    obtain ⟨N, hN, hprop⟩ := ih
    refine ⟨N, hN, fun a => ?_⟩
    obtain ⟨args, hlen, hst, hslot⟩ := hprop a
    have h1 : HStep false (app _ (wrapK sp.p a)) (app _ (wrapK sp.p a)) :=
      .ofSteps (hs.context (fun x => app x (wrapK sp.p a)) Beta.left)
    exact ⟨args, hlen, by simpa using HStep.trans h1 hst, hslot⟩

theorem good_div_stops {sp : MultiSlotSpec} {h0 : Term}
    (heval : ∀ h, Good sp.cBody h0 h → GoodProp sp h0 h) :
    ∀ k h a, Good sp.cBody h0 h → Good sp.cBody h0 a → Stops (app h (wrapK sp.p a)) k → False := by
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  intro h a hh ha hst
  obtain ⟨N, hN, hprop⟩ := heval h hh
  obtain ⟨args, _, hhs, hslot⟩ := hprop a
  obtain ⟨u, hget, hu⟩ := hslot 0 (by omega) a ha .refl
  simp only [Nat.mul_zero] at hget
  cases args with
  | nil => simp at hget
  | cons a0 rest =>
    simp at hget; subst hget
    obtain ⟨j, hlt, hst1⟩ := hhs.stops hst
    simp only [↓reduceIte] at hlt
    simp only [applyArgs] at hst1
    obtain ⟨j', hle, hst2⟩ := stops_applyArgs_head hst1
    exact ih j' (Nat.lt_of_le_of_lt hle hlt) a u ha hu hst2

theorem good_div {sp : MultiSlotSpec} {h0 : Term}
    (heval : ∀ h, Good sp.cBody h0 h → GoodProp sp h0 h)
    {h a : Term} (hh : Good sp.cBody h0 h) (ha : Good sp.cBody h0 a) :
    ¬ HasNormalForm (app h (wrapK sp.p a)) := by
  intro hnf
  obtain ⟨k, hst⟩ := Height.standard hnf
  exact good_div_stops heval k h a hh ha hst

-- Section 3: Symbolic `STerm` Checkers for `L`, `G`, `C`, `Seed`, & `Entry`

inductive STerm where
  | bvar (i : Nat)
  | hVar
  | aVar
  | svar (id : Nat)
  | lam  (b : STerm)
  | app  (f a : STerm)
  deriving DecidableEq

def STerm.fromTerm : Term → STerm
  | .var i => .bvar i
  | .lam b => .lam (fromTerm b)
  | .app f a => .app (fromTerm f) (fromTerm a)

def STerm.slift (cut : Nat) : STerm → STerm
  | .bvar i => .bvar (if i < cut then i else i + 1)
  | .lam b => .lam (b.slift (cut + 1))
  | .app f a => .app (f.slift cut) (a.slift cut)
  | other => other

def STerm.slift0 : Nat → STerm → STerm
  | 0, t => t
  | k + 1, t => (slift0 k t).slift 0

def STerm.ssubst : STerm → Nat → STerm → STerm
  | .bvar i, k, u => if i < k then .bvar i else if i == k then u else .bvar (i - 1)
  | .lam b, k, u => .lam (b.ssubst (k + 1) (u.slift 0))
  | .app f a, k, u => .app (f.ssubst k u) (a.ssubst k u)
  | other, _, _ => other

def STerm.substA : STerm → STerm → Nat → STerm
  | .aVar, u, bd => u.slift0 bd
  | .lam b, u, bd => .lam (b.substA u (bd + 1))
  | .app f x, u, bd => .app (f.substA u bd) (x.substA u bd)
  | other, _, _ => other

def STerm.eval (h a : Term) (env : Nat → Term) (d : Nat) : STerm → Term
  | .bvar i => .var i
  | .hVar => lift0 d h
  | .aVar => lift0 d a
  | .svar id => lift0 d (env id)
  | .lam b => .lam (b.eval h a env (d + 1))
  | .app f x => .app (f.eval h a env d) (x.eval h a env d)

theorem eval_fromTerm (h a env d) (t : Term) : (STerm.fromTerm t).eval h a env d = t := by
  induction t generalizing d with
  | var _ => rfl | lam _ ih => exact congrArg lam (ih _) | app _ _ f x => simp [STerm.fromTerm, STerm.eval, f, x]

theorem eval_slift (h a env) (e : STerm) :
    ∀ {d cut} (_ : cut ≤ d), (e.slift cut).eval h a env (d + 1) = lift cut (e.eval h a env d) := by
  induction e with
  | bvar _ => intros; simp [STerm.slift, STerm.eval, lift]
  | hVar => intro _ _ hle; simp [STerm.slift, STerm.eval, lift_lift0 hle]
  | aVar => intro _ _ hle; simp [STerm.slift, STerm.eval, lift_lift0 hle]
  | svar _ => intro _ _ hle; simp [STerm.slift, STerm.eval, lift_lift0 hle]
  | lam _ ih => intro _ _ hle; exact congrArg lam (ih (Nat.succ_le_succ hle))
  | app _ _ f x => intro _ _ hle; simp [STerm.slift, STerm.eval, lift, f hle, x hle]

theorem eval_slift0 (h a env) (e : STerm) (d bd : Nat) :
    (e.slift0 bd).eval h a env (d + bd) = lift0 bd (e.eval h a env d) := by
  induction bd with
  | zero => rfl
  | succ bd ih => rw [STerm.slift0, ← Nat.add_assoc, eval_slift h a env _ (Nat.zero_le _), ih]; rfl

theorem eval_ssubst (h a env) (e : STerm) :
    ∀ (u : STerm) {d k} (_ : k ≤ d),
      (e.ssubst k u).eval h a env d = subst k (u.eval h a env d) (e.eval h a env (d + 1)) := by
  induction e with
  | bvar i =>
    intro u d k _; simp only [STerm.ssubst, STerm.eval, subst]
    by_cases h1 : i < k; · simp [h1, STerm.eval]
    by_cases h2 : i = k; · subst h2; simp [h1]
    simp [h1, h2, beq_false_of_ne h2, STerm.eval]
  | hVar => intro _ _ _ hle; simp [STerm.ssubst, STerm.eval, ← lift_lift0 hle, sub_lift]
  | aVar => intro _ _ _ hle; simp [STerm.ssubst, STerm.eval, ← lift_lift0 hle, sub_lift]
  | svar _ => intro _ _ _ hle; simp [STerm.ssubst, STerm.eval, ← lift_lift0 hle, sub_lift]
  | lam _ ih =>
    intro u d _ hle; simp only [STerm.ssubst, STerm.eval, subst]
    rw [ih _ (Nat.succ_le_succ hle), eval_slift h a env u (Nat.zero_le d)]
  | app _ _ f x => intro u _ _ hle; simp [STerm.ssubst, STerm.eval, subst, f u hle, x u hle]

theorem eval_substA (h a env) (u e : STerm) :
    ∀ bd, (e.substA u bd).eval h a env bd = e.eval h (u.eval h a env 0) env bd := by
  intro bd; induction e generalizing bd with
  | bvar _ | hVar | svar _ => rfl
  | aVar => simpa [STerm.substA, STerm.eval] using eval_slift0 h a env u 0 bd
  | lam _ ih => exact congrArg lam (ih (bd + 1))
  | app _ _ f x => simp [STerm.substA, STerm.eval, f, x]

theorem eval_steps_a {h a1 a2 env} (hs : Steps a1 a2) (e : STerm) :
    ∀ d, Steps (e.eval h a1 env d) (e.eval h a2 env d) := by
  intro d; induction e generalizing d with
  | bvar _ | hVar | svar _ => exact .refl
  | aVar => exact steps_lift0 d hs
  | lam _ ih => exact (ih (d + 1)).context lam Beta.body
  | app _ _ ihf ihx =>
    exact ((ihf d).context (fun x => app x _) Beta.left).trans ((ihx d).context (app _) Beta.right)

def swrapK : Nat → STerm → STerm
  | 0, t => t
  | p + 1, t => .lam ((swrapK p t).slift 0)

theorem eval_swrapK (h a env d p) (t : STerm) :
    (swrapK p t).eval h a env d = wrapK p (t.eval h a env d) := by
  induction p generalizing d with
  | zero => rfl
  | succ p ih => simp only [swrapK, STerm.eval, wrapK]; rw [eval_slift h a env _ (Nat.zero_le d), ih]

def swrapL (lBody : Term) : Nat → STerm → STerm
  | 0, x => x
  | j + 1, x => (STerm.fromTerm lBody).ssubst 0 (swrapL lBody j x)

theorem eval_swrapL (lBody : Term) (h a env) : ∀ j (x : STerm),
    (swrapL lBody j x).eval h a env 0 = wrapL lBody j (x.eval h a env 0)
  | 0, _ => rfl
  | j + 1, x => by
    simp only [swrapL, wrapL]
    rw [eval_ssubst h a env _ _ (Nat.zero_le 0), eval_fromTerm, eval_swrapL lBody h a env j x]

def sIterApp (g : STerm) : Nat → STerm → STerm
  | 0, x => x
  | m + 1, x => .app g (sIterApp g m x)

theorem eval_sIterApp (h a env d) (g : STerm) : ∀ m (x : STerm),
    (sIterApp g m x).eval h a env d = iterApp (g.eval h a env d) m (x.eval h a env d)
  | 0, _ => rfl
  | m + 1, x => by simp [sIterApp, iterApp, STerm.eval, eval_sIterApp h a env d g m x]

def sApplyArgs (hd : STerm) : List STerm → STerm
  | [] => hd
  | x :: xs => sApplyArgs (.app hd x) xs

theorem eval_sApplyArgs (h a env d) : ∀ (hd : STerm) (xs : List STerm),
    (sApplyArgs hd xs).eval h a env d = applyArgs (hd.eval h a env d) (xs.map (STerm.eval h a env d))
  | _, [] => rfl
  | hd, x :: xs => eval_sApplyArgs h a env d (.app hd x) xs

def sHasBVar (k : Nat) : STerm → Bool
  | .bvar i => i == k
  | .lam b => sHasBVar (k + 1) b
  | .app f x => sHasBVar k f || sHasBVar k x
  | _ => false

def sUnlift (cut : Nat) : STerm → STerm
  | .bvar i => .bvar (if i < cut then i else i - 1)
  | .lam b => .lam (sUnlift (cut + 1) b)
  | .app f x => .app (sUnlift cut f) (sUnlift cut x)
  | other => other

def sStripK : Nat → STerm → Option STerm
  | 0, t => some t
  | p + 1, .lam b =>
    if sHasBVar 0 b then none
    else
      let inner := sUnlift 0 b
      if inner.slift 0 == b then sStripK p inner else none
  | _ + 1, _ => none

theorem sStripK_sound {p : Nat} {t inner : STerm} (hs : sStripK p t = some inner) :
    swrapK p inner = t := by
  induction p generalizing t with
  | zero => cases hs; rfl
  | succ p ih =>
    cases t with
    | lam b =>
      simp only [sStripK] at hs
      split at hs; · cases hs
      split at hs
      · rename_i heq; simp only [swrapK, ih hs, beq_iff_eq.mp heq]
      · cases hs
    | _ => cases hs

def spushApps : STerm → List STerm → STerm × List STerm
  | .app f x, s => spushApps f (x :: s)
  | hd, s => (hd, s)

theorem spushApps_sound (h a env) : ∀ (hd : STerm) (s : List STerm),
    applyArgs ((spushApps hd s).1.eval h a env 0) ((spushApps hd s).2.map (STerm.eval h a env 0)) =
      applyArgs (hd.eval h a env 0) (s.map (STerm.eval h a env 0))
  | .app f x, s => by simpa [spushApps, applyArgs, STerm.eval] using spushApps_sound h a env f (x :: s)
  | .bvar _, _ | .hVar, _ | .aVar, _ | .svar _, _ | .lam _, _ => rfl

def sHeadStep1 : STerm → Option STerm
  | .app (.lam b) x => some (b.ssubst 0 x)
  | .app f x => (sHeadStep1 f).map (fun f' => .app f' x)
  | _ => none

theorem sHeadStep1_sound {t u : STerm} (hs : sHeadStep1 t = some u) (h a env d) :
    Head (t.eval h a env d) (u.eval h a env d) := by
  induction t generalizing u with
  | bvar _ | hVar | aVar | svar _ | lam _ => cases hs
  | app f x ihf _ =>
    cases f with
    | lam b =>
      simp only [sHeadStep1] at hs; cases hs
      simp only [STerm.eval, eval_ssubst h a env b x (Nat.zero_le d)]; exact .root
    | bvar _ | hVar | aVar | svar _ => simp [sHeadStep1] at hs
    | app f1 f2 =>
      simp only [sHeadStep1, Option.map] at hs
      cases hf : sHeadStep1 (.app f1 f2) with
      | none => rw [hf] at hs; cases hs
      | some f' => rw [hf] at hs; cases hs; exact .left (ihf hf)

def sHeadWalk : Nat → STerm → Option STerm
  | 0, t => some t
  | k + 1, t => match sHeadStep1 t with | none => none | some u => sHeadWalk k u

theorem sHeadWalk_sound : ∀ {k t u}, sHeadWalk k t = some u →
    ∀ h a env d, HStep (k > 0) (t.eval h a env d) (u.eval h a env d)
  | 0, _, _, hs, _, _, _, _ => by cases hs; exact .refl _
  | k + 1, t, u, hs, h, a, env, d => by
    simp only [sHeadWalk] at hs
    cases h1 : sHeadStep1 t with
    | none => rw [h1] at hs; cases hs
    | some mid =>
      rw [h1] at hs
      simpa using HStep.trans (.ofHead (sHeadStep1_sound h1 h a env d)) (sHeadWalk_sound hs h a env d)

def sBetaAt : List Bool → STerm → Option STerm
  | [], .app (.lam b) x => some (b.ssubst 0 x)
  | false :: ds, .lam b => (sBetaAt ds b).map .lam
  | false :: ds, .app f x => (sBetaAt ds f).map (fun f' => .app f' x)
  | true :: ds, .app f x => (sBetaAt ds x).map (.app f)
  | _, _ => none

theorem sBetaAt_sound : ∀ {ds t u}, sBetaAt ds t = some u →
    ∀ h a env d, Beta (t.eval h a env d) (u.eval h a env d)
  | [], .app (.lam b) x, _, hs, h, a, env, d => by
    cases hs; simp only [STerm.eval, eval_ssubst h a env b x (Nat.zero_le d)]; exact .root
  | false :: ds, .lam b, _, hs, h, a, env, d => by
    simp only [sBetaAt, Option.map] at hs
    cases hb : sBetaAt ds b with
    | none => rw [hb] at hs; cases hs
    | some b' => rw [hb] at hs; cases hs; exact .body (sBetaAt_sound hb h a env (d + 1))
  | false :: ds, .app f x, _, hs, h, a, env, d => by
    simp only [sBetaAt, Option.map] at hs
    cases hf : sBetaAt ds f with
    | none => rw [hf] at hs; cases hs
    | some f' => rw [hf] at hs; cases hs; exact .left (sBetaAt_sound hf h a env d)
  | true :: ds, .app f x, _, hs, h, a, env, d => by
    simp only [sBetaAt, Option.map] at hs
    cases hx : sBetaAt ds x with
    | none => rw [hx] at hs; cases hs
    | some x' => rw [hx] at hs; cases hs; exact .right (sBetaAt_sound hx h a env d)

def sBetaWalk : List (List Bool) → STerm → Option STerm
  | [], t => some t
  | p :: ps, t => match sBetaAt p t with | none => none | some u => sBetaWalk ps u

theorem sBetaWalk_sound : ∀ {ps t u}, sBetaWalk ps t = some u →
    ∀ h a env d, Steps (t.eval h a env d) (u.eval h a env d)
  | [], _, _, hs, _, _, _, _ => by cases hs; exact .refl
  | p :: ps, t, _, hs, h, a, env, d => by
    simp only [sBetaWalk] at hs
    cases hb : sBetaAt p t with
    | none => rw [hb] at hs; cases hs
    | some mid => rw [hb] at hs; exact .next (sBetaAt_sound hb h a env d) (sBetaWalk_sound hs h a env d)

-- Section 4: Five Decidable Checks (`Absorber`, `G`, `C`, `Seed`, `Entry`)

def checkAbsorber (sp : MultiSlotSpec) (absK : Nat) : Bool :=
  if absK == 0 then false
  else
    let args := (List.range sp.r).map STerm.svar
    sHeadWalk absK (sApplyArgs ((STerm.fromTerm sp.lBody).ssubst 0 .aVar) args) == some .aVar

theorem checkAbsorber_sound {sp : MultiSlotSpec} {absK : Nat} (hc : checkAbsorber sp absK = true) :
    ∀ x (us : List Term), us.length = sp.r → HStep true (applyArgs (subst 0 x sp.lBody) us) x := by
  unfold checkAbsorber at hc
  split at hc; · cases hc
  rename_i hk0
  have hk : absK ≠ 0 := fun h => hk0 (beq_iff_eq.mpr h)
  have hwk := beq_iff_eq.mp hc
  intro x us hlen
  let env : Nat → Term := fun i => us.getD i (var 0)
  have hhs := sHeadWalk_sound hwk (var 0) x env 0
  simp only [show (absK > 0) = true by simp; omega, eval_sApplyArgs,
    eval_ssubst (var 0) x env _ .aVar (Nat.zero_le 0), eval_fromTerm, STerm.eval, lift0] at hhs
  have hmap : ((List.range sp.r).map STerm.svar).map (STerm.eval (var 0) x env 0) = us := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2; simp [env, STerm.eval, lift0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rwa [hmap] at hhs

def checkG (sp : MultiSlotSpec) (gK : Nat) : Bool :=
  if gK == 0 then false
  else sHeadWalk gK (.app ((STerm.fromTerm sp.gBody).ssubst 0 .hVar) .aVar) == some (.app .hVar (swrapK sp.p .aVar))

theorem checkG_sound {sp : MultiSlotSpec} {gK : Nat} (hc : checkG sp gK = true) :
    ∀ h x, HStep true (app (subst 0 h sp.gBody) x) (app h (wrapK sp.p x)) := by
  unfold checkG at hc
  split at hc; · cases hc
  rename_i hk0
  have hk : gK ≠ 0 := fun h => hk0 (beq_iff_eq.mpr h)
  have hwk := beq_iff_eq.mp hc
  intro h x
  have hhs := sHeadWalk_sound hwk h x (fun _ => var 0) 0
  simpa [show (gK > 0) = true by simp; omega, STerm.eval, eval_ssubst h x _ _ .hVar (Nat.zero_le 0),
    eval_fromTerm, eval_swrapK, lift0] using hhs

def checkC (sp : MultiSlotSpec) (cK : Nat) : Bool :=
  if cK == 0 then false
  else
    let lhs := STerm.app ((STerm.fromTerm sp.cBody).ssubst 0 .hVar) (swrapK sp.p .aVar)
    let rhs := sIterApp ((STerm.fromTerm sp.gBody).ssubst 0 .hVar) sp.q ((STerm.fromTerm sp.lBody).ssubst 0 .aVar)
    sHeadWalk cK lhs == some rhs

theorem checkC_sound {sp : MultiSlotSpec} {cK : Nat} (hc : checkC sp cK = true) :
    ∀ h a, HStep true (app (subst 0 h sp.cBody) (wrapK sp.p a))
      (iterApp (subst 0 h sp.gBody) sp.q (subst 0 a sp.lBody)) := by
  unfold checkC at hc
  split at hc; · cases hc
  rename_i hk0
  have hk : cK ≠ 0 := fun h => hk0 (beq_iff_eq.mpr h)
  have hwk := beq_iff_eq.mp hc
  intro h a
  have hhs := sHeadWalk_sound hwk h a (fun _ => var 0) 0
  simpa [show (cK > 0) = true by simp; omega, STerm.eval, eval_sIterApp,
    eval_ssubst h a _ _ .hVar (Nat.zero_le 0), eval_ssubst h a _ _ .aVar (Nat.zero_le 0),
    eval_fromTerm, eval_swrapK, lift0] using hhs

def checkAllSlots (sp : MultiSlotSpec) (args : List STerm) : Nat → List (List (List Bool)) → Bool
  | _, [] => true
  | j, ps :: rest =>
    match args[sp.r * j]? with
    | none => false
    | some aj =>
      match sStripK sp.p aj with
      | none => false
      | some ej =>
        let target := (STerm.fromTerm sp.cBody).ssubst 0 .aVar
        sBetaWalk ps (ej.substA (swrapL sp.lBody j .aVar) 0) == some target &&
        checkAllSlots sp args (j + 1) rest

theorem checkAllSlots_sound {sp : MultiSlotSpec} {h0 : Term} {args : List STerm} :
    ∀ {start : Nat} {paths : List (List (List Bool))},
      checkAllSlots sp args start paths = true →
      ∀ j, start ≤ j → j < start + paths.length →
        ∀ a c, Good sp.cBody h0 c → Steps a (wrapL sp.lBody j c) →
          ∃ u, (args.map (STerm.eval h0 a (fun _ => var 0) 0))[sp.r * j]? = some (wrapK sp.p u) ∧
            Good sp.cBody h0 u := by
  intro start paths
  induction paths generalizing start with
  | nil => intro _ j hge hlt; simp at hlt; omega
  | cons ps rest ih =>
    intro hc j hge hlt a c hgc hsa
    simp only [checkAllSlots] at hc
    cases haj : args[sp.r * start]? with
    | none => rw [haj] at hc; cases hc
    | some aj =>
      rw [haj] at hc; dsimp only at hc
      cases hsk : sStripK sp.p aj with
      | none => rw [hsk] at hc; cases hc
      | some ej =>
        rw [hsk] at hc; dsimp only at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hbw, hrest⟩ := hc
        by_cases heq : j = start
        · subst heq
          refine ⟨ej.eval h0 a (fun _ => var 0) 0, ?_, ?_⟩
          · simp [haj, ← sStripK_sound hsk, eval_swrapK]
          · have h1 := eval_steps_a (h := h0) (env := fun _ => var 0) hsa ej 0
            have h2 := sBetaWalk_sound hbw h0 c (fun _ => var 0) 0
            rw [eval_substA, eval_swrapL, eval_ssubst h0 c _ _ .aVar (Nat.zero_le 0), eval_fromTerm] at h2
            simp only [STerm.eval, lift0] at h2
            exact .back (h1.trans h2) (.step hgc)
        · exact ih hrest j (by omega) (by simp at hlt; omega) a c hgc hsa

def checkSeed (sp : MultiSlotSpec) (h0 : Term) (seedK n0 : Nat)
    (slotPaths : List (List (List Bool))) : Bool :=
  if seedK == 0 || n0 < 2 || slotPaths.length != n0 then false
  else
    match sHeadWalk seedK (.app (.fromTerm h0) (swrapK sp.p .aVar)) with
    | none => false
    | some res =>
      let (hd, args) := spushApps res []
      hd == .aVar && args.length == sp.r * n0 && checkAllSlots sp args 0 slotPaths

theorem checkSeed_sound {sp : MultiSlotSpec} {h0 : Term} {seedK n0 slotPaths}
    (hc : checkSeed sp h0 seedK n0 slotPaths = true) : GoodProp sp h0 h0 := by
  unfold checkSeed at hc
  split at hc; · cases hc
  rename_i hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hok
  obtain ⟨⟨hk0, hn0⟩, hplen⟩ := hok
  have hplen_eq : slotPaths.length = n0 := Classical.not_not.mp hplen
  cases hwk : sHeadWalk seedK (.app (.fromTerm h0) (swrapK sp.p .aVar)) with
  | none => rw [hwk] at hc; cases hc
  | some res =>
    rw [hwk] at hc; simp only at hc
    generalize hsp : spushApps res [] = pair at hc
    obtain ⟨hd, args⟩ := pair
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hlen⟩, hslots⟩ := hc
    refine ⟨n0, by omega, fun a => ?_⟩
    let env : Nat → Term := fun _ => var 0
    refine ⟨args.map (STerm.eval h0 a env 0), by simp [hlen], ?_, ?_⟩
    · have hs := sHeadWalk_sound hwk h0 a env 0
      simp only [show (seedK > 0) = true by simp; omega, STerm.eval, eval_fromTerm, eval_swrapK, lift0] at hs
      have hp := spushApps_sound h0 a env res []
      rw [hsp] at hp
      simpa [applyArgs, STerm.eval, lift0] using hp ▸ hs
    · intro j hj c hgc hsa
      exact checkAllSlots_sound hslots j (Nat.zero_le j) (by omega) a c hgc hsa

def checkEntry (sp : MultiSlotSpec) (t h0 : Term) (entryK : Nat)
    (entryPaths : List (List Bool)) : Bool :=
  match sHeadWalk entryK (.fromTerm t) with
  | none => false
  | some res =>
    match spushApps res [] with
    | (hd, a0 :: _) =>
      if hd != .fromTerm h0 then false
      else
        match sStripK sp.p a0 with
        | none => false
        | some e => sBetaWalk entryPaths e == some (.fromTerm (subst 0 h0 sp.cBody))
    | _ => false

theorem checkEntry_sound {sp : MultiSlotSpec} {t h0 : Term} {entryK entryPaths}
    (hc : checkEntry sp t h0 entryK entryPaths = true)
    (heval : ∀ h, Good sp.cBody h0 h → GoodProp sp h0 h) : ¬ HasNormalForm t := by
  unfold checkEntry at hc
  cases hwk : sHeadWalk entryK (.fromTerm t) with
  | none => rw [hwk] at hc; cases hc
  | some res =>
    rw [hwk] at hc; dsimp only at hc
    generalize hsp : spushApps res [] = pair at hc
    obtain ⟨hd, stk⟩ := pair
    cases stk with
    | nil => cases hc
    | cons a0 rest =>
      dsimp only at hc
      split at hc; · cases hc
      rename_i hhd
      have rfl_hd : hd = .fromTerm h0 := Classical.not_not.mp (by simpa [bne_iff_ne] using hhd)
      subst rfl_hd
      cases hsk : sStripK sp.p a0 with
      | none => rw [hsk] at hc; cases hc
      | some e =>
        rw [hsk] at hc; dsimp only at hc
        have hbw := beq_iff_eq.mp hc
        let env : Nat → Term := fun _ => var 0
        have ht_steps : Steps t (applyArgs (app h0 (wrapK sp.p (e.eval h0 h0 env 0)))
            (rest.map (STerm.eval h0 h0 env 0))) := by
          have hs := (sHeadWalk_sound hwk h0 h0 env 0).steps
          have hp := spushApps_sound h0 h0 env res []
          rw [hsp] at hp
          simp only [eval_fromTerm, List.map_cons, List.map_nil, applyArgs] at hs hp
          rw [← hp, ← sStripK_sound hsk, eval_swrapK] at hs
          exact hs
        have he_good : Good sp.cBody h0 (e.eval h0 h0 env 0) := by
          have hs := sBetaWalk_sound hbw h0 h0 env 0
          rw [eval_fromTerm] at hs
          exact .back hs (.step .seed)
        intro hnf
        obtain ⟨k, hst0⟩ := Height.standard hnf
        obtain ⟨k1, _, hst1⟩ := hst0.mono ht_steps
        obtain ⟨k2, _, hst2⟩ := stops_applyArgs_head hst1
        exact good_div_stops heval k2 h0 _ (.seed (cBody := sp.cBody) (h0 := h0)) he_good hst2

-- Section 5: Combined Certificate & Wire Parser (`BKC`)

def checkKConveyorCert (t : Term) (sp : MultiSlotSpec) (h0 : Term)
    (absK gK cK seedK n0 : Nat) (slotPaths : List (List (List Bool)))
    (entryK : Nat) (entryPaths : List (List Bool)) : Bool :=
  (sp.q >= 2) && (sp.r >= 1) &&
  checkAbsorber sp absK &&
  checkG sp gK &&
  checkC sp cK &&
  checkSeed sp h0 seedK n0 slotPaths &&
  checkEntry sp t h0 entryK entryPaths

theorem checkKConveyorCert_sound {t : Term} {sp : MultiSlotSpec} {h0 : Term}
    {absK gK cK seedK n0 slotPaths entryK entryPaths}
    (hc : checkKConveyorCert t sp h0 absK gK cK seedK n0 slotPaths entryK entryPaths = true) :
    ¬ HasNormalForm t := by
  unfold checkKConveyorCert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hq, hr⟩, habs⟩, hG⟩, hC⟩, hseed⟩, hentry⟩ := hc
  have hstep : ∀ h, GoodProp sp h0 h → GoodProp sp h0 (subst 0 h sp.cBody) :=
    fun _ hh => step_goodProp hq hr (checkAbsorber_sound habs) (checkG_sound hG) (checkC_sound hC) hh
  exact checkEntry_sound hentry (good_eval_all (checkSeed_sound hseed) hstep)

def parseBitPath (s : String) : Option (List Bool) :=
  if s == "-" then some []
  else s.toList.mapM fun
    | '0' => some false
    | '1' => some true
    | _ => none

def parsePathList (s : String) : Option (List (List Bool)) :=
  if s == "." then some []
  else (s.splitOn ",").mapM parseBitPath

def parseSlotPaths (s : String) : Option (List (List (List Bool))) :=
  if s == "." then some []
  else (s.splitOn ";").mapM parsePathList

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

/-- Wire format:
    `BKC <term_blc> <cBody_blc> <gBody_blc> <lBody_blc> <h0_blc> <p> <r> <q> <absK> <gK> <cK> <seedK> <n0> <slotPaths> <entryK> <entryPaths>`. -/
def verifyKConveyorTerm (t : Term) (rest : List String) : Bool :=
  match rest with
  | [cBits, gBits, lBits, h0Bits, pS, rS, qS, absKS, gKS, cKS, seedKS, n0S, spS, entryKS, epS] =>
    match parseOpenBlc cBits, parseOpenBlc gBits,
          parseOpenBlc lBits, parseOpenBlc h0Bits,
          pS.toNat?, rS.toNat?, qS.toNat?,
          absKS.toNat?, gKS.toNat?, cKS.toNat?, seedKS.toNat?, n0S.toNat?,
          parseSlotPaths spS, entryKS.toNat?, parsePathList epS with
    | some cBody, some gBody, some lBody, some h0,
      some p, some r, some q,
      some absK, some gK, some cK, some seedK, some n0,
      some slotPaths, some entryK, some entryPaths =>
      checkKConveyorCert t ⟨cBody, gBody, lBody, p, r, q⟩ h0 absK gK cK seedK n0 slotPaths entryK entryPaths
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

theorem verifyKConveyorTerm_sound {t : Term} {rest : List String}
    (hv : verifyKConveyorTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyKConveyorTerm at hv
  split at hv
  · split at hv
    · exact checkKConveyorCert_sound hv
    · cases hv
  · cases hv

def verifyBlcKConveyorLine (args : List String) : Bool :=
  match args with
  | "BKC" :: bits :: rest =>
    match parseBlc bits with
    | none => false
    | some t => verifyKConveyorTerm t rest
  | _ => false

theorem verifyBlcKConveyorLine_sound {args : List String}
    (hv : verifyBlcKConveyorLine args = true) :
    ∃ bits rest t, args = "BKC" :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcKConveyorLine at hv
  split at hv
  · rename_i bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at hv
    | some t => simp only [hp] at hv; exact ⟨bits, rest, t, rfl, hp, verifyKConveyorTerm_sound hv⟩
  · cases hv

end Limb.Theory.KConveyor
