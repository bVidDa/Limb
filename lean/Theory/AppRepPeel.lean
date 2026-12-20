import Verify
import Height
import Theory.DecoratedChurch
import Theory.WordMachinesCore
import Theory.KrivineParam

/-!
`AppRepPeel.lean` — Open-Wrapper Repeated-Application `K`-Peel Divergence Engine (`BAR`).

Proves pure-β divergence (`¬ HasNormalForm t`) for self-applying combinators whose
state grows by repeated application of an *open* argument under a binder:
  `P(D, n) := λx. applyArgs (app x D) (repList n [λ_. x])` (where `D` is `closed 1`),
combining:
1. Exponential backward-`K`-peeling (`∀ n k rest, k ≤ n → HStep true (P D n (K^{n+1-k} (P D n)) :: rest) (P D n :: rest)`).
2. Symbolic polymorphic `n → n + 1` loop verification (`∀ n, P D n (P D n) →+ applyArgs (P D (n+1) (P D (n+1))) extra`)
   using `Q(z) := λx. app (app z x) (λ_. x)` and 1-step inner β-contraction `Q(P D n) →β P D (n + 1)`.
3. `Height.Stops` strong induction (`HStep true` strictly decreases `Stops`).

Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`,
standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Limb.Theory.AppRepPeel
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify
open Limb.Theory.WordMachines Limb.Theory.DecoratedChurch
open Limb.Theory.KrivineParam (repList repList_add)

-- ============================================================================
-- Section 1: `HStep`, `lift0`, `wrapK`, & Pure-β Helpers
-- ============================================================================

inductive HStep : Bool → Term → Term → Prop where
  | ofSteps : Steps t u → HStep false t u
  | ofHead  : Head t u → HStep true t u
  | trans   : HStep s1 t u → HStep s2 u v → HStep (s1 || s2) t v

theorem HStep.refl (t : Term) : HStep false t t := .ofSteps .refl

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
  | _, _, _, .ofSteps p, _, hs => by
    obtain ⟨j, hj, hst⟩ := hs.mono p
    exact ⟨j, hj, hst⟩
  | _, _, _, .ofHead h, _, hs => by
    obtain ⟨j, hj, hst⟩ := hs.tail h
    exact ⟨j, hj, hst⟩
  | _, _, _, .trans (s1 := s1) (s2 := s2) p q, _, hs => by
    obtain ⟨j1, h1, hs1⟩ := p.stops hs
    obtain ⟨j2, h2, hs2⟩ := q.stops hs1
    refine ⟨j2, ?_, hs2⟩
    cases s1 <;> cases s2 <;> simp at h1 h2 ⊢ <;> omega

theorem stops_applyArgs_head {f : Term} {args : List Term} {k : Nat}
    (hs : Stops (applyArgs f args) k) : ∃ j, j ≤ k ∧ Stops f j := by
  induction args generalizing f k with
  | nil => exact ⟨k, Nat.le_refl _, hs⟩
  | cons a rest ih =>
    obtain ⟨j1, h1, hs1⟩ := ih hs
    obtain ⟨j2, h2, hs2⟩ := Height.project hs1 rfl
    exact ⟨j2, Nat.le_trans h2 h1, hs2⟩

def lift0 : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lift 0 (lift0 k t)

def wrapK : Nat → Term → Term
  | 0, t => t
  | p + 1, t => lam (lift 0 (wrapK p t))

def termClosed (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | lam b => termClosed (d + 1) b
  | app f a => termClosed d f && termClosed d a

theorem lift_closed {d cut : Nat} (hle : d ≤ cut) {t : Term} (hc : termClosed d t = true) :
    lift cut t = t := by
  induction t generalizing d cut with
  | var i => simp only [termClosed, decide_eq_true_eq] at hc; simp [lift, show i < cut by omega]
  | lam _ ih => exact congrArg lam (ih (Nat.succ_le_succ hle) hc)
  | app _ _ ihf iha =>
    simp only [termClosed, Bool.and_eq_true] at hc
    simp [lift, ihf hle hc.1, iha hle hc.2]

theorem lift_lift0 {cut d : Nat} (hle : cut ≤ d) (t : Term) :
    lift cut (lift0 d t) = lift0 (d + 1) t := by
  induction d generalizing cut with
  | zero =>
    cases cut with
    | zero => rfl
    | succ _ => omega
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

theorem applyArgs_subst (k : Nat) (u f : Term) (args : List Term) :
    subst k u (applyArgs f args) = applyArgs (subst k u f) (args.map (subst k u)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (app f a)

theorem applyArgs_append (f : Term) (a b : List Term) :
    applyArgs f (a ++ b) = applyArgs (applyArgs f a) b := by
  induction a generalizing f with
  | nil => rfl
  | cons x _ ih => exact ih (app f x)

theorem repList_map (n : Nat) (x : Term) (f : Term → Term) :
    (repList n [x]).map f = repList n [f x] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repList, ih]

theorem repList_length (n : Nat) (x : Term) : (repList n [x]).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repList, ih]

-- ============================================================================
-- Section 2: `P(D, n)` Family & Exponential Backward-`K`-Peel Theorem
-- ============================================================================

/-- `P D n := λx. applyArgs (app x D) (repList n [λ_. x])` (`D` is `closed 1`, var 0 = `x`). -/
def appRepP1 (D : Term) (n : Nat) : Term :=
  lam (applyArgs (app (var 0) D) (repList n [lam (var 1)]))

/-- `stepQ z := λx. app (app z x) (λ_. x)`. -/
def stepQ (z : Term) : Term :=
  lam (app (app (lift 0 z) (var 0)) (lam (var 1)))

theorem appRepP1_closed {D : Term} (hc : termClosed 1 D = true) (n : Nat) :
    termClosed 0 (appRepP1 D n) = true := by
  simp only [appRepP1, termClosed]
  have go : ∀ (f : Term) (k : Nat), termClosed 1 f = true →
      termClosed 1 (applyArgs f (repList k [lam (var 1)])) = true := by
    intro f k hf
    induction k generalizing f with
    | zero => exact hf
    | succ k ih =>
      simp only [repList, List.cons_append, List.nil_append, applyArgs]
      exact ih _ (by simp [termClosed, hf])
  exact go _ n (by simp [termClosed, hc])

theorem appRepP1_beta {D : Term} (n : Nat) (x : Term) :
    Head (app (appRepP1 D n) x) (applyArgs (app x (subst 0 x D)) (repList n [wrapK 1 x])) := by
  have h1 : Head (app (appRepP1 D n) x) (subst 0 x (applyArgs (app (var 0) D) (repList n [lam (var 1)]))) :=
    .root
  rw [applyArgs_subst, subst, subst, repList_map] at h1
  simpa [subst, wrapK] using h1

theorem subst_self_closed {k : Nat} {t : Term} (hc : termClosed (k + 1) t = true) :
    subst k (var k) t = t := by
  induction t generalizing k with
  | var i =>
    simp only [termClosed, decide_eq_true_eq] at hc
    simp only [subst]
    by_cases h1 : i < k
    · simp [h1]
    · have : i = k := by omega
      subst this; simp [h1]
  | lam _ ih =>
    simp only [termClosed] at hc
    exact congrArg lam (by simpa [lift] using ih hc)
  | app _ _ ihf iha =>
    simp only [termClosed, Bool.and_eq_true] at hc
    simp [subst, ihf hc.1, iha hc.2]

theorem stepQ_appRepP1_beta {D : Term} (hc : termClosed 1 D = true) (n : Nat) :
    Beta (stepQ (appRepP1 D n)) (appRepP1 D (n + 1)) := by
  unfold stepQ
  rw [lift_closed (Nat.zero_le 0) (appRepP1_closed hc n)]
  have hbody_cl : termClosed 1 (applyArgs (app (var 0) D) (repList n [lam (var 1)])) = true := by
    have h0 := appRepP1_closed hc n
    simpa [appRepP1, termClosed] using h0
  have hsub0 : subst 0 (var 0) (applyArgs (app (var 0) D) (repList n [lam (var 1)])) =
      applyArgs (app (var 0) D) (repList n [lam (var 1)]) :=
    subst_self_closed hbody_cl
  have hrep : appRepP1 D (n + 1) =
      lam (app (applyArgs (app (var 0) D) (repList n [lam (var 1)])) (lam (var 1))) := by
    simp only [appRepP1]
    congr 1
    rw [repList_add, applyArgs_append]; rfl
  rw [hrep]
  refine .body (.left ?_)
  have hr : Beta (app (appRepP1 D n) (var 0))
      (subst 0 (var 0) (applyArgs (app (var 0) D) (repList n [lam (var 1)]))) := .root
  rwa [hsub0] at hr

theorem wrapK_eat {u : Term} : ∀ (m : Nat) (args : List Term) (rest : List Term),
    args.length = m →
    HStep (m > 0) (applyArgs (wrapK m u) (args ++ rest)) (applyArgs u rest)
  | 0, [], rest, _ => HStep.refl _
  | m + 1, a :: args, rest, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h1 : HStep true (applyArgs (wrapK (m + 1) u) ((a :: args) ++ rest))
        (applyArgs (wrapK m u) (args ++ rest)) := by
      simp only [List.cons_append, applyArgs, wrapK]
      have hr : Head (app (lam (lift 0 (wrapK m u))) a) (wrapK m u) := by
        simpa [sub_lift] using (Head.root (b := lift 0 (wrapK m u)) (a := a))
      exact (HStep.ofHead hr).applyArgs (args ++ rest)
    have h2 := wrapK_eat (u := u) m args rest hlen
    simpa using HStep.trans h1 h2

/-- **Exponential Backward-`K`-Peel Theorem**:
    For ANY `D`, ANY `n : Nat`, ANY `k ≤ n`, and ANY stack tail `rest`:
      `P D n (K^{n + 1 - k} (P D n)) rest →+ P D n rest`! -/
theorem appRepP1_kpeel {D : Term} (n : Nat) :
    ∀ k, k ≤ n → ∀ rest,
      HStep true (applyArgs (appRepP1 D n) (wrapK (n + 1 - k) (appRepP1 D n) :: rest))
        (applyArgs (appRepP1 D n) rest) := by
  intro k; induction k with
  | zero =>
    intro _ rest
    have h1 : HStep true
        (applyArgs (appRepP1 D n) (wrapK (n + 1) (appRepP1 D n) :: rest))
        (applyArgs (wrapK (n + 1) (appRepP1 D n))
          ((subst 0 (wrapK (n + 1) (appRepP1 D n)) D :: repList n [wrapK (n + 2) (appRepP1 D n)]) ++ rest)) := by
      simp only [applyArgs, List.cons_append, applyArgs_append]
      have hb := appRepP1_beta (D := D) n (wrapK (n + 1) (appRepP1 D n))
      simpa [wrapK] using (HStep.ofHead hb).applyArgs rest
    have h2 := wrapK_eat (u := appRepP1 D n) (n + 1)
      (subst 0 (wrapK (n + 1) (appRepP1 D n)) D :: repList n [wrapK (n + 2) (appRepP1 D n)]) rest
      (by simp [repList_length])
    simpa using HStep.trans h1 h2
  | succ k ih =>
    intro hle rest
    let dArg := subst 0 (wrapK (n - k) (appRepP1 D n)) D
    let X := wrapK (n + 1 - k) (appRepP1 D n)
    have hx_eq : wrapK (n - k + 1) (appRepP1 D n) = X := by
      simp only [X]; congr 1; omega
    have h1 : HStep true
        (applyArgs (appRepP1 D n) (wrapK (n - k) (appRepP1 D n) :: rest))
        (applyArgs (wrapK (n - k) (appRepP1 D n)) ((dArg :: repList n [X]) ++ rest)) := by
      simp only [applyArgs, List.cons_append, applyArgs_append]
      have hb := appRepP1_beta (D := D) n (wrapK (n - k) (appRepP1 D n))
      simpa [dArg, wrapK, ← hx_eq] using (HStep.ofHead hb).applyArgs rest
    have hsplit : repList n [X] = repList (n - k - 1) [X] ++ repList (k + 1) [X] := by
      rw [← repList_add]; congr 1; omega
    have harg_eq : (dArg :: repList n [X]) ++ rest =
        (dArg :: repList (n - k - 1) [X]) ++ (repList (k + 1) [X] ++ rest) := by
      rw [hsplit]; simp [List.append_assoc]
    have h2 : HStep (n - k > 0)
        (applyArgs (wrapK (n - k) (appRepP1 D n)) ((dArg :: repList n [X]) ++ rest))
        (applyArgs (appRepP1 D n) (repList (k + 1) [X] ++ rest)) := by
      rw [harg_eq]
      exact wrapK_eat (u := appRepP1 D n) (n - k) (dArg :: repList (n - k - 1) [X]) _
        (by simp [repList_length]; omega)
    have hpeel_many : ∀ m tail,
        HStep (m > 0) (applyArgs (appRepP1 D n) (repList m [X] ++ tail)) (applyArgs (appRepP1 D n) tail) := by
      intro m; induction m with
      | zero => intro tail; exact HStep.refl _
      | succ m ihm =>
        intro tail
        simp only [repList, List.cons_append, List.nil_append]
        have hs1 := ih (by omega) (repList m [X] ++ tail)
        have hs2 := ihm tail
        simpa [X] using HStep.trans hs1 hs2
    have h3 := hpeel_many (k + 1) rest
    simpa [show n + 1 - (k + 1) = n - k by omega] using HStep.trans (HStep.trans h1 h2) h3

theorem appRepP1_kpeel1 (D : Term) (n : Nat) (rest : List Term) :
    HStep true (applyArgs (appRepP1 D n) (wrapK 1 (appRepP1 D n) :: rest))
      (applyArgs (appRepP1 D n) rest) := by
  simpa [show n + 1 - n = 1 by omega] using appRepP1_kpeel (D := D) n n (Nat.le_refl n) rest

-- ============================================================================
-- Section 3: Symbolic `n → n + 1` Loop Checker & Full Soundness
-- ============================================================================

inductive ATerm where
  | bvar (i : Nat)
  | pVar
  | lam  (b : ATerm)
  | app  (f a : ATerm)
  deriving DecidableEq

def ATerm.fromTerm : Term → ATerm
  | .var i => .bvar i
  | .lam b => .lam (fromTerm b)
  | .app f a => .app (fromTerm f) (fromTerm a)

def ATerm.alift (cut : Nat) : ATerm → ATerm
  | .bvar i => .bvar (if i < cut then i else i + 1)
  | .pVar => .pVar
  | .lam b => .lam (b.alift (cut + 1))
  | .app f a => .app (f.alift cut) (a.alift cut)

def ATerm.asubst : ATerm → Nat → ATerm → ATerm
  | .bvar i, k, u => if i < k then .bvar i else if i == k then u else .bvar (i - 1)
  | .pVar, _, _ => .pVar
  | .lam b, k, u => .lam (b.asubst (k + 1) (u.alift 0))
  | .app f a, k, u => .app (f.asubst k u) (a.asubst k u)

def ATerm.eval (p : Term) (d : Nat) : ATerm → Term
  | .bvar i => .var i
  | .pVar => lift0 d p
  | .lam b => .lam (b.eval p (d + 1))
  | .app f a => .app (f.eval p d) (a.eval p d)

theorem aeval_fromTerm (p d) (t : Term) : (ATerm.fromTerm t).eval p d = t := by
  induction t generalizing d with
  | var _ => rfl | lam _ ih => exact congrArg lam (ih _) | app _ _ f a => simp [ATerm.fromTerm, ATerm.eval, f, a]

theorem aeval_alift (p) (e : ATerm) :
    ∀ {d cut} (_ : cut ≤ d), (e.alift cut).eval p (d + 1) = lift cut (e.eval p d) := by
  induction e with
  | bvar _ => intros; simp [ATerm.alift, ATerm.eval, lift]
  | pVar => intro _ _ hle; simp [ATerm.alift, ATerm.eval, lift_lift0 hle]
  | lam _ ih => intro _ _ hle; exact congrArg lam (ih (Nat.succ_le_succ hle))
  | app _ _ f a => intro _ _ hle; simp [ATerm.alift, ATerm.eval, lift, f hle, a hle]

theorem aeval_asubst (p) (e : ATerm) :
    ∀ (u : ATerm) {d k} (_ : k ≤ d),
      (e.asubst k u).eval p d = subst k (u.eval p d) (e.eval p (d + 1)) := by
  induction e with
  | bvar i =>
    intro u d k _; simp only [ATerm.asubst, ATerm.eval, subst]
    by_cases h1 : i < k; · simp [h1, ATerm.eval]
    by_cases h2 : i = k; · subst h2; simp [h1]
    simp [h1, h2, beq_false_of_ne h2, ATerm.eval]
  | pVar => intro _ _ _ hle; simp [ATerm.asubst, ATerm.eval, ← lift_lift0 hle, sub_lift]
  | lam _ ih =>
    intro u d _ hle; simp only [ATerm.asubst, ATerm.eval, subst]
    rw [ih _ (Nat.succ_le_succ hle), aeval_alift p u (Nat.zero_le d)]
  | app _ _ f a => intro u _ _ hle; simp [ATerm.asubst, ATerm.eval, subst, f u hle, a u hle]

def apushApps : ATerm → List ATerm → ATerm × List ATerm
  | .app f x, s => apushApps f (x :: s)
  | hd, s => (hd, s)

theorem apushApps_sound (p) : ∀ (hd : ATerm) (s : List ATerm),
    applyArgs ((apushApps hd s).1.eval p 0) ((apushApps hd s).2.map (ATerm.eval p 0)) =
      applyArgs (hd.eval p 0) (s.map (ATerm.eval p 0))
  | .app f x, s => by simpa [apushApps, applyArgs, ATerm.eval] using apushApps_sound p f (x :: s)
  | .bvar _, _ | .pVar, _ | .lam _, _ => rfl

def aHeadWalk : Nat → ATerm → List ATerm → Option (ATerm × List ATerm)
  | 0, hd, s => some (apushApps hd s)
  | k + 1, hd, s =>
    match apushApps hd s with
    | (.lam b, x :: tl) => aHeadWalk k (b.asubst 0 x) tl
    | _ => none

theorem aHeadWalk_sound : ∀ {k hd s hd' s'},
    aHeadWalk k hd s = some (hd', s') →
    ∀ p rest, HStep (k > 0)
      (applyArgs (hd.eval p 0) (s.map (ATerm.eval p 0) ++ rest))
      (applyArgs (hd'.eval p 0) (s'.map (ATerm.eval p 0) ++ rest))
  | 0, hd, s, hd', s', h, p, rest => by
    simp only [aHeadWalk, Option.some.injEq] at h
    have hp := apushApps_sound p hd s
    rw [h] at hp
    simp only [applyArgs_append, hp]
    exact HStep.refl _
  | k + 1, hd, s, hd', s', h, p, rest => by
    simp only [aHeadWalk] at h
    generalize hpu : apushApps hd s = pu at h
    cases pu with
    | mk h1 s1 =>
      cases h1 with
      | lam b =>
        cases s1 with
        | nil => cases h
        | cons x tl =>
          have hp := apushApps_sound p hd s
          rw [hpu] at hp
          have hstep1 : HStep true
              (applyArgs (hd.eval p 0) (s.map (ATerm.eval p 0) ++ rest))
              (applyArgs ((b.asubst 0 x).eval p 0) (tl.map (ATerm.eval p 0) ++ rest)) := by
            rw [applyArgs_append, ← hp, ← applyArgs_append]
            simp only [List.map_cons, List.cons_append, applyArgs, ATerm.eval]
            have hr : Head (app (lam (b.eval p 1)) (x.eval p 0)) ((b.asubst 0 x).eval p 0) := by
              rw [aeval_asubst p b x (Nat.zero_le 0)]; exact .root
            exact (HStep.ofHead hr).applyArgs (tl.map (ATerm.eval p 0) ++ rest)
          have hstep2 := aHeadWalk_sound h p rest
          simpa using HStep.trans hstep1 hstep2
      | _ => cases h

def aStepQ : ATerm := .lam (.app (.app .pVar (.bvar 0)) (.lam (.bvar 1)))
def aKStepQ : ATerm := .lam (.lam (.app (.app .pVar (.bvar 0)) (.lam (.bvar 1))))

theorem aeval_aStepQ {p : Term} (hc : termClosed 0 p = true) :
    aStepQ.eval p 0 = stepQ p := by
  simp [aStepQ, stepQ, ATerm.eval, lift0, lift_closed (Nat.zero_le 0) hc]

theorem aeval_aKStepQ {p : Term} (hc : termClosed 0 p = true) :
    aKStepQ.eval p 0 = wrapK 1 (stepQ p) := by
  have hcQ : termClosed 0 (stepQ p) = true := by
    have mono : ∀ {d1 d2} (_ : d1 ≤ d2) {t}, termClosed d1 t = true → termClosed d2 t = true := by
      intro d1 d2 hle t; induction t generalizing d1 d2 with
      | var _ => simp [termClosed]; omega
      | lam _ ih => exact ih (Nat.succ_le_succ hle)
      | app _ _ f a => intro h; simp only [termClosed, Bool.and_eq_true] at h ⊢; exact ⟨f hle h.1, a hle h.2⟩
    simp [stepQ, termClosed, lift_closed (Nat.zero_le 0) hc, mono (Nat.zero_le 1) hc]
  simp only [aKStepQ, wrapK, ATerm.eval, lift0, lift_closed (Nat.zero_le 0) hc, lift_closed (Nat.zero_le 0) hcQ]
  simp [stepQ, lift_closed (Nat.zero_le 0) hc]

def headStep1 : Term → Option Term
  | .app (.lam b) a => some (subst 0 a b)
  | .app f a => (headStep1 f).map (fun f' => .app f' a)
  | _ => none

theorem headStep1_sound {t u : Term} (h : headStep1 t = some u) : Head t u := by
  induction t generalizing u with
  | var _ | lam _ => cases h
  | app f a ihf _ =>
    cases f with
    | lam b => simp [headStep1] at h; subst h; exact .root
    | var _ => simp [headStep1] at h
    | app f1 f2 =>
      simp only [headStep1, Option.map] at h
      cases hf : headStep1 (app f1 f2) with
      | none => rw [hf] at h; cases h
      | some f' => rw [hf] at h; cases h; exact .left (ihf hf)

def headWalk : Nat → Term → Option Term
  | 0, t => some t
  | k + 1, t => match headStep1 t with | none => none | some u => headWalk k u

theorem headWalk_sound : ∀ {k t u}, headWalk k t = some u → Steps t u
  | 0, _, _, h => by cases h; exact .refl
  | k + 1, t, u, h => by
    simp only [headWalk] at h
    cases hs : headStep1 t with
    | none => rw [hs] at h; cases h
    | some mid => rw [hs] at h; exact .next (headStep1_sound hs).beta (headWalk_sound h)

def checkBarCert (t D : Term) (preK n0 loopK : Nat) : Bool :=
  if !termClosed 1 D || loopK == 0 then false
  else if headWalk preK t != some (app (appRepP1 D n0) (appRepP1 D n0)) then false
  else
    let dP := (ATerm.fromTerm D).asubst 0 .pVar
    let dDP := (ATerm.fromTerm D).asubst 0 dP
    match aHeadWalk loopK dP [dDP] with
    | some (hd', a0 :: a1 :: _) => hd' == aStepQ && a0 == aKStepQ && a1 == aStepQ
    | _ => false

theorem checkBarCert_sound {t D : Term} {preK n0 loopK : Nat}
    (hc : checkBarCert t D preK n0 loopK = true) : ¬ HasNormalForm t := by
  unfold checkBarCert at hc
  split at hc; · cases hc
  rename_i hok
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or, Bool.not_eq_false] at hok
  obtain ⟨hDcl, hlk0⟩ := hok
  split at hc; · cases hc
  rename_i hpre
  have hpre_eq : headWalk preK t = some (app (appRepP1 D n0) (appRepP1 D n0)) := by
    simp only [bne_iff_ne] at hpre
    exact Classical.not_not.mp hpre
  have hpre_steps : Steps t (app (appRepP1 D n0) (appRepP1 D n0)) := headWalk_sound hpre_eq
  dsimp only at hc
  let dP := (ATerm.fromTerm D).asubst 0 .pVar
  let dDP := (ATerm.fromTerm D).asubst 0 dP
  cases hwk : aHeadWalk loopK dP [dDP] with
  | none => rw [hwk] at hc; cases hc
  | some res =>
    rw [hwk] at hc
    obtain ⟨hd', s'⟩ := res
    cases s' with
    | nil => cases hc
    | cons a0 tl1 =>
      cases tl1 with
      | nil => cases hc
      | cons a1 tail =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
        have hloop : ∀ n, ∃ extra : List Term,
            HStep true (app (appRepP1 D n) (appRepP1 D n))
              (applyArgs (app (appRepP1 D (n + 1)) (appRepP1 D (n + 1))) extra) := by
          intro n
          let pn := appRepP1 D n
          let pn1 := appRepP1 D (n + 1)
          have hpn_cl : termClosed 0 pn = true := appRepP1_closed hDcl n
          let dp := subst 0 pn D
          let ddp := subst 0 dp D
          have hs0 : HStep true (app pn pn) (applyArgs (app pn dp) (repList n [wrapK 1 pn])) :=
            .ofHead (appRepP1_beta n pn)
          have hs1 : HStep true
              (applyArgs (app pn dp) (repList n [wrapK 1 pn]))
              (applyArgs (app dp ddp) (repList n [wrapK 1 dp] ++ repList n [wrapK 1 pn])) := by
            rw [applyArgs_append]
            exact (HStep.ofHead (appRepP1_beta n dp)).applyArgs (repList n [wrapK 1 pn])
          let rest := repList n [wrapK 1 dp] ++ repList n [wrapK 1 pn]
          have hdP_ev : dP.eval pn 0 = dp := by
            simp [dP, dp, aeval_asubst pn _ .pVar (Nat.zero_le 0), aeval_fromTerm, ATerm.eval, lift0]
          have hdDP_ev : dDP.eval pn 0 = ddp := by
            simp [dDP, ddp, aeval_asubst pn _ dP (Nat.zero_le 0), aeval_fromTerm, hdP_ev]
          have hs2 : HStep true
              (applyArgs (app dp ddp) rest)
              (applyArgs (stepQ pn) (wrapK 1 (stepQ pn) :: stepQ pn :: (tail.map (ATerm.eval pn 0) ++ rest))) := by
            have hw := aHeadWalk_sound hwk pn rest
            simp only [show (loopK > 0) = true by simp; omega, List.map_cons, List.cons_append,
              hdP_ev, hdDP_ev, aeval_aStepQ hpn_cl, aeval_aKStepQ hpn_cl] at hw
            simpa [applyArgs] using hw
          have hqb : Beta (stepQ pn) pn1 := stepQ_appRepP1_beta hDcl n
          have hqsteps : Steps (stepQ pn) pn1 := .next hqb .refl
          have hkqsteps : Steps (wrapK 1 (stepQ pn)) (wrapK 1 pn1) :=
            (steps_lift 0 hqsteps).context lam Beta.body
          let tail' := tail.map (ATerm.eval pn 0) ++ rest
          have hs3 : HStep false
              (applyArgs (stepQ pn) (wrapK 1 (stepQ pn) :: stepQ pn :: tail'))
              (applyArgs pn1 (wrapK 1 pn1 :: pn1 :: tail')) := by
            refine .ofSteps ?_
            have c1 : Steps (app (app (stepQ pn) (wrapK 1 (stepQ pn))) (stepQ pn))
                (app (app pn1 (wrapK 1 (stepQ pn))) (stepQ pn)) :=
              (hqsteps.context (fun x => app x _) Beta.left).context (fun x => app x _) Beta.left
            have c2 : Steps (app (app pn1 (wrapK 1 (stepQ pn))) (stepQ pn))
                (app (app pn1 (wrapK 1 pn1)) (stepQ pn)) :=
              (hkqsteps.context (app pn1) Beta.right).context (fun x => app x _) Beta.left
            have c3 : Steps (app (app pn1 (wrapK 1 pn1)) (stepQ pn))
                (app (app pn1 (wrapK 1 pn1)) pn1) :=
              hqsteps.context (app (app pn1 (wrapK 1 pn1))) Beta.right
            have c123 := (c1.trans c2).trans c3
            have lift_args : ∀ {f g : Term} (s : Steps f g) (xs : List Term),
                Steps (applyArgs f xs) (applyArgs g xs) := by
              intro f g s xs; induction xs generalizing f g with
              | nil => exact s
              | cons a _ ih => exact ih (s.context (fun x => app x a) Beta.left)
            simpa [applyArgs] using lift_args c123 tail'
          have hs4 : HStep true
              (applyArgs pn1 (wrapK 1 pn1 :: pn1 :: tail'))
              (applyArgs (app pn1 pn1) tail') := by
            simpa [applyArgs] using appRepP1_kpeel1 D (n + 1) (pn1 :: tail')
          refine ⟨tail', ?_⟩
          simpa using HStep.trans (HStep.trans (HStep.trans (HStep.trans hs0 hs1) hs2) hs3) hs4
        intro hnf
        obtain ⟨k, hst0⟩ := Height.standard hnf
        obtain ⟨k', _, hst⟩ := hst0.mono hpre_steps
        suffices ∀ k n, Stops (app (appRepP1 D n) (appRepP1 D n)) k → False from
          this k' n0 hst
        intro k; induction k using Nat.strongRecOn with | ind k ih =>
        intro n hst_n
        obtain ⟨extra, hl⟩ := hloop n
        obtain ⟨j, hlt, hst1⟩ := hl.stops hst_n
        simp only [↓reduceIte] at hlt
        obtain ⟨j', hle, hst2⟩ := stops_applyArgs_head hst1
        exact ih j' (Nat.lt_of_le_of_lt hle hlt) (n + 1) hst2

-- ============================================================================
-- Section 4: Wire Parser & Soundness (`BAR <bits> <D_blc> <preK> <n0> <loopK>`)
-- ============================================================================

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

def verifyBarTerm (t : Term) (rest : List String) : Bool :=
  match rest with
  | [dStr, preS, n0S, loopS] =>
    match parseOpenBlc dStr, preS.toNat?, n0S.toNat?, loopS.toNat? with
    | some D, some preK, some n0, some loopK => checkBarCert t D preK n0 loopK
    | _, _, _, _ => false
  | _ => false

theorem verifyBarTerm_sound {t : Term} {rest : List String}
    (h : verifyBarTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyBarTerm at h
  split at h
  · rename_i dStr preS n0S loopS
    cases hd : parseOpenBlc dStr <;> simp [hd] at h
    cases hp : preS.toNat? <;> simp [hp] at h
    cases hn : n0S.toNat? <;> simp [hn] at h
    cases hl : loopS.toNat? <;> simp [hl] at h
    exact checkBarCert_sound h
  · cases h

def verifyBlcBarLine (args : List String) : Bool :=
  match args with
  | "BAR" :: bits :: rest =>
    match parseBlc bits with
    | none => false
    | some t => verifyBarTerm t rest
  | _ => false

theorem verifyBlcBarLine_sound {args : List String}
    (h : verifyBlcBarLine args = true) :
    ∃ bits rest t, args = "BAR" :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcBarLine at h
  split at h
  · rename_i bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t => simp only [hp] at h; exact ⟨bits, rest, t, rfl, hp, verifyBarTerm_sound h⟩
  · cases h

end Limb.Theory.AppRepPeel
