import Verify

/-!
Rigid divergent destinations whose reflexive-transitive beta-closure is a singleton.
The structural criterion requires every redex to be `Ω = Δ Δ` and at least one redex
to exist. Theorems hold for arbitrary terms with no size or binder bounds.
-/
namespace Limb.Omega
open Limb.Trap Limb.Trap.Term Limb.Verify

def delta : Term := lam (app (var 0) (var 0))
def loop : Term := app delta delta

def allowed : Term → Bool
  | var _ => true
  | lam b => allowed b
  | app f a =>
    (!rootRedex (app f a) || decide (app f a = loop)) && allowed f && allowed a

def rigid (t : Term) : Bool := allowed t && reducible t

theorem unchanged (p : Beta t u) (h : allowed t = true) : u = t := by
  induction p with
  | root =>
    simp [allowed, rootRedex, loop, delta] at h
    obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := h
    rfl
  | body _ ih => exact congrArg lam (ih h)
  | left _ ih =>
    rw [allowed, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [ih h.1.2]
  | right _ ih =>
    rw [allowed, Bool.and_eq_true] at h
    rw [ih h.2]

theorem stable (h : rigid t = true) (p : Steps t u) : u = t := by
  induction p with
  | refl => rfl
  | next step _ ih =>
    have a := h
    rw [rigid, Bool.and_eq_true] at a
    have e := unchanged step a.1
    subst_vars
    exact ih h

theorem bad (h : rigid t = true) : ¬ HasNormalForm t := by
  rintro ⟨u, p, n⟩
  rw [stable h p] at n
  rw [rigid, Bool.and_eq_true] at h
  exact hasBeta h.2 n

theorem separation (ht : rigid t = true) (hu : rigid u = true)
    (p : Steps a t) (q : Steps b u) (e : t ≠ u) :
    ¬ ∃ w, Steps a w ∧ Steps b w := by
  rintro ⟨w, r, s⟩
  obtain ⟨x, tx, wx⟩ := confluence p r
  obtain ⟨y, uy, wy⟩ := confluence q s
  obtain ⟨z, xz, yz⟩ := confluence wx wy
  exact e ((stable ht (tx.trans xz)).symm.trans (stable hu (uy.trans yz)))

-- Necessity of the structural criterion via term weight under substitution.
private def weight : Term → Nat
  | var _ => 1
  | lam b => 1 + weight b
  | app f a => 1 + weight f + weight a

private theorem lift_weight (k : Nat) (a : Term) : weight (lift k a) = weight a := by
  induction a generalizing k with
  | var _ => rfl
  | lam _ ih => simp only [lift, weight, ih]
  | app _ _ l r => simp only [lift, weight, l, r]

private theorem subst_weight (k : Nat) (a t : Term) :
    weight (subst k a t) = weight t ∨
    weight a < weight (subst k a t) ∨
    t = var k ∧ weight (subst k a t) = weight a := by
  induction t generalizing k a with
  | var i =>
    rcases Nat.lt_trichotomy i k with l | e | g
    · left; simp [subst, l, weight]
    · right; right; simp [subst, e]
    · left; simp [subst, Nat.not_lt_of_ge (Nat.le_of_lt g), Ne.symm (Nat.ne_of_lt g), weight]
  | lam _ ih =>
    have h := ih (k + 1) (lift 0 a)
    rw [lift_weight] at h
    simp only [subst, weight]
    omega
  | app _ _ l r =>
    have hl := l k a
    have hr := r k a
    simp only [subst, weight]
    omega

private theorem allowed_root (h : allowed (app (lam b) a) = true) :
    app (lam b) a = loop := by
  simp only [allowed, rootRedex, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private theorem only_loop (e : subst 0 a m = app (lam m) a) (h : allowed m = true) :
    app (lam m) a = loop := by
  cases m with
  | var i =>
    cases i with
    | zero =>
      have q := congrArg weight e
      simp [subst, weight] at q
    | succ _ => simp [subst] at e
  | lam _ => contradiction
  | app f v =>
    cases f with
    | lam _ =>
      rw [allowed_root h, show subst 0 a loop = loop from rfl] at e
      simp [loop, delta] at e
    | app _ _ => simp [subst] at e
    | var i =>
      cases i with
      | succ _ => simp [subst] at e
      | zero =>
        simp [subst] at e
        obtain ⟨eq, hit⟩ := e
        have small : weight v < weight a := by rw [eq]; simp [weight]; omega
        have w := subst_weight 0 a v
        rw [hit] at w
        have hv : v = var 0 := by
          rcases w with w | w | w
          · omega
          · omega
          · exact w.1
        rw [eq, hv]
        rfl

theorem necessary (h : ∀ u, Beta t u → u = t) : allowed t = true := by
  induction t with
  | var _ => rfl
  | lam _ ih =>
    exact ih fun _ p => lam.inj (h _ (.body p))
  | app f _ l r =>
    have hf := l fun _ p => (app.inj (h _ (.left p))).1
    have ha := r fun _ p => (app.inj (h _ (.right p))).2
    rw [allowed, hf, ha, Bool.and_true, Bool.and_true]
    cases f with
    | var _ => rfl
    | app _ _ => rfl
    | lam _ =>
      have e := only_loop (h _ .root) hf
      rw [e]
      decide

private theorem selfStep (h : allowed t = true) (r : reducible t = true) :
    Beta t t := by
  induction t with
  | var _ => contradiction
  | lam _ ih => exact .body (ih h r)
  | app f _ l s =>
    simp only [reducible, Bool.or_eq_true] at r
    rcases r with (r | r) | r
    · cases f with
      | var | app => contradiction
      | lam _ =>
        rw [allowed_root h]
        exact .root
    · rw [allowed, Bool.and_eq_true, Bool.and_eq_true] at h
      exact .left (l h.1.2 r)
    · rw [allowed, Bool.and_eq_true] at h
      exact .right (s h.2 r)

theorem characterization :
    rigid t = true ↔ (∃ u, Beta t u) ∧ ∀ u, Beta t u → u = t := by
  rw [rigid, Bool.and_eq_true]
  constructor
  · rintro ⟨ok, red⟩
    exact ⟨⟨t, selfStep ok red⟩, fun _ p => unchanged p ok⟩
  · rintro ⟨step, same⟩
    refine ⟨necessary same, ?_⟩
    cases e : reducible t with
    | true => rfl
    | false => exact False.elim (irreducible e step)

/-- Reachability omitting reflexive self-steps (used for meeting search). -/
inductive Changes : Term → Term → Prop where
  | refl : Changes t t
  | next : Beta t u → t ≠ u → Changes u v → Changes t v

theorem reachable : Changes t u ↔ Steps t u := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | next b _ _ ih => exact .next b ih
  · intro p
    induction p with
    | refl => exact .refl
    | @next t v _ b _ ih =>
      by_cases e : t = v
      · exact e.symm ▸ ih
      · exact .next b e ih

#guard rigid loop
#guard rigid (lam (app loop loop))
#guard rigid (app loop (lam (var 0)))
#guard !rigid (lam (var 0))
#guard !rigid (app (lam (lam (var 0))) loop)
#guard !rigid (app loop (app (lam (var 0)) (lam (var 0))))

end Limb.Omega
