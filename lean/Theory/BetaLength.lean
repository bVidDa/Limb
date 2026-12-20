import Theory.LambdaI

/-!
`BetaLength.lean` — General pure-β reduction-length lower bounds (`Seq`, `Long`, `Gain`,
`Down`, `Move`, `Strict`, `Shape`, and arbitrary-arity `markedGain`).

Generalizes Codex 1's `BetaLength.lean` from fixed spine arity `6` to arbitrary positive
spine arity `m > 0`, with zero term-specific dependencies and zero `sorry`/`axiom`/`partial`.
-/
namespace Limb.Theory.BetaLength
open Limb.Trap Limb.Trap.Term Limb.Theory.LambdaI

/-- Exact `n`-step pure-β reduction sequence (`Seq t u n`). -/
inductive Seq : Term → Term → Nat → Prop where
  | nil : Seq t t 0
  | cons : Beta t u → Seq u v n → Seq t v (n + 1)

/-- `t` admits at least one β-reduction sequence of length `n`. -/
def Long (t : Term) (n : Nat) : Prop := ∃ v, Seq t v n

theorem Seq.up (f : Term → Term) (g : ∀ {a b}, Beta a b → Beta (f a) (f b))
    (h : Seq t u n) : Seq (f t) (f u) n := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (g p) ih

theorem Seq.last (h : Seq t u n) (p : Beta u v) : Seq t v (n + 1) := by
  induction h with
  | nil => exact .cons p .nil
  | cons q _ ih => exact .cons q (ih p)

theorem Seq.abstraction (h : Seq t u n) (e : ∃ a, t = lam a) : ∃ a, u = lam a := by
  induction h with
  | nil => exact e
  | cons p _ ih =>
    obtain ⟨_, rfl⟩ := e
    cases p
    exact ih ⟨_, rfl⟩

theorem Long.sub (p : Subterm t u) (h : Long t n) : Long u n := by
  induction p with
  | here => exact h
  | body _ ih =>
    obtain ⟨v, q⟩ := ih
    exact ⟨_, q.up lam (fun z => .body z)⟩
  | @left _ a _ ih =>
    obtain ⟨v, q⟩ := ih
    exact ⟨_, q.up (fun x => app x a) (fun z => .left z)⟩
  | @right _ f _ ih =>
    obtain ⟨v, q⟩ := ih
    exact ⟨_, q.up (app f) (fun z => .right z)⟩

theorem weakenLong (p : Seq t u n) (k : Nat) (l : k ≤ n) : Long t k := by
  induction p generalizing k with
  | nil =>
    have : k = 0 := by omega
    subst k
    exact ⟨_, .nil⟩
  | cons q _ ih =>
    cases k with
    | zero => exact ⟨_, .nil⟩
    | succ k =>
      obtain ⟨v, g⟩ := ih k (by omega)
      exact ⟨_, .cons q g⟩

theorem backSteps (p : Steps t u) (h : Long u n) : Long t n := by
  induction p with
  | refl => exact h
  | next q _ ih =>
    obtain ⟨_, g⟩ := ih h
    exact weakenLong (.cons q g) n (by omega)

/-- Strict proper-subterm descent, possibly crossing λ-binders. -/
inductive Down : Term → Term → Prop where
  | body : Down (lam x) x
  | left : Down (app f a) f
  | right : Down (app f a) a
  | trans : Down a b → Down b c → Down a c

/-- Syntactic AST mass strictly decreased by `Down`. -/
def mass : Term → Nat
  | var _ => 1
  | app a b => mass a + mass b + 1
  | lam a => mass a + 1

theorem Down.lt (h : Down a b) : mass b < mass a := by
  induction h <;> (try simp only [mass]) <;> omega

theorem Down.sub (h : Down a b) : Subterm b a := by
  induction h with
  | body => exact .body .here
  | left => exact .left .here
  | right => exact .right .here
  | trans _ _ i j => exact j.trans i

/-- Single β-step or proper-subterm descent. -/
inductive Move : Term → Term → Prop where
  | beta : Beta t u → Move t u
  | down : Down t u → Move t u

/-- Non-empty sequence of `Move`s (`Strict u t` means `t` reaches `u` in ≥ 1 β-or-down moves). -/
inductive Strict : Term → Term → Prop where
  | single : Move t u → Strict u t
  | tail : Strict u t → Move u v → Strict v t

/-- `Gain t u`: any `n`-step β-sequence from `u` lifts to an `(n + 1)`-step sequence from `t`. -/
def Gain (t u : Term) : Prop := ∀ n, Long u n → Long t (n + 1)

theorem splitStrict (p : Strict u t) : Down t u ∨ Gain t u := by
  induction p with
  | single q =>
    cases q with
    | down d => exact .inl d
    | beta b => exact .inr (fun _ ⟨_, r⟩ => ⟨_, .cons b r⟩)
  | tail _ q ih =>
    cases q with
    | down d =>
      rcases ih with g | g
      · exact .inl (g.trans d)
      · exact .inr (fun n h => g n (h.sub d.sub))
    | beta b =>
      right
      intro n ⟨_, r⟩
      rcases ih with g | g
      · exact Long.sub g.sub ⟨_, .cons b r⟩
      · exact g n (weakenLong (.cons b r) n (by omega))

/-- `Shape t m`: `t` is an abstraction applied to `m` arguments (`(λ b) a_1 ... a_m`). -/
inductive Shape : Term → Nat → Prop where
  | lam0 : Shape (lam b) 0
  | more : Shape f n → Shape (app f a) (n + 1)

theorem uniqueShape (h : Shape t n) (g : Shape t m) : n = m := by
  induction h generalizing m with
  | lam0 => cases g; rfl
  | more _ ih => cases g with | more p => exact congrArg Nat.succ (ih p)

theorem redex (h : Shape t (k + 1)) : ∃ u, Beta t u := by
  induction k generalizing t with
  | zero => cases h with | more p => cases p; exact ⟨_, .root⟩
  | succ k ih =>
    cases h with
    | more p =>
      obtain ⟨_, q⟩ := ih p
      exact ⟨_, .left q⟩

/-- General arity-`m` spare-redex lemma: a proper subterm `u` of `t` sharing the same
spine arity `m` cannot lie on a shortened left spine, so one surrounding β-redex can be
saved for the end of any `n`-step reduction of `u`. -/
theorem spare {m : Nat} (shape : Shape u m) (p : Subterm u t) (mark : Shape t (k + 1))
    (bound : k < m) (diff : k + 1 = m → u ≠ t) : Gain t u := by
  induction p generalizing k with
  | here => exact False.elim (diff (uniqueShape mark shape) rfl)
  | body => cases mark
  | @left f v sub ih =>
    cases mark with
    | more m' =>
      cases k with
      | zero =>
        cases m'
        intro n h
        obtain ⟨z, r⟩ := h.sub sub
        obtain ⟨_, rfl⟩ := r.abstraction ⟨_, rfl⟩
        exact ⟨_, (r.up (fun t => app t v) (fun q => .left q)).last .root⟩
      | succ k =>
        have g := ih m' (by omega) (by omega)
        exact fun n h => (g n h).sub (.left .here)
  | @right v f sub _ =>
    cases mark with
    | more m' =>
      intro n h
      obtain ⟨z, r⟩ := h.sub sub
      have l := r.up (app f) (fun q => .right q)
      cases k with
      | zero => cases m'; exact ⟨_, l.last .root⟩
      | succ k =>
        obtain ⟨_, q⟩ := redex m'
        exact ⟨_, l.last (.left q)⟩

/-- Arbitrary positive spine-arity `markedGain`: any strict β-or-descent transition between
two terms of identical positive spine arity `m > 0` gains at least one pure-β step. -/
theorem markedGain {m : Nat} (hm : 0 < m) (s : Shape t m) (e : Shape u m)
    (q : Strict u t) : Gain t u := by
  rcases splitStrict q with d | g
  · cases m with
    | zero => omega
    | succ k =>
      exact spare e d.sub s (Nat.lt_succ_self k) (fun _ eq => by
        have lt := d.lt
        rw [eq] at lt
        exact (Nat.lt_irrefl _) lt)
  · exact g

/-- Inductive step-counting along a chain of `markedGain` transitions of uniform arity `m > 0`. -/
theorem chainGain {m : Nat} (hm : 0 < m) (P : Nat → Term) (hShape : ∀ i, Shape (P i) m)
    (hStep : ∀ i, Strict (P (i + 1)) (P i)) (n : Nat) : Long (P 0) n := by
  suffices ∀ k i, Long (P i) k from this n 0
  intro k
  induction k with
  | zero => intro i; exact ⟨_, .nil⟩
  | succ k ih =>
    intro i
    exact markedGain hm (hShape i) (hShape (i + 1)) (hStep i) k (ih (i + 1))

end Limb.Theory.BetaLength
