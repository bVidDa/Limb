import Verify

/-!
Weak standardization via weighted parallel reduction.

If a term has a normal form, contracting only the head redex along the left spine
reaches a head normal form (abstraction or neutral term) in finitely many steps.
Arbitrary beta-reduction never increases this head-step budget, while a head step
strictly decreases it.
-/
namespace Limb.Height
open Limb.Trap Limb.Trap.Term

def uses (i : Nat) : Term → Nat
  | var j => if i = j then 1 else 0
  | lam b => uses (i + 1) b
  | app f a => uses i f + uses i a

theorem uses_lift_hi (t : Term) (h : i ≤ j) :
    uses (j + 1) (lift i t) = uses j t := by
  induction t generalizing i j with
  | var _ => simp only [uses, lift]; split <;> split <;> split <;> omega
  | lam _ ih => exact ih (Nat.succ_le_succ h)
  | app _ _ il ir => simp only [uses, lift, il h, ir h]

theorem uses_lift_lo (t : Term) (h : i ≤ j) :
    uses i (lift j t) = if i = j then 0 else uses i t := by
  induction t generalizing i j with
  | var _ => simp only [uses, lift]; split <;> repeat' first | omega | split
  | lam _ ih => simpa [uses, lift] using ih (Nat.succ_le_succ h)
  | app _ _ il ir => simp only [uses, lift, il h, ir h]; split <;> simp

theorem uses_sub_hi (t b : Term) (h : i ≤ j) :
    uses j (subst i b t) = uses (j + 1) t + uses i t * uses j b := by
  induction t generalizing i j b with
  | var _ =>
    simp only [subst, uses]
    repeat' first | split | simp only [uses, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] | omega
  | lam _ ih =>
    simp only [subst, uses, ih _ (Nat.succ_le_succ h), uses_lift_hi b (Nat.zero_le j)]
  | app _ _ il ir =>
    simp only [subst, uses, il _ h, ir _ h, Nat.add_mul]
    omega

theorem uses_sub_lo (t b : Term) (h : i < j) (z : uses i b = 0) :
    uses i (subst j b t) = uses i t := by
  induction t generalizing i j b with
  | var _ =>
    simp only [subst, uses]
    repeat' first | split | simp only [uses] | omega
  | lam _ ih =>
    apply ih (lift 0 b) (Nat.succ_lt_succ h)
    rw [uses_lift_hi _ (Nat.zero_le _), z]
  | app _ _ il ir => simp only [subst, uses, il _ h z, ir _ h z]

/-- Weighted parallel reduction counting each argument's weight according to the number
of occurrences of the bound variable in the reduced body. -/
inductive W : Term → Term → Nat → Prop where
  | ref : W (var i) (var i) 0
  | abs : W b b' n → W (lam b) (lam b') n
  | ap : W f f' n → W a a' m → W (app f a) (app f' a') (n + m)
  | root : W b b' n → W a a' m →
      W (app (lam b) a) (subst 0 a' b') (n + uses 0 b' * m + 1)

theorem weight (p : Par t u) : ∃ n, W t u n := by
  induction p with
  | ref => exact ⟨_, .ref⟩
  | abs _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .abs h⟩
  | ap _ _ il ir =>
    obtain ⟨_, l⟩ := il
    obtain ⟨_, r⟩ := ir
    exact ⟨_, .ap l r⟩
  | root _ _ il ir =>
    obtain ⟨_, l⟩ := il
    obtain ⟨_, r⟩ := ir
    exact ⟨_, .root l r⟩

theorem W.up (p : W t u n) (k : Nat) : W (lift k t) (lift k u) n := by
  induction p generalizing k with
  | ref => exact .ref
  | abs _ ih => exact .abs (ih _)
  | ap _ _ il ir => exact .ap (il _) (ir _)
  | @root b b' n a a' m _ _ il ir =>
    rw [lift_sub_hi _ _ (Nat.zero_le k)]
    simpa [lift, uses_lift_lo _ (Nat.zero_le (k + 1))] using W.root (il (k + 1)) (ir k)

theorem W.adjust (p : W t u n) (eq : n = m) : W t u m := eq ▸ p

theorem W.sub (p : W t u n) (q : W a b m) (k : Nat) :
    W (subst k a t) (subst k b u) (n + uses k u * m) := by
  induction p generalizing k a b with
  | @ref i =>
    simp only [subst, uses]
    rcases Nat.lt_trichotomy i k with l | e | g
    · simp [l, Nat.ne_of_gt l]; exact .ref
    · subst k; simpa
    · simp [Nat.not_lt_of_ge (Nat.le_of_lt g), Nat.ne_of_gt g, Nat.ne_of_lt g]; exact .ref
  | abs _ ih => exact .abs (ih (q.up 0) _)
  | ap _ _ il ir =>
    simp only [subst, uses, Nat.add_mul]
    apply W.adjust (W.ap (il q k) (ir q k))
    omega
  | @root d d' s x y r _ _ il ir =>
    rw [sub_sub _ _ _ (Nat.zero_le k), uses_sub_hi _ _ (Nat.zero_le k)]
    have hz : uses 0 (lift 0 b) = 0 := by simp [uses_lift_lo _ (Nat.zero_le 0)]
    have hp := W.root (il (q.up 0) (k + 1)) (ir q k)
    rw [uses_sub_lo _ _ (Nat.zero_lt_succ k) hz] at hp
    apply W.adjust hp
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

inductive Head : Term → Term → Prop where
  | root : Head (app (lam b) a) (subst 0 a b)
  | left : Head f g → Head (app f a) (app g a)

theorem Head.unique (p : Head t u) (q : Head t v) : u = v := by
  induction p generalizing v with
  | root => cases q with
    | root => rfl
    | left h => cases h
  | left h ih => cases q with
    | root => cases h
    | left r => exact app_eq (ih r) rfl

theorem Head.beta (p : Head t u) : Beta t u := by
  induction p with
  | root => exact .root
  | left _ ih => exact .left ih

/-- Advancing a head step either consumes parallel weight or forces a head step on the target. -/
theorem commute (h : Head t u) (p : W t v n) :
    (∃ m, m < n ∧ W u v m) ∨ (∃ w m, Head v w ∧ W u w m) := by
  induction h generalizing v n with
  | root =>
    cases p with
    | root a b => exact .inl ⟨_, Nat.lt_succ_self _, a.sub b 0⟩
    | ap a b =>
      cases a with
      | abs c => exact .inr ⟨_, _, .root, c.sub b 0⟩
  | left h ih =>
    cases p with
    | root => cases h
    | ap a b =>
      rcases ih a with ⟨m, lt, r⟩ | ⟨w, m, k, r⟩
      · exact .inl ⟨_, Nat.add_lt_add_right lt _, .ap r b⟩
      · exact .inr ⟨_, _, .left k, .ap r b⟩

inductive Neutral : Term → Prop where
  | ref : Neutral (var i)
  | ap : Neutral f → Neutral (app f a)

theorem Neutral.noHead (q : Neutral t) (p : Head t u) : False := by
  induction q generalizing u with
  | ref => cases p
  | ap q ih => cases p with
    | root => cases q
    | left s => exact ih s

theorem Neutral.preserve (q : Neutral t) (p : W t u n) : Neutral u := by
  induction q generalizing u n with
  | ref => cases p; exact .ref
  | ap q ih => cases p with
    | root => cases q
    | ap r _ => exact .ap (ih r)

inductive Stops : Term → Nat → Prop where
  | lam : Stops (Limb.Trap.Term.lam b) 0
  | neu : Neutral t → Stops t 0
  | step : Head t u → Stops u n → Stops t (n + 1)

theorem splitHead (t : Term) : (∃ b, t = lam b) ∨ Neutral t ∨ (∃ u, Head t u) := by
  induction t with
  | var _ => exact .inr (.inl .ref)
  | lam _ => exact .inl ⟨_, rfl⟩
  | app _ _ ih _ =>
    rcases ih with ⟨_, rfl⟩ | h | ⟨_, h⟩
    · exact .inr (.inr ⟨_, .root⟩)
    · exact .inr (.inl (.ap h))
    · exact .inr (.inr ⟨_, .left h⟩)

theorem Stops.forward (s : Stops t n) (p : W t u m) : ∃ k, k ≤ n ∧ Stops u k := by
  induction s generalizing u m with
  | lam => cases p; exact ⟨_, Nat.le_refl _, .lam⟩
  | neu h => exact ⟨_, Nat.le_refl _, .neu (h.preserve p)⟩
  | step h _ ih =>
    rcases commute h p with ⟨_, _, q⟩ | ⟨_, _, r, q⟩
    · obtain ⟨k, le, hk⟩ := ih q
      exact ⟨k, Nat.le_succ_of_le le, hk⟩
    · obtain ⟨k, le, hk⟩ := ih q
      exact ⟨_, Nat.succ_le_succ le, .step r hk⟩

theorem Stops.tail (s : Stops t n) (h : Head t u) : ∃ m, m < n ∧ Stops u m := by
  cases s with
  | lam => cases h
  | neu q => exact False.elim (q.noHead h)
  | step p s => rw [Head.unique h p]; exact ⟨_, Nat.lt_succ_self _, s⟩

/-- Lexicographic descent on remaining head steps and parallel weight. -/
theorem expand (p : W t u m) (q : Stops u n) : ∃ k, Stops t k := by
  rcases splitHead t with ⟨_, rfl⟩ | h | ⟨_, h⟩
  · exact ⟨_, .lam⟩
  · exact ⟨_, .neu h⟩
  rcases commute h p with ⟨_, _, r⟩ | ⟨_, _, s, r⟩
  · obtain ⟨_, hs⟩ := expand r q
    exact ⟨_, .step h hs⟩
  · obtain ⟨_, _, hq⟩ := q.tail s
    obtain ⟨_, hs⟩ := expand r hq
    exact ⟨_, .step h hs⟩
termination_by (n, m)

theorem standard (h : HasNormalForm t) : ∃ n, Stops t n := by
  obtain ⟨_, p, nf⟩ := h
  induction p with
  | @refl t =>
    rcases splitHead t with ⟨_, rfl⟩ | h | ⟨_, h⟩
    · exact ⟨_, .lam⟩
    · exact ⟨_, .neu h⟩
    · exact False.elim (nf ⟨_, h.beta⟩)
  | next h _ ih =>
    obtain ⟨_, w⟩ := weight h.par
    obtain ⟨_, s⟩ := ih nf
    exact expand w s

theorem Stops.mono (s : Stops t n) (p : Steps t u) : ∃ k, k ≤ n ∧ Stops u k := by
  induction p generalizing n with
  | refl => exact ⟨_, Nat.le_refl _, s⟩
  | next h _ ih =>
    obtain ⟨_, w⟩ := weight h.par
    obtain ⟨_, le, r⟩ := s.forward w
    obtain ⟨_, le', r'⟩ := ih r
    exact ⟨_, Nat.le_trans le' le, r'⟩

theorem project (s : Stops t n) (e : t = app f a) : ∃ k, k ≤ n ∧ Stops f k := by
  induction s generalizing f a with
  | lam => contradiction
  | neu h =>
    rw [e] at h
    cases h with
    | ap r => exact ⟨_, Nat.le_refl _, .neu r⟩
  | step p _ ih =>
    rw [e] at p
    cases p with
    | root => exact ⟨_, Nat.zero_le _, .lam⟩
    | left r =>
      obtain ⟨_, le, h⟩ := ih rfl
      exact ⟨_, Nat.succ_le_succ le, .step r h⟩

end Limb.Height
