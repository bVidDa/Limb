import Theory.Church
import Theory.Common

/-!
Algebra of Church iterators under full beta-reduction.
Arithmetic combinators allow zero operands; we distinguish direct numeral
application from exponentiation with explicit `f` and `x` parameters.
-/
namespace Limb.Theory.Iterators
open Limb.Trap Limb.Trap.Term Limb.Theory.Church Limb.Theory.Common

theorem lift_num (d n : Nat) : lift d (num n) = num n := by
  rw [num, lift, lift, lift_iter]
  simp [lift]

theorem subst_num (d n : Nat) (t : Term) : subst d t (num n) = num n := by
  rw [num, subst, subst, subst_iter]
  simp [subst]

theorem apply_both (n : Nat) (f x : Term) :
    Steps (app (app (num n) f) x) (iter n f x) := by
  refine ((apply_num n f).context (fun g => app g x) Beta.left).trans ?_
  apply Steps.next Beta.root
  rw [subst_iter, sub_lift]
  exact .refl

/-- `λm n f x. m f (n f x)` -/
def addTerm : Term := lam (lam (lam (lam
  (app (app (var 3) (var 1)) (app (app (var 2) (var 1)) (var 0))))))

/-- `λm n f. m (n f)` -/
def mulTerm : Term := lam (lam (lam (app (var 2) (app (var 1) (var 0)))))

/-- `λm n f x. n m f x` -/
def powTerm : Term := lam (lam (lam (lam
  (app (app (app (var 2) (var 3)) (var 1)) (var 0)))))

theorem sum (m n : Nat) :
    Steps (app (app addTerm (num m)) (num n)) (num (m + n)) := by
  apply Steps.next (Beta.left Beta.root)
  apply Steps.next Beta.root
  simp [subst, lift_num, subst_num]
  have h := (apply_both n (var 1) (var 0)).context (app (app (num m) (var 1))) Beta.right
  have q := h.trans (apply_both m (var 1) _)
  conv => rhs; rw [Nat.add_comm, num, iter_add]
  exact (q.context lam Beta.body).context lam Beta.body

theorem mul (m n : Nat) :
    Steps (app (app mulTerm (num m)) (num n)) (num (m * n)) := by
  apply Steps.next (Beta.left Beta.root)
  apply Steps.next Beta.root
  simp [subst, lift_num, subst_num]
  conv => rhs; rw [Nat.mul_comm, num]
  apply Steps.context (C := lam) (h := Beta.body)
  refine ((apply_num n (var 0)).context (app (num m)) Beta.right).trans ?_
  refine (apply_num _ _).trans ?_
  simp only [lift, lift_iter]
  exact (blocks n m).context lam Beta.body

/-- Applying Church `0` discards any argument completely. -/
theorem zero (t : Term) : Steps (app (num 0) t) I :=
  .next .root .refl

theorem zero_ne_num (t : Term) (n : Nat) : ¬ Steps (app (num 0) t) (num n) := by
  intro p
  obtain ⟨_, a, b⟩ := confluence (zero t) p
  cases a with
  | next step _ => exact normal_I ⟨_, step⟩
  | refl =>
    have eq : num n = I := by
      generalize h : I = z at b ⊢
      cases b with
      | refl => rfl
      | next step _ => exact False.elim (normal n ⟨_, step⟩)
    unfold num I at eq
    cases eq

theorem pow (m n : Nat) :
    Steps (app (app powTerm (num m)) (num n)) (num (m ^ n)) := by
  apply Steps.next (Beta.left Beta.root)
  apply Steps.next Beta.root
  simp [subst, lift_num, subst_num]
  cases n with
  | zero =>
    rw [Nat.pow_zero]
    exact .next (.body (.body (.left (.left .root))))
      (.next (.body (.body (.left .root))) .refl)
  | succ k =>
    have a := (exp m (k + 1) (Nat.succ_pos k)).context (fun g => app g (var 1)) Beta.left
    have b := a.context (fun g => app g (var 0)) Beta.left
    exact ((b.trans (apply_both _ _ _)).context lam Beta.body).context lam Beta.body

/-- Arithmetic expression trees over Church numerals. -/
inductive Arith where
  | lit (n : Nat)
  | plus (x y : Arith)
  | times (x y : Arith)
  | power (x y : Arith)

def Arith.term : Arith → Term
  | .lit n => num n
  | .plus x y => app (app addTerm x.term) y.term
  | .times x y => app (app mulTerm x.term) y.term
  | .power x y => app (app powTerm x.term) y.term

def Arith.value : Arith → Nat
  | .lit n => n
  | .plus x y => x.value + y.value
  | .times x y => x.value * y.value
  | .power x y => x.value ^ y.value

theorem binary {f x y z : Term} {m n : Nat}
    (p : Steps x (num m)) (q : Steps y (num n))
    (r : Steps (app (app f (num m)) (num n)) z) :
    Steps (app (app f x) y) z := by
  have a := (p.context (app f) Beta.right).context (fun g => app g y) Beta.left
  exact a.trans ((q.context (app (app f (num m))) Beta.right).trans r)

theorem Arith.reduce (e : Arith) : Steps e.term (num e.value) := by
  induction e with
  | lit => exact .refl
  | plus _ _ p q => exact binary p q (sum _ _)
  | times _ _ p q => exact binary p q (mul _ _)
  | power _ _ p q => exact binary p q (pow _ _)

/-- A partially applied Church iterator can be iterated without being a numeral itself. -/
def repeated (m : Nat) (g : Term) : Term := lam (iter m (lift 0 g) (var 0))

theorem iter_blocks (m n : Nat) (g x : Term) :
    Steps (iter n (repeated m g) x) (iter (m * n) g x) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact .refl
  | succ n ih =>
    rw [iter, Nat.mul_succ, iter_add]
    refine (ih.context (app _) Beta.right).trans ?_
    apply Steps.next Beta.root
    rw [subst_iter, sub_lift]
    exact .refl

theorem repeat_repeat (m n : Nat) (g : Term) :
    Steps (app (num n) (repeated m g)) (repeated (m * n) g) := by
  refine (apply_num n _).trans ?_
  have h : lift 0 (repeated m g) = repeated m (lift 0 g) := by
    unfold repeated
    rw [lift, lift_iter, lift_lift g (Nat.le_refl 0)]
    rfl
  rw [h]
  exact (iter_blocks m n (lift 0 g) (var 0)).context lam Beta.body

/-- A transition law on all numerals suffices to certify iterated jumps
without assuming termination of `g` on arbitrary terms. -/
theorem trajectory (g : Term) (state : Nat → Nat)
    (step : ∀ i, Steps (app g (num (state i))) (num (state (i + 1)))) (k : Nat) :
    Steps (app (app (num k) g) (num (state 0))) (num (state k)) := by
  refine (apply_both k g _).trans ?_
  induction k with
  | zero => exact .refl
  | succ i ih => exact (ih.context (app g) Beta.right).trans (step i)

theorem iterateAdd {g : Term} (b k n : Nat)
    (step : ∀ x, Steps (app g (num x)) (num (b + x))) :
    Steps (app (app (num k) g) (num n)) (num (n + k * b)) := by
  have path := trajectory g (fun i => n + i * b) (by
    intro i
    rw [Nat.succ_mul, show n + (i * b + b) = b + (n + i * b) by omega]
    exact step _) k
  simpa only [Nat.zero_mul, Nat.add_zero] using path

theorem iterateMul {g : Term} (a k n : Nat)
    (step : ∀ x, Steps (app g (num x)) (num (a * x))) :
    Steps (app (app (num k) g) (num n)) (num (a ^ k * n)) := by
  have path := trajectory g (fun i => a ^ i * n) (by
    intro i
    rw [Nat.pow_succ, Nat.mul_comm (a ^ i) a, Nat.mul_assoc]
    exact step _) k
  simpa only [Nat.pow_zero, Nat.one_mul] using path

theorem sum_repeated (b k n : Nat) :
    Steps (app (app (num k) (app addTerm (num b))) (num n)) (num (n + k * b)) :=
  iterateAdd b k n (sum b)

theorem mul_repeated (a k n : Nat) :
    Steps (app (app (num k) (app mulTerm (num a))) (num n)) (num (a ^ k * n)) :=
  iterateMul a k n (mul a)

/-- `B p n` is neutral even for seed numeral `p = 0`. -/
def transformer (p : Nat) : Term := lam (app (var 0) (app (var 0) (num p)))

def B (p : Nat) : Nat → Term
  | 0 => var 0
  | n + 1 => app (B p n) (app (B p n) (num p))

theorem iterate_step (p n : Nat) :
    Steps (iter n (transformer p) (var 0)) (B p n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine (ih.context (app (transformer p)) Beta.right).trans ?_
    apply Steps.next Beta.root
    simp [B, subst, subst_num]
    exact .refl

theorem neutral_app (hf : Normal f) (h : ∀ t, f ≠ lam t) (ha : Normal a) :
    Normal (app f a) := by
  rintro ⟨_, s⟩
  cases s with
  | root => exact h _ rfl
  | left q => exact hf ⟨_, q⟩
  | right q => exact ha ⟨_, q⟩

theorem neutral_B (p n : Nat) : Normal (B p n) ∧ ∀ t, B p n ≠ lam t := by
  induction n with
  | zero =>
    refine ⟨?_, fun _ eq => nomatch eq⟩
    rintro ⟨_, s⟩
    cases s
  | succ n ih =>
    exact ⟨neutral_app ih.1 ih.2 (neutral_app ih.1 ih.2 (normal p)), fun _ eq => nomatch eq⟩

theorem iterate (p n : Nat) :
    Steps (app (num n) (transformer p)) (lam (B p n)) ∧ Normal (lam (B p n)) := by
  constructor
  · refine (apply_num n _).trans ?_
    have h : lift 0 (transformer p) = transformer p := by simp [transformer, lift, lift_num]
    rw [h]
    exact (iterate_step p n).context lam Beta.body
  · rintro ⟨_, s⟩
    cases s with
    | body q => exact (neutral_B p n).1 ⟨_, q⟩

/-- Structural measures: lambdas count in height and binders, while compressed
node count tracks applications and variables. -/
def nodes : Term → Nat
  | var _ => 1
  | lam x => nodes x
  | app f x => nodes f + nodes x + 1

def binders : Term → Nat
  | var _ => 0
  | lam x => binders x + 1
  | app f x => binders f + binders x

def height : Term → Nat
  | var _ => 1
  | lam x => height x + 1
  | app f x => max (height f) (height x) + 1

theorem measures_num (n : Nat) :
    nodes (num n) = 2 * n + 1 ∧ binders (num n) = 2 ∧ height (num n) = n + 3 := by
  suffices nodes (iter n (var 1) (var 0)) = 2 * n + 1 ∧
      binders (iter n (var 1) (var 0)) = 0 ∧ height (iter n (var 1) (var 0)) = n + 1 by
    simp [num, nodes, binders, height, this.1, this.2.1, this.2.2]
  induction n with
  | zero => decide
  | succ n ih =>
    simp [iter, nodes, binders, height, ih.1, ih.2.1, ih.2.2]
    omega

/-- Additive identities avoiding truncated natural subtraction. -/
theorem counts_B (p n : Nat) :
    nodes (B p n) + (2 * p + 3) = (2 * p + 4) * 2 ^ n ∧ binders (B p n) + 2 = 2 * 2 ^ n := by
  induction n with
  | zero => simp [B, nodes, binders]; omega
  | succ n ih =>
    have h := measures_num p
    simp only [B, nodes, binders, h.1, h.2.1, Nat.pow_succ,
      ← Nat.mul_assoc (2 * p + 4) (2 ^ n) 2, ← Nat.mul_assoc 2 (2 ^ n) 2]
    omega

theorem height_B (p n : Nat) : height (lam (B p (n + 1))) = 2 * (n + 1) + p + 4 := by
  have h := (measures_num p).2.2
  induction n with
  | zero => simp only [B, height, h]; omega
  | succ n ih =>
    rw [height] at ih
    rw [height, B, height, height, h]
    omega

def spine : Term → Nat
  | app f _ => spine f + 1
  | _ => 0

theorem spine_B (p n : Nat) : spine (B p n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [B, spine, ih]

theorem iterate_unique (h : lam (B p (n + 1)) = lam (B q (m + 1))) :
    p = q ∧ n = m := by
  have i := congrArg spine (lam.inj h)
  have j := congrArg height h
  rw [spine_B, spine_B] at i
  rw [height_B, height_B] at j
  omega

theorem num_unique (h : num n = num m) : n = m := by
  have eq := congrArg height h
  rw [(measures_num n).2.2, (measures_num m).2.2] at eq
  omega

theorem iterate_ne_num (p n m : Nat) : lam (B p n) ≠ num m :=
  fun h => (neutral_B p n).2 _ (lam.inj h)

end Limb.Theory.Iterators
