import Theory.Closures

/-!
Exact normal forms and compressed node counts for the three passive triple
combinators (LIDs 50118297, 50149401, and 51673497).
Powers are kept as symbolic iterations without expanding their copies.
-/
namespace Limb.Theory.Passive
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Closures

inductive Mode where
  | a
  | b
  | c

open Mode

def F : Mode → Term
  | .a => lam (lam (lam (app (var 2) (app (var 2) (app (var 2) (app (var 1) (var 2)))))))
  | .b => lam (lam (lam (app (var 0) (app (var 2) (app (var 2) (app (var 1) (var 2)))))))
  | .c => lam (lam (lam (app (var 2) (app (var 2) (app (var 1) (app (var 1) (var 2)))))))

def S (m : Mode) (x : Term) : Term := app (F m) x

def K (m : Mode) (x : Term) : Term :=
  match m with
  | .b => lam (app (var 0) (lift 0 x))
  | _ => lam (lift 0 x)

def twice (f a : Term) : Term := app f (app f a)

def B (m : Mode) (x y : Term) : Term :=
  match m with
  | .a => app x (twice x (app y x))
  | .b => twice x (app y x)
  | .c => twice x (twice y x)

def C (m : Mode) : Term := app (lam (app (app (var 0) (var 0)) (var 0))) (F m)

theorem lift_F (m : Mode) : lift 0 (F m) = F m := by
  cases m <;> rfl

theorem Kapp (m : Mode) (x y : Term) :
    Steps (app (K m x) y) (match m with | .b => app y x | _ => x) := by
  cases m <;> unfold K <;> apply Steps.next Beta.root
  · rw [sub_lift]; exact .refl
  · rw [subst, sub_lift]; exact .refl
  · rw [sub_lift]; exact .refl

theorem Sstep (m : Mode) (x : Term) :
    Steps (S m x) (lam (K m (B m (lift 0 x) (var 0)))) := by
  cases m <;> exact .next .root .refl

theorem Sapp (m : Mode) (x y : Term) : Steps (app (S m x) y) (K m (B m x y)) := by
  refine ((Sstep m x).context (fun z => app z y) Beta.left).trans (.next .root ?_)
  cases m <;> simp only [B, twice, K, lift, subst, Nat.zero_lt_succ, Nat.lt_irrefl,
    ↓reduceIte, ← lift_sub_lo _ _ (Nat.zero_le 0), sub_lift] <;> exact .refl

def rep (x : Term) : Nat → Term → Term
  | 0, y => y
  | n + 1, y => app x (rep x n y)

def P (m : Mode) (d : Nat) (x : Term) : Term := rep (F m) d x

def ks (m : Mode) : Nat → Term → Term
  | 0, t => t
  | d + 1, t => K m (ks m d t)

def feed (m : Mode) (y t : Term) : Term :=
  match m with
  | c => twice y t
  | _ => app y t

/-- Stores the predecessor of the actual multiplier `j + 1`. -/
def extra : Mode → Nat → Nat
  | a, 0 => 2
  | b, 0 => 1
  | c, 0 => 1
  | c, n + 1 => extra c n + 2
  | m, n + 1 => extra m n + 3

def exponent (m : Mode) : Nat → Nat → Nat
  | 0, j => j + 1
  | d + 1, j => exponent m d (extra m j)

variable {m : Mode} {x y t u : Term}

theorem underK (m : Mode) (p : Steps t u) : Steps (K m t) (K m u) := by
  have q := liftSteps (d := 0) p
  cases m with
  | b => exact (q.context (app (var 0)) Beta.right).context lam Beta.body
  | _ => exact q.context lam Beta.body

theorem underRep (x : Term) (n : Nat) (p : Steps t u) : Steps (rep x n t) (rep x n u) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact ih.context (app x) Beta.right

theorem transfer (m : Mode) (x y : Term) (j : Nat) :
    Steps (B m x (rep (S m x) j y)) (rep x (extra m j + 1) (feed m y x)) := by
  induction j with
  | zero => cases m <;> exact .refl
  | succ j ih =>
    let z := rep (S m x) j y
    have q := Sapp m x z
    cases m with
    | a =>
      have s : Steps (app (app (S a x) z) x) _ :=
        (q.context (fun f => app f x) Beta.left).trans (Kapp a _ _)
      exact underRep x 3 (s.trans ih)
    | b =>
      have s : Steps (app (app (S b x) z) x) _ :=
        (q.context (fun f => app f x) Beta.left).trans (Kapp b _ _)
      exact underRep x 2 (s.trans (ih.context (app x) Beta.right))
    | c =>
      have s : Steps (twice (app (S c x) z) x) _ :=
        (q.context (fun f => app f (app (app (S c x) z) x)) Beta.left).trans (Kapp c _ _)
      exact underRep x 2 (s.trans ih)

def supply (m : Mode) : (d : Nat) → (Fin d → Term) → Term → Term
  | 0, _, y => y
  | d + 1, f, y => supply m d (fun i => f i.castSucc) (feed m y (f (Fin.last d)))

theorem collapse (m : Mode) (d : Nat) (x y : Term) (j : Nat) :
    Steps (rep (P m d x) (j + 1) y)
      (ks m d (rep x (exponent m d j) (supply m d (fun i => P m i x) y))) := by
  induction d generalizing j y with
  | zero => exact .refl
  | succ d ih =>
    exact (Sapp m (P m d x) (rep (S m (P m d x)) j y)).trans
      (underK m ((transfer m _ _ j).trans (ih _ _)))

theorem underKS (m : Mode) (d : Nat) (p : Steps t u) : Steps (ks m d t) (ks m d u) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact underK m ih

theorem raiseP (m : Mode) (d : Nat) (x : Term) : lift 0 (P m d x) = P m d (lift 0 x) := by
  induction d with
  | zero => rfl
  | succ _ ih => cases m <;> exact congrArg (app _) ih

theorem expandP (m : Mode) (d : Nat) (x : Term) :
    Steps (P m (d + 1) x) (lam (ks m (d + 1) (rep (lift 0 x) (exponent m (d + 1) 0)
      (supply m (d + 1) (fun i => P m i (lift 0 x)) (var 0))))) := by
  apply (Sstep m (P m d x)).trans
  rw [raiseP]
  exact (underK m ((transfer m (P m d (lift 0 x)) (var 0) 0).trans
    (collapse m d _ _ _))).context lam Beta.body

def Quiet (t : Term) : Prop := reducible t = false ∧ weak t = true
def Red (t u : Term) : Prop := Steps t u ∧ reducible u = false

theorem Quiet.up (h : Quiet t) : Quiet (lift 0 t) :=
  ⟨(redLift _ _).trans h.1, (weakLift _ _).trans h.2⟩

theorem Quiet.use (h : Quiet t) (p : reducible u = false) : Quiet (app t u) := by
  have w := h.2
  have a : rootRedex (app t u) = false := by cases t <;> first | rfl | contradiction
  exact ⟨by rw [reducible, a, h.1, p]; rfl, rfl⟩

theorem Quiet.repeatQ (h : Quiet t) (q : Quiet u) (n : Nat) : Quiet (rep t n u) := by
  induction n with
  | zero => exact q
  | succ _ ih => exact h.use ih.1

theorem Quiet.supplyQ (m : Mode) (d : Nat) (f g : Fin d → Term) (h : ∀ i, Red (f i) (g i))
    (p : Steps y t) (q : Quiet t) :
    Steps (supply m d f y) (supply m d g t) ∧ Quiet (supply m d g t) := by
  induction d generalizing y t with
  | zero => exact ⟨p, q⟩
  | succ d ih =>
    let j := Fin.last d
    have z := (p.context (fun u => app u (f j)) Beta.left).trans
      ((h j).1.context (app t) Beta.right)
    have w := q.use (h j).2
    apply ih _ _ (fun i => h i.castSucc)
    · cases m with
      | c =>
        exact (p.context (fun u => app u (app y (f j))) Beta.left).trans
          (z.context (app t) Beta.right)
      | _ => exact z
    · cases m with
      | c => exact q.use w.1
      | _ => exact w

theorem ksNF (m : Mode) (d : Nat) (h : reducible t = false) : reducible (ks m d t) = false := by
  induction d with
  | zero => exact h
  | succ _ ih =>
    have q := (redLift _ 0).trans ih
    cases m with
    | b => exact (Quiet.use (t := var 0) ⟨rfl, rfl⟩ q).1
    | _ => exact q

def passive (m : Mode) : (d : Nat) → Term → Term
  | 0, t => t
  | d + 1, t =>
    let x := lift 0 t
    lam (ks m (d + 1) (rep x (exponent m (d + 1) 0)
      (supply m (d + 1) (fun i => passive m i.val x) (var 0))))
termination_by d _ => d
decreasing_by exact i.isLt

theorem passiveRed (m : Mode) (d : Nat) (h : Quiet t) : Red (P m d t) (passive m d t) := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    cases d with
    | zero => rw [passive]; exact ⟨.refl, h.1⟩
    | succ d =>
      have q := Quiet.supplyQ m (d + 1) _ _ (fun i => ih i i.isLt h.up)
        (.refl (t := var 0)) ⟨rfl, rfl⟩
      rw [passive]
      exact ⟨(expandP m d t).trans
        ((underKS m (d + 1) (underRep _ _ q.1)).context lam Beta.body),
        ksNF m (d + 1) (h.up.repeatQ q.2 _).1⟩

def chain (m : Mode) : (d : Nat) → Term
  | 0 => F m
  | d + 1 => lam (ks m (d + 1) (passive m (exponent m (d + 1) 0)
      (supply m (d + 1) (fun i => chain m i.val) (var 0))))
termination_by d => d
decreasing_by exact i.isLt

theorem chainRed (m : Mode) (d : Nat) : Red (P m d (F m)) (chain m d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => rw [chain]; cases m <;> exact ⟨.refl, rfl⟩
    | succ d =>
      have q := Quiet.supplyQ m (d + 1) _ _ (fun i => ih i i.isLt)
        (.refl (t := var 0)) ⟨rfl, rfl⟩
      have r := passiveRed m (exponent m (d + 1) 0) q.2
      have z := expandP m d (F m)
      rw [lift_F m] at z
      rw [chain]
      exact ⟨z.trans ((underKS m (d + 1) ((underRep _ _ q.1).trans r.1)).context lam Beta.body),
        ksNF m (d + 1) r.2⟩

def depth : Mode → Nat
  | b => 3
  | _ => 4

def form (m : Mode) : Term := K m (chain m (depth m))

theorem exactForm (m : Mode) : Steps (C m) (form m) ∧ Normal (form m) := by
  have p := chainRed m (depth m)
  have q : B m (F m) (F m) = P m (depth m) (F m) := by cases m <;> rfl
  have s := Sapp m (F m) (F m)
  rw [q] at s
  exact ⟨.next .root (s.trans (underK m p.1)), irreducible (ksNF m 1 p.2)⟩

def Result (n : Nat) (m : Mode) : Prop :=
  ∃ t, decode n = some t ∧ Steps t (form m) ∧ Normal (form m)

theorem lid50118297 : Result 50118297 a := ⟨_, rfl, exactForm a⟩
theorem lid50149401 : Result 50149401 b := ⟨_, rfl, exactForm b⟩
theorem lid51673497 : Result 51673497 c := ⟨_, rfl, exactForm c⟩

/-- Leaf count determines compressed node count via `2 * leaves - 1`. -/
def leaves : Term → Nat
  | var _ => 1
  | lam t => leaves t
  | app f t => leaves f + leaves t

theorem leafLift (x : Term) (i : Nat) : leaves (lift i x) = leaves x := by
  induction x generalizing i with
  | var _ => rfl
  | lam _ ih => exact ih _
  | app _ _ ih ig => rw [lift, leaves, ih, ig, leaves]

def bump : Mode → Nat
  | b => 1
  | _ => 0

def factor : Mode → Nat
  | c => 2
  | _ => 1

theorem leafKS (m : Mode) (d : Nat) (t : Term) :
    leaves (ks m d t) = d * bump m + leaves t := by
  induction d with
  | zero => simp [ks]
  | succ d ih =>
    rw [ks, Nat.succ_mul, Nat.add_right_comm, ← ih]
    cases m <;> simp [K, leaves, leafLift, bump, Nat.add_comm]

theorem leafRep (k : Nat) (x y : Term) :
    leaves (rep x k y) = k * leaves x + leaves y := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep, leaves, ih, Nat.succ_mul]; omega

theorem leafSupply (m : Mode) (d : Nat) (f : Fin d → Term) (x y : Term) :
    leaves (supply m d f x) + factor m ^ d * leaves y =
    leaves (supply m d f y) + factor m ^ d * leaves x := by
  induction d generalizing x y with
  | zero => simp [supply, Nat.add_comm]
  | succ d ih =>
    rw [supply, supply]
    specialize ih (fun i => f i.castSucc) (feed m x (f (Fin.last d))) (feed m y (f (Fin.last d)))
    cases m <;> simp only [feed, twice, leaves, factor, Nat.pow_succ, Nat.mul_add,
      Nat.mul_assoc, Nat.two_mul, Nat.one_mul] at * <;> omega

def nextSupply (m : Mode) (d r s : Nat) : Nat :=
  s + factor m ^ d * ((factor m - 1) + r)

theorem supplySucc (m : Mode) (d : Nat) (f : Fin (d + 1) → Term) :
    leaves (supply m (d + 1) f (var 0)) = nextSupply m d (leaves (f (Fin.last d)))
      (leaves (supply m d (fun i => f i.castSucc) (var 0))) := by
  rw [supply, nextSupply]
  have p := leafSupply m d (fun i => f i.castSucc) (feed m (var 0) (f (Fin.last d))) (var 0)
  cases m <;> simp only [feed, twice, leaves, factor, Nat.mul_add] at * <;> omega

def grow : Mode → Nat → Nat
  | a, j => 3 * j + 2
  | b, j => 3 * j + 1
  | c, j => 2 * j + 1

theorem growEq (m : Mode) (n : Nat) : extra m n = grow m n := by
  cases m <;> induction n <;> simp_all [extra, grow] <;> omega

def power (m : Mode) : Nat → Nat → Nat
  | 0, j => j + 1
  | d + 1, j => power m d (grow m j)

theorem powerEq (m : Mode) (d j : Nat) : exponent m d j = power m d j := by
  induction d generalizing j with
  | zero => rfl
  | succ _ ih => rw [exponent, power, growEq, ih]

/-- State at depth `d`: `(prefix leaves, supply leaves)`. -/
def inner (m : Mode) (x : Nat) : Nat → Nat × Nat
  | 0 => (x, 1)
  | d + 1 =>
    let p := inner m x d
    let s := nextSupply m d p.1 p.2
    ((d + 1) * bump m + (power m (d + 1) 0 * x + s), s)

theorem innerEq (m : Mode) (d : Nat) (x : Term) :
    inner m (leaves x) d = (leaves (passive m d x),
      leaves (supply m d (fun i => passive m i x) (var 0))) := by
  induction d generalizing x with
  | zero => rw [inner, passive]; rfl
  | succ d ih =>
    have p := ih (lift 0 x)
    rw [leafLift] at p
    have q := ih x
    rw [inner, passive, leaves, leafKS, leafRep, powerEq, leafLift, supplySucc, supplySucc]
    exact Prod.ext (by rw [p]; rfl) (by rw [q]; rfl)

def outer (m : Mode) : Nat → Nat × Nat
  | 0 => (leaves (F m), 1)
  | d + 1 =>
    let p := outer m d
    let s := nextSupply m d p.1 p.2
    ((d + 1) * bump m + (inner m s (power m (d + 1) 0)).1, s)

theorem outerEq (m : Mode) (d : Nat) :
    outer m d = (leaves (chain m d), leaves (supply m d (fun i => chain m i) (var 0))) := by
  induction d with
  | zero => rw [outer, chain]; rfl
  | succ d ih =>
    have p (e : Nat) (t : Term) : (inner m (leaves t) e).1 = leaves (passive m e t) :=
      congrArg Prod.fst (innerEq m e t)
    rw [outer, chain, leaves, leafKS, powerEq, ← p, supplySucc, ih]
    rfl

def nodes (m : Mode) : Nat := 2 * (bump m + (outer m (depth m)).1) - 1

def compressed : Term → Nat
  | var _ => 1
  | lam t => compressed t
  | app f t => compressed f + compressed t + 1

theorem fullBinary (t : Term) : compressed t + 1 = 2 * leaves t := by
  induction t with
  | var _ => rfl
  | lam _ ih => exact ih
  | app _ _ ih ig => rw [compressed, leaves]; omega

theorem nodesEq (m : Mode) : compressed (form m) = nodes m := by
  rw [← Nat.add_sub_cancel (compressed (form m)) 1, fullBinary]
  have p := leafKS m 1 (chain m (depth m))
  rw [Nat.one_mul] at p
  rw [nodes, outerEq]
  change 2 * leaves (ks m 1 (chain m (depth m))) - 1 = _
  rw [p]

theorem sizeB : compressed (form b) = 154518645671 := by
  rw [nodesEq]
  decide +kernel

theorem sizeC : compressed (form c) = 199754525972366410206599451081863375274284843508357369 := by
  rw [nodesEq]
  decide +kernel

theorem sizeA : compressed (form a) =
    300610832196242746430450504893917118805388148689944663703399 := by
  rw [nodesEq]
  decide +kernel

end Limb.Theory.Passive
