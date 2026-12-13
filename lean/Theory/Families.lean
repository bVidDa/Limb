import Verify

/-!
Affine normal-order reduction families:
  `a + b * q ↠ c + e * q` in `k` strong normal-order steps for all `q : Nat`.

Composition is proved parametrically over an arbitrary total decoder `T`.
The bounded `Limb.Verify.decode` is used only to sanity-check leaf samples;
each leaf retains its universal law as an explicit premise and every composition
inherits only the premises of its parents.
-/
namespace Limb.Theory.Families
open Limb.Trap Limb.Trap.Term Limb.Verify

/-- Strong normal-order step: root, function, argument, including under lambdas. -/
def firstStep (t : Term) : Option {u : Term // Beta t u} :=
  match t with
  | var _ => none
  | lam b => do
    let ⟨u, h⟩ ← firstStep b
    return ⟨lam u, .body h⟩
  | app f a =>
    match f with
    | lam b => some ⟨subst 0 a b, .root⟩
    | f =>
      match firstStep f with
      | some ⟨u, h⟩ => some ⟨app u a, .left h⟩
      | none => do
        let ⟨u, h⟩ ← firstStep a
        return ⟨app f u, .right h⟩

def run : Nat → Term → Option Term
  | 0, t => some t
  | k + 1, t => do
    let u ← firstStep t
    run k u.val

theorem steps (h : run k t = some u) : Steps t u := by
  induction k generalizing t with
  | zero =>
    have : t = u := Option.some.inj h
    subst t
    exact .refl
  | succ k ih =>
    rw [run] at h
    cases e : firstStep t with
    | none => simp [e] at h
    | some s =>
      exact .next s.property (ih (t := s.val) (by simpa [e] using h))

theorem append (h : run k t = some u) (g : run j u = some v) :
    run (k + j) t = some v := by
  induction k generalizing t with
  | zero =>
    have : t = u := Option.some.inj h
    rw [Nat.zero_add, this]
    exact g
  | succ k ih =>
    rw [run] at h
    cases e : firstStep t with
    | none => simp [e] at h
    | some s =>
      rw [Nat.succ_add, run, e]
      exact ih (t := s.val) (by simpa [e] using h)

structure Family where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  k : Nat

def Valid (T : Nat → Term) (x : Family) : Prop :=
  ∀ i, run x.k (T (x.a + x.b * i)) = some (T (x.c + x.e * i))

/-- `q + m * i` and `t + n * i` parameterize the two linked families. -/
structure Witness (x y z : Family) where
  q : Nat
  m : Nat
  t : Nat
  n : Nat
  src : z.a = x.a + x.b * q
  slope : z.b = x.b * m
  mid : x.c + x.e * q = y.a + y.b * t
  rate : x.e * m = y.b * n
  dst : z.c = y.c + y.e * t
  finalRate : z.e = y.e * n
  cost : z.k = x.k + y.k

theorem aff (a b q m i : Nat) :
    a + b * (q + m * i) = a + b * q + b * m * i := by
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem compose (w : Witness x y z) (hx : Valid T x) (hy : Valid T y) :
    Valid T z := by
  intro i
  have l := hx (w.q + w.m * i)
  have r := hy (w.t + w.n * i)
  rw [aff, aff, ← w.src, ← w.slope, w.mid, w.rate] at l
  rw [aff, aff, ← w.dst, ← w.finalRate] at r
  rw [w.cost]
  exact append l r

/-- Natural divisions only propose parameters; the seven equalities re-check
every coefficient, including the degenerate `x.e = 0` case. -/
def witness (x y z : Family) : Option (Witness x y z) := do
  let q := (z.a - x.a) / x.b
  let m := z.b / x.b
  let t := (x.c + x.e * q - y.a) / y.b
  let n := (x.e * m) / y.b
  if h : z.a = x.a + x.b * q ∧ z.b = x.b * m ∧
         x.c + x.e * q = y.a + y.b * t ∧ x.e * m = y.b * n ∧
         z.c = y.c + y.e * t ∧ z.e = y.e * n ∧ z.k = x.k + y.k then
    return ⟨q, m, t, n, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  else none

def sample (x : Family) (i : Nat) : Option (PLift (
    ∃ t u, decode (x.a + x.b * i) = some t ∧
    decode (x.c + x.e * i) = some u ∧ Beta t u)) := do
  match ht : decode (x.a + x.b * i), hu : decode (x.c + x.e * i) with
  | some t, some u =>
    let ⟨v, h⟩ ← firstStep t
    if eq : v = u then return ⟨⟨t, u, ht, hu, eq ▸ h⟩⟩ else none
  | _, _ => none

structure Entry where
  row : Family
  premises : (Nat → Term) → Prop
  sound : ∀ T, premises T → Valid T row

theorem Entry.reduces (f : Entry) (h : f.premises T) (i : Nat) :
    Steps (T (f.row.a + f.row.b * i)) (T (f.row.c + f.row.e * i)) :=
  steps (f.sound T h i)

/-- A family edge preserves the exact normal form under arbitrary beta paths
by Church-Rosser confluence. -/
theorem Entry.transfer (f : Entry) (h : f.premises T) (i : Nat) (nf : Normal v) :
    Steps (T (f.row.a + f.row.b * i)) v ↔ Steps (T (f.row.c + f.row.e * i)) v := by
  have link := f.reduces h i
  constructor
  · intro p
    obtain ⟨_, q, r⟩ := confluence link p
    cases r with
    | refl => exact q
    | next s _ => exact False.elim (nf ⟨_, s⟩)
  · exact link.trans

def check (table : Array Entry) (line : String) : Option Entry := do
  let [a, b, c, e, k, i, j] := line.trimAscii.toString.splitOn " " | none
  let z : Family := ⟨← a.toNat?, ← b.toNat?, ← c.toNat?, ← e.toNat?, ← k.toNat?⟩
  guard (z.b > 0)
  if i == "-1" && j == "-1" then
    guard (z.k == 1)
    let _ ← sample z 0
    let _ ← sample z 1
    return ⟨z, fun T => Valid T z, fun _ h => h⟩
  let l ← table[← i.toNat?]?
  let r ← table[← j.toNat?]?
  let w ← witness l.row r.row z
  return ⟨z, fun T => l.premises T ∧ r.premises T,
    fun T h => compose w (l.sound T h.1) (r.sound T h.2)⟩

#guard (check #[] "1 12 0 1 1 -1 -1").isSome
#guard !(check #[] "1 12 0 2 1 -1 -1").isSome
#guard !(check #[] "1 12 0 1 2 -1 -1").isSome
#guard !(check #[] "1 0 0 1 1 -1 -1").isSome
#guard !(check #[] "13 144 0 1 2 0 0").isSome
#guard (witness ⟨11, 576, 17, 48, 1⟩ ⟨17, 48, 0, 0, 1⟩ ⟨11, 576, 0, 0, 2⟩).isSome
#guard (witness ⟨1, 12, 0, 1, 1⟩ ⟨13, 144, 0, 1, 2⟩ ⟨157, 1728, 0, 1, 3⟩).isSome
#guard !(witness ⟨1, 12, 0, 1, 1⟩ ⟨13, 144, 0, 1, 2⟩ ⟨157, 1728, 1, 1, 3⟩).isSome
#guard !(witness ⟨1, 12, 0, 1, 1⟩ ⟨13, 144, 0, 1, 2⟩ ⟨157, 1728, 0, 1, 4⟩).isSome
#guard (witness ⟨5, 7, 1, 0, 1⟩ ⟨1, 12, 0, 1, 1⟩ ⟨5, 7, 0, 0, 2⟩).isSome

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut table : Array Entry := #[]
  let mut leaves := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let some row := check table line
      | throw (IO.userError s!"Invalid rule at line {table.size + 1} ({line.trimAscii})")
    if row.row.k == 1 then leaves := leaves + 1
    table := table.push row
    if table.size > expected then throw (IO.userError "Too many rules")
  if table.size != expected then
    throw (IO.userError s!"Expected {expected} rules, read {table.size}")
  IO.println s!"{table.size} families, {leaves} leaves, {table.size - leaves} compositions verified"

end Limb.Theory.Families
