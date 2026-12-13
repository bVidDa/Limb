import Std.Data.HashMap
import Confluence

/-!
Independent Lean 4 `nuevo-lambda` decoder and certificate verifier for `limb`.
Verifies both normalization witnesses (`N`) and non-termination witnesses (`C` via
safe marking tables `T` or periodic complete developments).
-/
open Limb.Trap Limb.Trap.Term
namespace Limb.Verify

def gamma : Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _ => none
  | fuel + 1, p => do
    if p % 2 == 1 then return (1, 0, p / 2)
    let (b, s, h) ← gamma fuel (p / 2)
    return (2 * b, s + b * (h % 2), h / 2)

def wrap : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lam (wrap k t)

def readTerm : Nat → Nat → Nat → Bool → Nat → Option (Term × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, n, d, more, run => do
    let (extra, choice, rest) ← if run == 8 then do
      let (b, s, head) ← gamma 12 (n + 1)
      let extra := b + s - 1
      guard (extra ≤ 4088)
      let depth := d + extra
      let x := if more then head % (depth + 1) else min head depth
      let q := if more then head / (depth + 1) else head - x
      pure (extra, if x == depth then depth + 1 else x, q)
    else if more then pure (0, n % (d + 2), n / (d + 2))
    else if n < d then pure (0, n, 0)
    else pure (0, d + (n - d) % 2, (n - d) / 2)
    let d := d + extra
    if choice < d then return (wrap extra (var (d - 1 - choice)), rest)
    if choice == d then
      let (b, r) ← readTerm fuel rest (d + 1) more (run + 1)
      return (lam b, r)
    let (f, q) ← readTerm fuel rest d true 0
    let (a, r) ← readTerm fuel q d more 0
    return (wrap extra (app f a), r)

def decode (n : Nat) : Option Term := do
  let (t, r) ← readTerm 64 n 0 false 0
  guard (r == 0)
  return t

deriving instance DecidableEq for Term

def rootRedex : Term → Bool
  | app (lam _) _ => true
  | _ => false

theorem badRoot (h : rootRedex t = true) : ¬ Normal t := by
  intro nf
  cases t with
  | app f a =>
    cases f with
    | lam => exact nf ⟨_, .root⟩
    | _ => contradiction
  | _ => contradiction

def reducible : Term → Bool
  | var _ => false
  | lam b => reducible b
  | app f a => rootRedex (app f a) || reducible f || reducible a

theorem hasBeta (h : reducible t = true) : ¬ Normal t := by
  induction t with
  | var => contradiction
  | lam b ih =>
    intro nf
    exact ih h (by rintro ⟨_, s⟩; exact nf ⟨_, .body s⟩)
  | app f a il ir =>
    intro nf
    simp only [reducible, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact badRoot h nf
    · exact il h (by rintro ⟨_, s⟩; exact nf ⟨_, .left s⟩)
    · exact ir h (by rintro ⟨_, s⟩; exact nf ⟨_, .right s⟩)

theorem iterDev_add (n m : Nat) (t : Term) :
    iterDev (n + m) t = iterDev m (iterDev n t) := by
  induction n generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ _ ih => rw [Nat.succ_add, iterDev, iterDev, ih]

theorem periodic (pos : 0 < p) (h : iterDev p t = t) (bad : ¬ Normal t) :
    ¬ HasNormalForm t := by
  intro nf
  obtain ⟨n, ok⟩ := complete nf
  have eq : iterDev (n * p) t = t := by
    clear ok
    induction n with
    | zero => rw [Nat.zero_mul]; rfl
    | succ n ih => rw [Nat.succ_mul, iterDev_add, ih, h]
  have ge : n ≤ n * p := Nat.le_mul_of_pos_right _ pos
  have s := iterDevSteps (n * p - n) (iterDev n t)
  rw [← iterDev_add, Nat.add_sub_of_le ge, eq] at s
  have preserved : ∀ {x y}, Steps x y → Normal x → Normal y := by
    rintro x y st normal
    cases st with
    | refl => exact normal
    | next step _ => exact False.elim (normal ⟨_, step⟩)
  exact bad (preserved s ok)

def same (t u : Term) : Decidable (t = u) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t u fun _ =>
    match t, u with
    | lam x, lam y =>
      match same x y with
      | .isTrue h => .isTrue (congrArg lam h)
      | .isFalse h => .isFalse fun e => h (lam.inj e)
    | app f a, app g b =>
      match same f g with
      | .isFalse h => .isFalse fun e => h (app.inj e).1
      | .isTrue h =>
        match same a b with
        | .isTrue i => .isTrue (app_eq h i)
        | .isFalse i => .isFalse fun e => i (app.inj e).2
    | var i, var j => inferInstanceAs (Decidable (var i = var j))
    | var _, lam _ | var _, app _ _ | lam _, app _ _ | lam _, var _
    | app _ _, lam _ | app _ _, var _ => .isFalse (by intro h; contradiction)

abbrev Op (α : Type) := Nat → Term → Term → α
abbrev Exact {α} (v : α) := {u : α // u = v}
structure Cached {α} (op : Op α) where
  depth : Nat
  arg : Term
  input : Term
  output : Exact (op depth arg input)

def findCached {α} {op : Op α} (d : Nat) (a t : Term) (key : USize) :
    Std.HashMap (USize × Nat) (Cached op) → Option (Exact (op d a t))
  | table => do
    let some entry := table[(key, d)]? | none
    letI := same entry.input t
    letI := same entry.arg a
    if e : entry.depth = d then
      if f : entry.input = t then
        if g : entry.arg = a then
          some (by rw [← e, ← f, ← g]; exact entry.output)
        else none
      else none
    else none

abbrev Mem {α} (op : Op α) (v : α) :=
  ∀ (R : Type), [Subsingleton R] → Std.HashMap (USize × Nat) (Cached op) →
    (Exact v → Std.HashMap (USize × Nat) (Cached op) → R) → R

def runMem {α} {op : Op α} {v : α} (job : Mem op v) : Exact v :=
  letI : Subsingleton (Exact v) := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  job (Exact v) {} (fun u _ => u)

def memo {α} (op : Op α) (d : Nat) (a t : Term) (work : Unit → Mem op (op d a t)) :
    Mem op (op d a t) :=
  fun R _ entries k =>
    withPtrAddr t (fun key =>
      match findCached d a t key entries with
      | some u => k u entries
      | none => work () R entries fun u more => k u (more.insert (key, d) ⟨d, a, t, u⟩))
      (fun _ _ => Subsingleton.elim _ _)

def reuse {v : Term} (t : Term) (r : Exact v) : Exact v :=
  match same t r.val with
  | .isTrue h => ⟨t, h.trans r.property⟩
  | .isFalse _ => r

def liftOp (d : Nat) (_ t : Term) := lift d t

def liftD (d : Nat) (t : Term) : Mem liftOp (lift d t) :=
  memo liftOp d (var 0) t fun _ =>
  match t with
  | var i => fun _ _ c k => k ⟨lift d (var i), rfl⟩ c
  | lam b => fun R _ c k =>
    liftD (d + 1) b R c fun ⟨x, e⟩ s => k (reuse t ⟨lam x, congrArg lam e⟩) s
  | app f a => fun R _ c k =>
    liftD d f R c fun ⟨x, e⟩ s =>
    liftD d a R s fun ⟨y, i⟩ z => k (reuse t ⟨app x y, app_eq e i⟩) z

def Args : Nat → Term → Type
  | 0, _ => Unit
  | n + 1, a => Thunk ((u : Exact (lift 0 a)) × Args n u.val)

def prepare (a : Term) : (n : Nat) → Args n a
  | 0 => ()
  | n + 1 => Thunk.mk fun _ =>
    let u := runMem (liftD 0 a)
    ⟨u, prepare u.val n⟩

def advance (a : Term) : (n : Nat) → Args n a →
    (k : Nat) × (u : Exact (lift 0 a)) × Args k u.val
  | 0, _ =>
    let u := runMem (liftD 0 a)
    ⟨64, u, prepare u.val 64⟩
  | n + 1, tail => ⟨n, Thunk.get tail⟩

def substD (d : Nat) (a t : Term) {n : Nat} (args : Args n a) : Mem subst (subst d a t) :=
  memo subst d a t fun _ =>
  match t with
  | var i => fun _ _ c k => k ⟨subst d a (var i), rfl⟩ c
  | lam b => fun R _ c k =>
    let ⟨_, ⟨u, h⟩, tail⟩ := advance a n args
    substD (d + 1) u b tail R c fun ⟨x, e⟩ s => k (reuse t ⟨lam x, by rw [subst, ← h, e]⟩) s
  | app f b => fun R _ c k =>
    substD d a f args R c fun ⟨x, e⟩ s =>
    substD d a b args R s fun ⟨y, i⟩ z => k (reuse t ⟨app x y, app_eq e i⟩) z

def redOp (_ : Nat) (_ t : Term) := reducible t

def redD (t : Term) : Mem redOp (reducible t) :=
  memo redOp 0 (var 0) t fun _ =>
  match t with
  | var _ => fun _ _ c k => k ⟨false, rfl⟩ c
  | lam b => redD b
  | app f a => fun R _ c k =>
    redD f R c fun ⟨x, e⟩ s =>
    redD a R s fun ⟨y, i⟩ z => k ⟨rootRedex (app f a) || x || y, by rw [e, i]; rfl⟩ z

abbrev Path := List Bool

def contract (t : Term) (path : Path) : Option {u : Term // Beta t u} :=
  match path, t with
  | [], app (lam b) a =>
    let ⟨u, h⟩ := runMem (substD 0 a b (prepare a 64))
    some ⟨u, by rw [h]; exact .root⟩
  | false :: p, lam b => do
    let ⟨u, h⟩ ← contract b p
    return ⟨lam u, .body h⟩
  | false :: p, app f a => do
    let ⟨u, h⟩ ← contract f p
    return ⟨app u a, .left h⟩
  | true :: p, app f a => do
    let ⟨u, h⟩ ← contract a p
    return ⟨app f u, .right h⟩
  | _, _ => none

def walk (t : Term) : List Path → Option {u : Term // Steps t u}
  | [] => some ⟨t, .refl⟩
  | p :: ps => do
    let ⟨v, h⟩ ← contract t p
    let ⟨u, s⟩ ← walk v ps
    return ⟨u, .next h s⟩

def verify (n k : Nat) (rows : Option (List Row)) (period : Nat := 1)
    (paths : List Path := []) : Bool :=
  match decode n with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ =>
      match rows with
      | some rs => check rs u
      | none => decide (0 < period) && reducible u && decide (iterDev period u = u)

theorem verified {n k rows period paths} (h : verify n k rows period paths = true) :
    ∃ t, decode n = some t ∧ ¬ HasNormalForm t := by
  unfold verify at h
  cases e : decode n with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk (iterDev k t) paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w] at h
      refine ⟨t, rfl, backwards ((iterDevSteps k t).trans s) ?_⟩
      cases rows with
      | some rs => exact sound h
      | none =>
        obtain ⟨left, b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨pos, a⟩ := Bool.and_eq_true_iff.mp left
        exact periodic (of_decide_eq_true pos) (of_decide_eq_true b) (hasBeta a)

theorem irreducible (h : reducible t = false) : Normal t := by
  have detect : ∀ {x y}, Beta x y → reducible x = true := by
    intro x y st
    induction st with
    | root => rfl
    | body _ ih => exact ih
    | left _ ih => simp [reducible, ih]
    | right _ ih => simp [reducible, ih]
  rintro ⟨_, s⟩
  rw [detect s] at h
  contradiction

def verifyNormal (n : Nat) (target : Option Nat) (paths : List Path) : Bool :=
  match decode n with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ =>
      !(runMem (redD u)).val && match target with
      | none => true
      | some dest => decide (decode dest = some u)

theorem normalVerified (h : verifyNormal n target paths = true) :
    ∃ t u, decode n = some t ∧ Steps t u ∧ Normal u ∧
      ∀ dest, target = some dest → decode dest = some u := by
  unfold verifyNormal at h
  cases e : decode n with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w, Bool.and_eq_true, Bool.not_eq_true'] at h
      have e := (runMem (redD u)).property
      refine ⟨t, u, rfl, s, irreducible (e.symm.trans h.1), ?_⟩
      rintro dest rfl
      exact of_decide_eq_true h.2

-- Golden compile-time kernel checks
theorem periodic735273 : ∃ t, decode 735273 = some t ∧ ¬ HasNormalForm t :=
  verified (k := 3) (rows := none) (period := 1) (paths := []) (by decide)

#guard verify 0 0 none = false
#guard verify 21185 0 none = false
#guard verify 21185 1 none = false
#guard verifyNormal 0 (some 0) [] = true
#guard verifyNormal 21185 (some 0) [[]] = true
#guard verifyNormal 21185 (some 1) [[]] = false
#guard verifyNormal 441 none [[]] = false
#guard (decode 397160083).isSome
#guard (decode 400134825).isSome

def parseRows : List String → Option (List Row)
  | [] => some []
  | f :: a :: b :: rest => do
    let arg ← if a == "-1" then pure none else some <$> a.toNat?
    return ((← f.toNat?), arg, (← b.toNat?)) :: (← parseRows rest)
  | _ => none

def parsePath (s : String) : Option Path := do
  let 'r' :: cs := s.toList | none
  cs.mapM fun c => match c with
    | '0' => some false
    | '1' => some true
    | _ => none

namespace Batch

inductive Reader where
  | variableMark (value : Option Nat)
  | query (run : Nat → Bool)

def Reader.read : Reader → Nat → Bool
  | .variableMark v => fun i => v == some i
  | .query run => run

def mkArrayMemo (bound : Nat) (f : Nat → Bool) : Array (Thunk Bool) :=
  Array.ofFn (n := bound) fun i => Thunk.mk fun _ => f i.val

def fetchArray (f : Nat → Bool) (cache : Array (Thunk Bool)) (m : Nat) : Bool :=
  match cache[m]? with | some x => x.get | none => f m

theorem fetchArray_mkArrayMemo (bound : Nat) (f : Nat → Bool) :
    fetchArray f (mkArrayMemo bound f) = f := by
  funext m; unfold fetchArray mkArrayMemo
  by_cases h : m < bound
  · simp [h]; rfl
  · simp [Nat.le_of_not_gt h]

@[noinline] def remember (bound : Nat) (f : Nat → Bool) : Reader :=
  let a := Thunk.mk fun _ => f 0; let b := Thunk.mk fun _ => f 1
  let c := Thunk.mk fun _ => f 2; let d := Thunk.mk fun _ => f 3
  let e := Thunk.mk fun _ => f 4; let tail := Thunk.mk fun _ => mkArrayMemo bound f
  .query fun i => match i with
    | 0 => a.get | 1 => b.get | 2 => c.get | 3 => d.get | 4 => e.get
    | n + 5 => fetchArray f tail.get (n + 5)

theorem remember_eq (bound : Nat) (f : Nat → Bool) : (remember bound f).read = f := by
  funext i; match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n + 5 => exact congrFun (fetchArray_mkArrayMemo bound f) (n + 5)

def safe (rows : List Row) : Bool :=
  rows.contains (1, some 0, 1) &&
  rows.all (fun (f, a, b) => f != 0 || b == 0 || a == some 1)

def maxMark (rows : List Row) : Nat :=
  rows.foldl (fun mx (f, a, b) => Nat.max mx (Nat.max f (Nat.max (a.getD 0) b))) 0

def appRules (rows : List Row) (m : Nat) : List (Nat × Option Nat) :=
  (rows.filter (fun row => row.2.2 == m)).map fun (f, a, _) => (f, a)

def insertGroup (a : Option Nat) (b : Nat) :
    List (Option Nat × List Nat) → List (Option Nat × List Nat)
  | [] => [(a, [b])]
  | (a', bs) :: rest =>
    if a' == a then (a', b :: bs) :: rest else (a', bs) :: insertGroup a b rest

def groupLams (rows : List Row) (m : Nat) : List (Option Nat × List Nat) :=
  (rows.filter (fun row => row.1 == m)).foldr (fun (_, a, b) acc => insertGroup a b acc) []

theorem all_insertGroup (P : Option Nat → Nat → Bool) (a : Option Nat) (b : Nat)
    (gs : List (Option Nat × List Nat)) :
    (insertGroup a b gs).all (fun (a', bs) => bs.all (P a')) =
    (P a b && gs.all (fun (a', bs) => bs.all (P a'))) := by
  induction gs with
  | nil => simp [insertGroup]
  | cons hd tl ih =>
    rcases hd with ⟨a', bs⟩; simp only [insertGroup]; split
    · rename_i h; have eq : a' = a := eq_of_beq h; subst eq; simp [Bool.and_assoc]
    · simp [ih, Bool.and_left_comm]

theorem all_groupLams (rows : List Row) (m : Nat) (P : Option Nat → Nat → Bool) :
    (groupLams rows m).all (fun (a, bs) => bs.all (P a)) =
    (rows.filter (fun row => row.1 == m)).all (fun (_, a, b) => P a b) := by
  unfold groupLams
  induction (rows.filter (fun row => row.1 == m)) with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨f, a, b⟩; simp [all_insertGroup, ih]

structure Table where
  rows : List Row
  bound : Nat
  valid : Exact (safe rows)
  appsArr : Array (List (Nat × Option Nat))
  apps_ok : ∀ i, appsArr[i]?.getD (appRules rows i) = appRules rows i
  lamsArr : Array (List (Option Nat × List Nat))
  lams_ok : ∀ i, lamsArr[i]?.getD (groupLams rows i) = groupLams rows i

@[inline] def Table.apps (p : Table) (m : Nat) : List (Nat × Option Nat) :=
  p.appsArr[m]?.getD (appRules p.rows m)

@[inline] def Table.lams (p : Table) (m : Nat) : List (Option Nat × List Nat) :=
  p.lamsArr[m]?.getD (groupLams p.rows m)

theorem Table.apps_eq (p : Table) (m : Nat) : p.apps m = appRules p.rows m := p.apps_ok m
theorem Table.lams_eq (p : Table) (m : Nat) : p.lams m = groupLams p.rows m := p.lams_ok m

def prepareTable (rows : List Row) : Table :=
  let bound := Nat.min (maxMark rows + 1) 64
  let appsArr := Array.ofFn (n := bound) fun i => appRules rows i.val
  let lamsArr := Array.ofFn (n := bound) fun i => groupLams rows i.val
  ⟨rows, bound, ⟨safe rows, rfl⟩,
    appsArr, fun i => by by_cases h : i < bound <;> simp [appsArr, h],
    lamsArr, fun i => by by_cases h : i < bound <;> simp [lamsArr, h]⟩

-- Tier 1: zero-Thunk-allocation backtracking checker (`cap = 512`)

@[inline] def mkFast (ok : Bool) (rem : UInt32) : UInt32 :=
  if ok then (rem <<< 1) ||| 1 else rem <<< 1

@[inline] def fastOk (r : UInt32) : Bool := (r &&& 1) == 1
@[inline] def fastFuel (r : UInt32) : UInt32 := r >>> 1

theorem fastOk_zero : fastOk 0 = false := rfl

theorem fastOk_mkFast (ok : Bool) (rem : UInt32) : fastOk (mkFast ok rem) = ok := by
  cases ok
  · have h0 : (rem <<< 1) &&& 1 = 0 := by
      apply UInt32.eq_of_toBitVec_eq
      change (rem.toBitVec <<< (1 : UInt32).toBitVec) &&& 1#32 = 0#32
      apply BitVec.eq_of_getLsbD_eq; intro i; simp; omega
    change (((rem <<< 1) &&& 1) == 1) = false; rw [h0]; rfl
  · have h1 : ((rem <<< 1) ||| 1) &&& 1 = 1 := by
      apply UInt32.eq_of_toBitVec_eq
      change ((rem.toBitVec <<< (1 : UInt32).toBitVec) ||| 1#32) &&& 1#32 = 1#32
      apply BitVec.eq_of_getLsbD_eq; intro i; cases i <;> simp
    change ((((rem <<< 1) ||| 1) &&& 1) == 1) = true; rw [h1]; rfl

def envLookup : List (Option Nat) → Nat → Option Nat
  | [], _ => some 0
  | v :: _, 0 => v
  | _ :: rest, i + 1 => envLookup rest i

def envMatch : @& List (Option Nat) → @& Nat → @& Nat → Bool
  | [], _, m => 0 == m
  | none :: _, 0, _ => false
  | some v :: _, 0, m => v == m
  | _ :: rest, i + 1, m => envMatch rest i m

theorem envLookup_nil : envLookup [] = fun _ => some 0 := by funext i; rfl
theorem envLookup_cons (a : Option Nat) (env : List (Option Nat)) :
    envLookup (a :: env) = Limb.Trap.bind (envLookup env) a := by funext i; cases i <;> rfl

theorem envMatch_eq (env : List (Option Nat)) (i m : Nat) :
    envMatch env i m = (envLookup env i == some m) := by
  induction env generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    cases i with
    | zero => cases hd <;> rfl
    | succ j => cases hd <;> exact ih j

@[specialize] def fastAllMarks (go : Nat → UInt32 → UInt32) : @& List Nat → UInt32 → UInt32
  | [], f => mkFast true f
  | b :: bs, f => let r := go b f; if fastOk r then fastAllMarks go bs (fastFuel r) else r

@[specialize] def fastAllGroups (go : Option Nat → Nat → UInt32 → UInt32) :
    @& List (Option Nat × List Nat) → UInt32 → UInt32
  | [], f => mkFast true f
  | (a, bs) :: gs, f =>
    let r := fastAllMarks (go a) bs f
    if fastOk r then fastAllGroups go gs (fastFuel r) else r

@[specialize] def fastAnyApp (goL goR : Nat → UInt32 → UInt32) :
    @& List (Nat × Option Nat) → UInt32 → UInt32
  | [], f => mkFast false f
  | (fn, arg) :: rs, f =>
    if f == 0 then 0
    else
      let r1 := goL fn f
      if fastOk r1 then
        let f1 := fastFuel r1
        match arg with
        | none => r1
        | some j =>
          if f1 == 0 then 0
          else
            let r2 := goR j f1
            if fastOk r2 then r2 else fastAnyApp goL goR rs (fastFuel r2)
      else fastAnyApp goL goR rs (fastFuel r1)

theorem fastAllMarks_sound {go : Nat → UInt32 → UInt32} {P : Nat → Bool}
    (hgo : ∀ b f, fastOk (go b f) = true → P b = true) :
    ∀ bs f, fastOk (fastAllMarks go bs f) = true → bs.all P = true := by
  intro bs; induction bs with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    intro f h; simp only [fastAllMarks] at h; split at h
    · rename_i ok1; simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨hgo b f ok1, ih (fastFuel (go b f)) h⟩
    · rename_i no1; exact False.elim (no1 h)

theorem fastAllGroups_sound {go : Option Nat → Nat → UInt32 → UInt32} {P : Option Nat → Nat → Bool}
    (hgo : ∀ a b f, fastOk (go a b f) = true → P a b = true) :
    ∀ gs f, fastOk (fastAllGroups go gs f) = true →
      gs.all (fun (a, bs) => bs.all (P a)) = true := by
  intro gs; induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    rcases g with ⟨a, bs⟩; intro f h; simp only [fastAllGroups] at h; split at h
    · rename_i ok1; simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨fastAllMarks_sound (hgo a) bs f ok1, ih _ h⟩
    · rename_i no1; exact False.elim (no1 h)

theorem fastAnyApp_sound {goL goR : Nat → UInt32 → UInt32} {PL PR : Nat → Bool}
    (hL : ∀ m f, fastOk (goL m f) = true → PL m = true)
    (hR : ∀ m f, fastOk (goR m f) = true → PR m = true) :
    ∀ rs f, fastOk (fastAnyApp goL goR rs f) = true →
      rs.any (fun (fn, arg) => PL fn && match arg with | none => true | some j => PR j) = true := by
  intro rs; induction rs with
  | nil => intro f h; simp [fastAnyApp, fastOk_mkFast] at h
  | cons r rs ih =>
    rcases r with ⟨fn, arg⟩; intro f h; simp only [fastAnyApp] at h; split at h
    · simp [fastOk_zero] at h
    · split at h
      · rename_i ok1; cases arg with
        | none => simp [List.any_cons, hL fn f ok1]
        | some j =>
          simp only at h; split at h
          · simp [fastOk_zero] at h
          · split at h
            · rename_i ok2; simp [List.any_cons, hL fn f ok1, hR j (fastFuel (goL fn f)) ok2]
            · simp [List.any_cons, ih _ h]
      · simp [List.any_cons, ih _ h]

def fastCheck (p : @& Table) (t : @& Term) (env : @& List (Option Nat)) (m : @& Nat) (fuel : UInt32) : UInt32 :=
  if fuel == 0 then 0
  else
    let rem := fuel - 1
    match t with
    | var i => mkFast (envMatch env i m) rem
    | lam M =>
      if m == 0 then mkFast false rem
      else fastAllGroups (fun a => let env' := a :: env; fun b f => fastCheck p M env' b f) (p.lams m) rem
    | app F A =>
      fastAnyApp
        (fun fn f => match F with
          | var v => mkFast (envMatch env v fn) (f - 1)
          | lam _ => if fn == 0 then mkFast false (f - 1) else fastCheck p F env fn f
          | _ => fastCheck p F env fn f)
        (fun j f => match A with
          | var v => mkFast (envMatch env v j) (f - 1)
          | lam _ => if j == 0 then mkFast false (f - 1) else fastCheck p A env j f
          | _ => fastCheck p A env j f)
        (p.apps m) rem

theorem fastCheck_sound (p : Table) (t : Term) (env : List (Option Nat)) (m : Nat) (fuel : UInt32)
    (h : fastOk (fastCheck p t env m fuel) = true) :
    checkMark p.rows t (envLookup env) m = true := by
  induction t generalizing env m fuel with
  | var i =>
    unfold fastCheck at h; split at h
    · simp [fastOk_zero] at h
    · dsimp only at h; simp only [fastOk_mkFast, envMatch_eq] at h; exact h
  | lam M ih =>
    unfold fastCheck at h; split at h
    · simp [fastOk_zero] at h
    · dsimp only at h; split at h
      · simp [fastOk_mkFast] at h
      · rename_i _ hnz
        have hall := fastAllGroups_sound
          (P := fun a b => checkMark p.rows M (Limb.Trap.bind (envLookup env) a) b)
          (fun a b f hf => by have := ih (a :: env) b f hf; rwa [envLookup_cons] at this)
          (p.lams m) (fuel - 1) h
        rw [p.lams_eq, all_groupLams (P := fun a b => checkMark p.rows M (Limb.Trap.bind (envLookup env) a) b),
          List.all_filter] at hall
        have hm : (m != 0) = true := by simp [bne, hnz]
        rw [checkMark, hm, Bool.true_and]
        simpa [bne] using hall
  | app F A il ir =>
    unfold fastCheck at h; split at h
    · simp [fastOk_zero] at h
    · dsimp only at h
      have hL : ∀ fn f, fastOk (match F with
          | var v => mkFast (envMatch env v fn) (f - 1)
          | lam _ => if fn == 0 then mkFast false (f - 1) else fastCheck p F env fn f
          | _ => fastCheck p F env fn f) = true →
          checkMark p.rows F (envLookup env) fn = true := by
        intro fn f hf; cases F with
        | var v => simpa [fastOk_mkFast, envMatch_eq, checkMark] using hf
        | lam b =>
          simp only at hf; split at hf
          · simp [fastOk_mkFast] at hf
          · exact il env fn f hf
        | app x y => exact il env fn f hf
      have hR : ∀ j f, fastOk (match A with
          | var v => mkFast (envMatch env v j) (f - 1)
          | lam _ => if j == 0 then mkFast false (f - 1) else fastCheck p A env j f
          | _ => fastCheck p A env j f) = true →
          checkMark p.rows A (envLookup env) j = true := by
        intro j f hf; cases A with
        | var v => simpa [fastOk_mkFast, envMatch_eq, checkMark] using hf
        | lam b =>
          simp only at hf; split at hf
          · simp [fastOk_mkFast] at hf
          · exact ir env j f hf
        | app x y => exact ir env j f hf
      have hany := fastAnyApp_sound hL hR (p.apps m) (fuel - 1) h
      rw [p.apps_eq] at hany
      simp only [appRules, List.any_map, List.any_filter, Function.comp_def] at hany
      rw [checkMark]; simp only [memo_eq, Bool.and_assoc]; exact hany

-- Tier 2: closed-subterm & unused-binder memoizing reader with exact-size Array cache

def closedAt (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | lam b => closedAt (d + 1) b
  | app f a => closedAt d f && closedAt d a

def freeDepth : Term → Nat
  | var i => i + 1
  | lam b => freeDepth b - 1
  | app f a => Nat.max (freeDepth f) (freeDepth a)

theorem closedAt_iff_freeDepth (t : Term) (d : Nat) :
    closedAt d t = decide (freeDepth t ≤ d) := by
  induction t generalizing d with
  | var i =>
    simp only [closedAt, freeDepth]; by_cases h : i < d
    · simp [h, Nat.succ_le_of_lt h]
    · simp [h, show ¬ (i + 1 ≤ d) by omega]
  | lam b ih =>
    simp only [closedAt, freeDepth, ih (d + 1)]; by_cases h : freeDepth b ≤ d + 1
    · simp [h, show freeDepth b - 1 ≤ d by omega]
    · simp [h, show ¬ (freeDepth b - 1 ≤ d) by omega]
  | app f a il ir =>
    simp only [closedAt, freeDepth, il d, ir d]
    by_cases hf : freeDepth f ≤ d <;> by_cases ha : freeDepth a ≤ d <;> simp [hf, ha, Nat.max_le]

theorem checkMark_agree (rows : List Row) (t : Term) (σ τ : Nat → Option Nat) (d : Nat)
    (hc : closedAt d t = true) (h : ∀ i, i < d → σ i = τ i) :
    checkMark rows t σ = checkMark rows t τ := by
  induction t generalizing d σ τ with
  | var i => simp only [closedAt, decide_eq_true_eq] at hc; funext m; simp [checkMark, h i hc]
  | app f a il ir =>
    simp only [closedAt, Bool.and_eq_true] at hc; funext m
    simp only [checkMark, il σ τ d hc.1 h, ir σ τ d hc.2 h]
  | lam b ih =>
    funext m; simp only [checkMark]; congr 1
    apply List.all_congr rfl; intro r; rcases r with ⟨f, a, b'⟩
    have hb : checkMark rows b (Limb.Trap.bind σ a) = checkMark rows b (Limb.Trap.bind τ a) :=
      ih _ _ (d + 1) hc fun i hi => by cases i with | zero => rfl | succ j => exact h j (Nat.lt_of_succ_lt_succ hi)
    rw [hb]

theorem checkMark_closed (rows : List Row) (t : Term) (σ τ : Nat → Option Nat)
    (hc : freeDepth t = 0) : checkMark rows t σ = checkMark rows t τ :=
  checkMark_agree rows t σ τ 0 (by rw [closedAt_iff_freeDepth, hc]; rfl)
    fun _ hi => False.elim (Nat.not_lt_zero _ hi)

def usesVar (k : Nat) : Term → Bool
  | var i => i == k
  | lam b => usesVar (k + 1) b
  | app f a => usesVar k f || usesVar k a

theorem checkMark_unused (rows : List Row) (t : Term) (σ τ : Nat → Option Nat) (k : Nat)
    (hu : usesVar k t = false) (heq : ∀ i, i ≠ k → σ i = τ i) :
    checkMark rows t σ = checkMark rows t τ := by
  induction t generalizing k σ τ with
  | var i => simp only [usesVar, beq_eq_false_iff_ne] at hu; funext m; simp [checkMark, heq i hu]
  | app f a il ir =>
    simp only [usesVar, Bool.or_eq_false_iff] at hu; funext m
    simp only [checkMark, il σ τ k hu.1 heq, ir σ τ k hu.2 heq]
  | lam b ih =>
    funext m; simp only [checkMark]; congr 1
    apply List.all_congr rfl; intro r; rcases r with ⟨f, a, b'⟩
    have hb : checkMark rows b (Limb.Trap.bind σ a) = checkMark rows b (Limb.Trap.bind τ a) :=
      ih _ _ (k + 1) hu fun i hi => by
        cases i with | zero => rfl | succ j => exact heq j (fun h => hi (congrArg Nat.succ h))
    rw [hb]

def save (bound : Nat) (many : Bool) (f : Nat → Bool) : Reader :=
  if many then remember bound f else .query f

theorem save_eq (bound : Nat) (many : Bool) (f : Nat → Bool) : (save bound many f).read = f := by
  cases many
  · rfl
  · exact remember_eq bound f

inductive CTerm where
  | var (i : Nat)
  | lam (body : CTerm) (usesZero : Bool) (closed : Option (Thunk Reader))
  | app (f a : CTerm) (closed : Option (Thunk Reader))

def evalApp (p : Table) (goF goA : (Nat → Option Nat) → Bool → Reader)
    (σ : Nat → Option Nat) (many : Bool) : Reader :=
  let l := Thunk.mk fun _ => goF σ true
  let r := Thunk.mk fun _ => goA σ true
  save p.bound many fun m =>
    (p.apps m).any fun (f, a) =>
      l.get.read f && match a with | none => true | some j => r.get.read j

def evalLam (p : Table) (goB : (Nat → Option Nat) → Bool → Reader) (usesZero : Bool)
    (σ : Nat → Option Nat) (many : Bool) : Reader :=
  if usesZero then
    save p.bound many fun m =>
      m != 0 && (p.lams m).all fun (a, bs) =>
        match bs with
        | [] => true
        | [b] => (goB (Limb.Trap.bind σ a) false).read b
        | _ => let r := goB (Limb.Trap.bind σ a) true; bs.all r.read
  else
    let r := Thunk.mk fun _ => goB (Limb.Trap.bind σ none) true
    save p.bound many fun m =>
      m != 0 && (p.lams m).all fun (_, bs) => bs.all r.get.read

def evalCTerm (p : Table) (ct : CTerm) (σ : Nat → Option Nat) (many : Bool) : Reader :=
  match ct with
  | .var i => .variableMark (σ i)
  | .lam _ _ (some r) => r.get
  | .lam cb uz none => evalLam p (evalCTerm p cb) uz σ many
  | .app _ _ (some r) => r.get
  | .app cf ca none => evalApp p (evalCTerm p cf) (evalCTerm p ca) σ many

def annotate (p : Table) : Term → CTerm × Nat
  | var i => (.var i, i + 1)
  | lam b =>
    let (cb, db) := annotate p b; let d := db - 1; let uz := usesVar 0 b
    let cached := if d == 0 then
      some (Thunk.mk fun _ => evalLam p (evalCTerm p cb) uz (fun _ => some 0) true) else none
    (.lam cb uz cached, d)
  | app f a =>
    let (cf, df) := annotate p f; let (ca, da) := annotate p a; let d := Nat.max df da
    let cached := if d == 0 then
      some (Thunk.mk fun _ => evalApp p (evalCTerm p cf) (evalCTerm p ca) (fun _ => some 0) true) else none
    (.app cf ca cached, d)

theorem evalApp_eq (p : Table) {f a : Term} {goF goA : (Nat → Option Nat) → Bool → Reader}
    (hf : ∀ σ many, (goF σ many).read = checkMark p.rows f σ)
    (ha : ∀ σ many, (goA σ many).read = checkMark p.rows a σ)
    (σ : Nat → Option Nat) (many : Bool) :
    (evalApp p goF goA σ many).read = checkMark p.rows (app f a) σ := by
  rw [evalApp, save_eq]; funext m
  simp only [checkMark, memo_eq, Thunk.get, hf, ha, p.apps_eq, appRules,
    List.any_map, List.any_filter, Function.comp_def, Bool.and_assoc]
  rfl

theorem evalLam_eq (p : Table) {b : Term} {goB : (Nat → Option Nat) → Bool → Reader}
    (hb : ∀ σ many, (goB σ many).read = checkMark p.rows b σ)
    (σ : Nat → Option Nat) (many : Bool) :
    (evalLam p goB (usesVar 0 b) σ many).read = checkMark p.rows (lam b) σ := by
  unfold evalLam
  cases huz : usesVar 0 b
  · simp only [Bool.false_eq_true, ↓reduceIte, save_eq]; funext m
    simp only [checkMark, p.lams_eq, Thunk.get, hb]
    have hinv : ∀ a : Option Nat,
        checkMark p.rows b (Limb.Trap.bind σ none) = checkMark p.rows b (Limb.Trap.bind σ a) :=
      fun a => checkMark_unused p.rows b _ _ 0 huz fun i hi => by
        cases i with | zero => contradiction | succ _ => rfl
    have hcongr : (groupLams p.rows m).all (fun (_, bs) =>
        bs.all (checkMark p.rows b (Limb.Trap.bind σ none))) =
      (groupLams p.rows m).all (fun (a, bs) =>
        bs.all (checkMark p.rows b (Limb.Trap.bind σ a))) := by
      apply List.all_congr rfl; rintro ⟨a, bs⟩; rw [hinv a]
    rw [hcongr, all_groupLams (P := fun a b' => checkMark p.rows b (Limb.Trap.bind σ a) b'),
      List.all_filter]; simp [bne]
  · simp only [↓reduceIte, save_eq]; funext m
    simp only [checkMark, p.lams_eq]
    have hcongr : (groupLams p.rows m).all (fun (a, bs) =>
        match bs with
        | [] => true
        | [b'] => (goB (Limb.Trap.bind σ a) false).read b'
        | _ => bs.all (goB (Limb.Trap.bind σ a) true).read) =
      (groupLams p.rows m).all (fun (a, bs) =>
        bs.all (checkMark p.rows b (Limb.Trap.bind σ a))) := by
      apply List.all_congr rfl; rintro ⟨a, bs⟩
      cases bs with
      | nil => rfl
      | cons b1 bs1 => cases bs1 with | nil => simp [hb] | cons _ _ => simp [hb]
    rw [hcongr, all_groupLams (P := fun a b' => checkMark p.rows b (Limb.Trap.bind σ a) b'),
      List.all_filter]; simp [bne]

theorem annotate_eq (p : Table) (t : Term) :
    (annotate p t).2 = freeDepth t ∧
    ∀ σ many, (evalCTerm p (annotate p t).1 σ many).read = checkMark p.rows t σ := by
  induction t with
  | var i => exact ⟨rfl, fun _ _ => rfl⟩
  | lam b ih =>
    rcases ih with ⟨hdb, hcb⟩; simp only [annotate, freeDepth]; refine ⟨by rw [hdb], ?_⟩
    intro σ many; split
    · rename_i hz
      have hfd : freeDepth (lam b) = 0 := by simp only [freeDepth, ← hdb]; exact eq_of_beq hz
      simp only [evalCTerm, Thunk.get]
      rw [evalLam_eq p hcb (fun _ => some 0) true, checkMark_closed p.rows (lam b) _ σ hfd]
    · simp only [evalCTerm]; exact evalLam_eq p hcb σ many
  | app f a il ir =>
    rcases il with ⟨hdf, hcf⟩; rcases ir with ⟨hda, hca⟩
    simp only [annotate, freeDepth]; refine ⟨by rw [hdf, hda], ?_⟩
    intro σ many; split
    · rename_i hz
      have hfd : freeDepth (app f a) = 0 := by simp only [freeDepth, ← hdf, ← hda]; exact eq_of_beq hz
      simp only [evalCTerm, Thunk.get]
      rw [evalApp_eq p hcf hca (fun _ => some 0) true, checkMark_closed p.rows (app f a) _ σ hfd]
    · simp only [evalCTerm]; exact evalApp_eq p hcf hca σ many

def closedReader (p : Table) (t : Term) (σ : Nat → Option Nat) (many : Bool) : Reader :=
  evalCTerm p (annotate p t).1 σ many

theorem closedReader_eq (p : Table) (t : Term) (σ : Nat → Option Nat) (many : Bool) :
    (closedReader p t σ many).read = checkMark p.rows t σ :=
  (annotate_eq p t).2 σ many

def accepts (p : Table) (t : Term) : Bool :=
  p.valid.val &&
    (fastOk (fastCheck p t [] 1 512) || (closedReader p t (fun _ => some 0) false).read 1)

theorem accepts_eq (p : Table) : accepts p = check p.rows := by
  funext t
  simp only [accepts, p.valid.property, closedReader_eq, safe, check]
  cases h : fastOk (fastCheck p t [] 1 512)
  · simp
  · have hm := fastCheck_sound p t [] 1 512 h; rw [envLookup_nil] at hm; simp [hm]

def verifyTable (n k : Nat) (p : Table) (paths : List Path) : Bool :=
  match decode n with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ => accepts p u

theorem verifyTable_eq (n k : Nat) (p : Table) (paths : List Path) :
    verifyTable n k p paths = verify n k (some p.rows) 1 paths := by
  unfold verifyTable verify; rw [accepts_eq]

theorem verified (h : verifyTable n k p paths = true) :
    ∃ t, decode n = some t ∧ ¬ HasNormalForm t :=
  Limb.Verify.verified ((verifyTable_eq n k p paths).symm.trans h)

#guard
  let omegaRows (m : Nat) : List Row :=
    [(1, some 0, 1), (0, none, 0), (0, some 1, 1), (0, some 1, m), (m, some m, 1)]
  let p := prepareTable (omegaRows 2)
  ([2, 4, 5, 11, 12, 10^30].all fun m => verifyTable 441 0 (prepareTable (omegaRows m)) []) &&
  verifyTable 441 0 p [[]] &&
  !verifyTable 441 0 p [[true]] &&
  !verifyTable 0 0 p [] &&
  !verifyTable 441 0 (prepareTable (omegaRows 2).tail) [] &&
  !verifyTable 441 0 (prepareTable ((0, some 0, 1) :: omegaRows 2)) []

end Batch

def openStream (path : String) : IO IO.FS.Stream :=
  if path == "-" then IO.getStdin
  else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk path .read

def audit (stream : IO.FS.Stream) (limit := 1000000) (expected := 0) : IO Unit := do
  let mut tables : Array Batch.Table := #[]
  let mut lower := 0
  let mut count := 0
  let mut normals := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [""] => continue
    | "T" :: data =>
      let some rs := parseRows data | throw (IO.userError s!"Invalid table line: {line}")
      tables := tables.push (Batch.prepareTable rs)
    | "C" :: id :: rounds :: table :: rest =>
      let some n := id.toNat? | throw (IO.userError line)
      let some k := rounds.toNat? | throw (IO.userError line)
      let some paths := rest.mapM parsePath | throw (IO.userError line)
      unless n ≥ lower && n < limit && k ≤ 64 do throw (IO.userError line)
      let ok ← if table.startsWith "-" then do
        let some p := (table.drop 1).toString.toNat? | throw (IO.userError line)
        unless p > 0 && p ≤ 64 do throw (IO.userError line)
        pure (verify n k none p paths)
      else do
        let some i := table.toNat? | throw (IO.userError line)
        let some rs := tables[i]? | throw (IO.userError line)
        pure (Batch.verifyTable n k rs paths)
      unless ok do throw (IO.userError s!"Certificate rejected: {line}")
      count := count + 1
      lower := n + 1
    | "N" :: id :: dest :: rest =>
      let some n := id.toNat? | throw (IO.userError line)
      let some paths := rest.mapM parsePath | throw (IO.userError line)
      unless n ≥ lower && n < limit do throw (IO.userError line)
      let target ← if dest == "-1" then pure none else do
        let some d := dest.toNat? | throw (IO.userError line)
        pure (some d)
      unless verifyNormal n target paths do throw (IO.userError s!"Certificate rejected: {line}")
      normals := normals + 1
      lower := n + 1
    | _ => throw (IO.userError s!"Malformed certificate line: {line}")
  if expected > 0 then
    unless count + normals == expected do
      throw (IO.userError s!"Unexpected count {count} + {normals} != {expected}")
  IO.println s!"Lean 4.36.0 verified: {count} non-normalizing + {normals} normalizing LIDs in [0, {limit})"

end Limb.Verify

def verifyMain (args : List String) : IO Unit := do
  match args with
  | [path] => Limb.Verify.audit (← Limb.Verify.openStream path)
  | [path, bound] =>
    let some limit := bound.toNat? | throw (IO.userError bound)
    Limb.Verify.audit (← Limb.Verify.openStream path) limit
  | [path, bound, total] =>
    let some limit := bound.toNat? | throw (IO.userError bound)
    let some expected := total.toNat? | throw (IO.userError total)
    Limb.Verify.audit (← Limb.Verify.openStream path) limit expected
  | _ => throw (IO.userError "Usage: limb_verify [certs] <cert-file|-> [limit [expected]]")
