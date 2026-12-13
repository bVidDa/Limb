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

@[noinline] def remember (f : Nat → Bool) : Reader :=
  let a := Thunk.mk fun _ => f 0
  let b := Thunk.mk fun _ => f 1
  let c := Thunk.mk fun _ => f 2
  let d := Thunk.mk fun _ => f 3
  let e := Thunk.mk fun _ => f 4
  let tail := Thunk.mk fun _ => Limb.Trap.memo f
  .query fun i => match i with
    | 0 => a.get
    | 1 => b.get
    | 2 => c.get
    | 3 => d.get
    | 4 => e.get
    | n + 5 => fetch f tail.get (n + 5)

theorem remember_eq (f : Nat → Bool) : (remember f).read = f := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n + 5 => exact congrFun (memo_eq f) (n + 5)

def safe (rows : List Row) : Bool :=
  rows.contains (1, some 0, 1) &&
  rows.all (fun (f, a, b) => f != 0 || b == 0 || a == some 1)

def index (rows : List Row) (key : Row → Nat) (m : Nat) :=
  rows.filter (fun row => key row == m)

@[noinline] def indexed (rows : List Row) (key : Row → Nat) :
    Exact (index rows key) :=
  let slots := ((List.range 12).map (index rows key)).toArray
  ⟨fun i => match slots[i]? with
    | some rs => rs
    | none => index rows key i, by
    funext i
    simp only [slots, List.getElem?_toArray, List.getElem?_map]
    by_cases h : i < 12
    · rw [List.getElem?_range h]
      rfl
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
      rfl⟩

structure Table where
  rows : List Row
  valid : Exact (safe rows)
  apps : Exact (index rows (·.2.2))
  lams : Exact (index rows (·.1))

def prepareTable (rows : List Row) : Table :=
  ⟨rows, ⟨safe rows, rfl⟩, indexed rows (·.2.2), indexed rows (·.1)⟩

def save (many : Bool) (f : Nat → Bool) : Reader :=
  if many then remember f else .query f

theorem save_eq (many : Bool) (f : Nat → Bool) : (save many f).read = f := by
  cases many
  · rfl
  · exact remember_eq f

def reader (p : Table) (t : Term) (σ : Nat → Option Nat) (many : Bool) : Reader :=
  match t with
  | var i => .variableMark (σ i)
  | app F A =>
    let l := Thunk.mk fun _ => reader p F σ true
    let r := Thunk.mk fun _ => reader p A σ true
    save many fun m =>
      (p.apps.val m).any fun (f, a, _) =>
        l.get.read f &&
          match a with
          | none => true
          | some j => r.get.read j
  | lam M =>
    save many fun m => m != 0 && (p.lams.val m).all fun (_, a, b) =>
      (reader p M (Limb.Trap.bind σ a) false).read b

theorem reader_eq (p : Table) (t : Term) (σ : Nat → Option Nat) (many : Bool) :
    (reader p t σ many).read = checkMark p.rows t σ := by
  induction t generalizing σ many with
  | var i => funext m; rfl
  | app f a l r =>
    rw [reader, save_eq]
    funext m
    simp only [checkMark, memo_eq, Thunk.get, l, r, p.apps.property, index,
      List.any_filter, Bool.and_assoc]
    rfl
  | lam b ih =>
    rw [reader, save_eq]
    funext m
    simp only [checkMark, ih, p.lams.property, index, List.all_filter, bne]

def accepts (p : Table) (t : Term) : Bool :=
  p.valid.val && (reader p t (fun _ => some 0) false).read 1

theorem accepts_eq (p : Table) : accepts p = check p.rows := by
  funext t
  simp only [accepts, p.valid.property, reader_eq, safe, check]

def verifyTable (n k : Nat) (p : Table) (paths : List Path) : Bool :=
  match decode n with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ => accepts p u

theorem verifyTable_eq (n k : Nat) (p : Table) (paths : List Path) :
    verifyTable n k p paths = verify n k (some p.rows) 1 paths := by
  unfold verifyTable verify
  rw [accepts_eq]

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
