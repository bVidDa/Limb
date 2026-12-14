import Theory.Schemes

/-!
Soundness kernel and streaming verifier for DAG pattern recurrence certificates.

A pattern `P` represents all terms sharing a skeleton up to:
- `.dot` (`•`): any neutral term whose head is an outer free variable (`Outer d t`);
- `.hole` (`?`): any arbitrary term (unconstrained).

Stored free-variable levels (`level`) enable O(1) subtree reuse under lifting and
substitution whenever the target binder index does not appear. Every rule in the
certificate's DAG table establishes a universal reduction `Red p q` preserved under
arbitrary instantiation, and a cycle with positive `delta` proves `¬ HasNormalForm t`.
-/
namespace Limb.Theory.Patterns
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes

inductive P where
  | dot
  | hole
  | ref (i : Nat)
  | l (level : Nat) (b : P)
  | a (level : Nat) (f x : P)

def same (p q : P) : Decidable (p = q) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) p q fun _ =>
    match p, q with
    | .dot, .dot | .hole, .hole => isTrue rfl
    | .hole, .dot | .dot, .hole | .hole, .l .. | .hole, .a .. | .hole, .ref _
    | .ref _, .hole | .a .., .hole | .l .., .hole => isFalse (by simp)
    | .ref i, .ref j =>
      if h : i = j then isTrue (by rw [h]) else isFalse (by simp [h])
    | .l i x, .l j y =>
      if h : i = j then
        match same x y with
        | isTrue e => isTrue (by rw [h, e])
        | isFalse e => isFalse (by simp [e])
      else isFalse (by simp [h])
    | .a i x u, .a j y v =>
      if h : i = j then
        match same x y with
        | isFalse e => isFalse (by simp [e])
        | isTrue e =>
          match same u v with
          | isTrue g => isTrue (by rw [h, e, g])
          | isFalse g => isFalse (by simp [g])
      else isFalse (by simp [h])
    | .dot, .ref _ | .dot, .l .. | .dot, .a ..
    | .ref _, .dot | .ref _, .l .. | .ref _, .a ..
    | .l .., .dot | .l .., .ref _ | .l .., .a ..
    | .a .., .dot | .a .., .ref _ | .a .., .l .. => isFalse (by simp)

instance : DecidableEq P := same

def level : P → Nat
  | .dot | .hole => 0
  | .ref i => i + 1
  | .l k _ | .a k _ _ => k

def P.abs (b : P) : P := P.l (level b - 1) b
def P.ap (f a : P) : P := P.a (max (level f) (level a)) f a

@[simp] theorem abslevel (b : P) : level (.abs b) = level b - 1 := rfl
@[simp] theorem aplevel (f a : P) : level (.ap f a) = max (level f) (level a) := rfl

inductive Outer (d : Nat) : Term → Prop where
  | var : d ≤ i → Outer d (.var i)
  | ap : Outer d t → Outer d (.app t u)

theorem Outer.upward (h : Outer d t) (hk : k ≤ d) : Outer (d + 1) (lift k t) := by
  induction h with
  | var e =>
    simp only [lift]
    apply Outer.var
    split <;> omega
  | ap _ ih => exact .ap ih

theorem Outer.sub (h : Outer (d + 1) t) (hk : k ≤ d) (u : Term) :
    Outer d (subst k u t) := by
  induction h with
  | var e =>
    simp only [subst]
    split
    · omega
    split
    · omega
    exact .var (by omega)
  | ap _ ih => exact .ap ih

theorem Outer.weak (h : Outer (d + 1) t) : Outer d t := by
  induction h with
  | var e => exact .var (by omega)
  | ap _ ih => exact .ap ih

theorem Outer.neutral (h : Outer d t) : Neutral t := by
  induction h with
  | var => exact .var
  | ap _ ih => exact .ap ih

inductive Fit : Nat → P → Term → Prop where
  | hole : Fit d .hole t
  | dot : Outer d t → Fit d .dot t
  | ref : Fit d (.ref i) (.var i)
  | abs : Fit (d + 1) b t → Fit d (.abs b) (.lam t)
  | ap : Fit d f t → Fit d a u → Fit d (.ap f a) (.app t u)

def init : Term → P
  | var i => .ref i
  | lam b => .abs (init b)
  | app f a => .ap (init f) (init a)

theorem fits (t : Term) (d : Nat) : Fit d (init t) t := by
  induction t generalizing d with
  | var => exact .ref
  | lam _ ih => exact .abs (ih _)
  | app _ _ ih jh => exact .ap (ih _) (jh _)

def up (k : Nat) : P → P
  | .hole => .hole
  | .dot => .dot
  | .ref i => .ref (if i < k then i else i + 1)
  | .l n b => if n ≤ k then .l n b else .abs (up (k + 1) b)
  | .a n f a => if n ≤ k then .a n f a else .ap (up k f) (up k a)

theorem staticUp (h : Fit d p t) (hk : k ≤ d) (le : level p ≤ k) :
    Fit (d + 1) p (lift k t) := by
  induction h generalizing k with
  | hole => exact .hole
  | dot hi => exact .dot (hi.upward hk)
  | ref =>
    simp only [level] at le
    simp only [lift]
    split
    · exact .ref
    · omega
  | abs _ ih =>
    rw [abslevel] at le
    exact .abs (ih (Nat.succ_le_succ hk) (by omega))
  | ap _ _ ih jh =>
    rw [aplevel] at le
    exact .ap (ih hk (by omega)) (jh hk (by omega))

theorem Fit.upward (h : Fit d p t) (hk : k ≤ d) : Fit (d + 1) (up k p) (lift k t) := by
  induction h generalizing k with
  | hole => exact .hole
  | dot hi => exact .dot (hi.upward hk)
  | ref => exact .ref
  | abs h ih =>
    rw [P.abs, up]
    split
    · exact staticUp (.abs h) hk (by assumption)
    · exact .abs (ih (Nat.succ_le_succ hk))
  | ap l r ih jh =>
    rw [P.ap, up]
    split
    · exact staticUp (.ap l r) hk (by assumption)
    · exact .ap (ih hk) (jh hk)

def plug (k : Nat) (a : P) : P → P
  | .hole => .hole
  | .dot => .dot
  | .ref i => if i < k then .ref i else if i = k then a else .ref (i - 1)
  | .l n b => if n ≤ k then .l n b else .abs (plug (k + 1) (up 0 a) b)
  | .a n f x => if n ≤ k then .a n f x else .ap (plug k a f) (plug k a x)

theorem staticSub (h : Fit (d + 1) p t) (hk : k ≤ d) (le : level p ≤ k) (u : Term) :
    Fit d p (subst k u t) := by
  induction p generalizing d u k t with
  | hole => exact .hole
  | dot =>
    cases h with
    | dot hi => exact .dot (hi.sub hk _)
  | ref =>
    cases h
    simp only [level] at le
    simp only [subst]
    split
    · exact .ref
    · omega
  | l _ _ ih =>
    cases h with
    | abs e =>
      rw [level] at le
      exact .abs (ih e (Nat.succ_le_succ hk) (by omega) _)
  | a _ _ _ ih jh =>
    cases h with
    | ap e g =>
      rw [level] at le
      exact .ap (ih e hk (by omega) _) (jh g hk (by omega) _)

theorem inst (h : Fit (d + 1) p t) (ha : Fit d a u) (hk : k ≤ d) :
    Fit d (plug k a p) (subst k u t) := by
  induction p generalizing d a u k t with
  | hole => exact .hole
  | dot => exact staticSub h hk (Nat.zero_le _) _
  | ref =>
    cases h
    simp only [plug, subst]
    split
    · exact .ref
    split
    · exact ha
    exact .ref
  | l _ _ ih =>
    rw [plug]
    split
    · exact staticSub h hk (by assumption) _
    cases h with
    | abs e => exact .abs (ih e (ha.upward (Nat.zero_le _)) (Nat.succ_le_succ hk))
  | a _ _ _ ih jh =>
    rw [plug]
    split
    · exact staticSub h hk (by assumption) _
    cases h with
    | ap e g => exact .ap (ih e ha hk) (jh g ha hk)

def expose (k : Nat) : P → P
  | .hole => .hole
  | .dot => .dot
  | .ref i => if i = k then .dot else .ref i
  | .l n b => if n ≤ k then .l n b else .abs (expose (k + 1) b)
  | .a n f x => if n ≤ k then .a n f x else .ap (expose k f) (expose k x)

theorem weaken (h : Fit (d + 1) p t) : Fit d p t := by
  induction p generalizing d t with
  | hole => exact .hole
  | dot => cases h with | dot e => exact .dot e.weak
  | ref => cases h; exact .ref
  | l _ _ ih => cases h with | abs u => exact .abs (ih u)
  | a _ _ _ ih jh => cases h with | ap u v => exact .ap (ih u) (jh v)

theorem opening (h : Fit (d + 1) p t) : Fit d (expose d p) t := by
  induction p generalizing d t with
  | hole => exact .hole
  | dot => exact weaken h
  | ref =>
    cases h
    simp only [expose]
    split
    · exact .dot (.var (by omega))
    exact .ref
  | l _ _ ih =>
    rw [expose]
    split
    · exact weaken h
    cases h with | abs u => exact .abs (ih u)
  | a _ _ _ ih jh =>
    rw [expose]
    split
    · exact weaken h
    cases h with | ap u v => exact .ap (ih u) (jh v)

def neu : P → Bool
  | .hole => false
  | .dot | .ref _ => true
  | .l _ _ => false
  | .a _ f _ => neu f

theorem neutral (h : Fit d p t) (hn : neu p = true) : Neutral t := by
  induction h with
  | dot e => exact e.neutral
  | ref => exact .var
  | hole | abs => contradiction
  | ap _ _ ih _ => exact .ap (ih hn)

def Red (p q : P) : Prop := ∀ d t, Fit d p t → ∃ u, Steps t u ∧ Fit d q u

def outer : P → Bool
  | .dot => true
  | .a _ f _ => outer f
  | _ => false

theorem toOuter (h : Fit d p t) (e : outer p = true) : Outer d t := by
  induction h with
  | dot v => exact v
  | hole | ref | abs => contradiction
  | ap _ _ ih _ => exact .ap (ih e)

theorem Red.erase (h : Red p q) (e : outer q = true) : Red p .dot := by
  intro d t a
  obtain ⟨_, b, c⟩ := h d t a
  exact ⟨_, b, .dot (toOuter c e)⟩

theorem Red.id (p : P) : Red p p := fun _ _ h => ⟨_, .refl, h⟩

theorem Red.trans (h : Red p q) (e : Red q r) : Red p r := by
  intro d t a
  obtain ⟨_, b, c⟩ := h d t a
  obtain ⟨_, f, g⟩ := e _ _ c
  exact ⟨_, b.trans f, g⟩

theorem Red.root : Red (.a m (.l j b) a) (plug 0 a b) := by
  intro d t h
  cases h with
  | ap l r =>
    cases l with
    | abs e => exact ⟨_, .next .root .refl, inst e r (Nat.zero_le d)⟩

theorem bodySteps (h : Steps p q) : Steps (lam p) (lam q) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (.body e) ih

theorem pairSteps (h : Steps p q) (e : Steps a b) : Steps (app p a) (app q b) := by
  induction h with
  | refl =>
    induction e with
    | refl => exact .refl
    | next f _ ih => exact .next (.right f) ih
  | next f _ ih => exact .next (.left f) ih

theorem Red.abs (h : Red p q) : Red (.l m p) (.abs q) := by
  intro d t a
  cases a with
  | abs f =>
    obtain ⟨_, b, c⟩ := h _ _ f
    exact ⟨_, bodySteps b, .abs c⟩

theorem Red.ap (h : Red p q) (e : Red a b) : Red (.a m p a) (.ap q b) := by
  intro d t x
  cases x with
  | ap l r =>
    obtain ⟨_, f, g⟩ := h _ _ l
    obtain ⟨_, i, j⟩ := e _ _ r
    exact ⟨_, pairSteps f i, .ap g j⟩

def Measure (head : Bool) (t : Term) (n : Nat) : Prop :=
  if head then Limb.Height.Stops t n else ∃ v, Steps t v ∧ Normal v ∧ size v = n

def Cost (h : Bool) (p : P) (n : Nat) : Prop := ∃ t, Fit 0 p t ∧ Measure h t n

def Move (h : Bool) (p q : P) (s : Nat) : Prop :=
  ∀ n, Cost h p n → ∃ k, k + s ≤ n ∧ Cost h q k

theorem Move.join (a : Move h p q s) (b : Move h q r u) : Move h p r (s + u) := by
  intro n c
  obtain ⟨_, i, j⟩ := a n c
  obtain ⟨k, l, m⟩ := b _ j
  exact ⟨k, by omega, m⟩

theorem Move.loop (a : Move h p p s) (hs : 0 < s) : ¬ Cost h p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c
    obtain ⟨k, i, j⟩ := a n c
    exact ih k (by omega) j

theorem Red.move (a : Red p q) (h : Bool) : Move h p q 0 := by
  rintro n ⟨t, i, j⟩
  obtain ⟨u, b, c⟩ := a 0 t i
  cases h with
  | true =>
    obtain ⟨k, l, m⟩ := Limb.Height.Stops.mono j b
    exact ⟨k, l, u, c, m⟩
  | false =>
    obtain ⟨v, e, f, g⟩ := j
    obtain ⟨_, l, m⟩ := confluence b e
    obtain rfl := Limb.Recurrence.same m f
    exact ⟨n, Nat.le_refl _, u, c, v, l, f, g⟩

theorem stepHead : Move true (.a m (.l j b) a) (plug 0 a b) 1 := by
  rintro n ⟨_, i, j⟩
  cases i with
  | ap l r =>
    cases l with
    | abs e =>
      obtain ⟨k, m, g⟩ := Limb.Height.Stops.tail j .root
      exact ⟨k, m, _, inst e r (Nat.zero_le _), g⟩

theorem projectLeft : Move true (.a m p q) p 0 := by
  rintro n ⟨_, i, j⟩
  cases i with
  | ap l _ =>
    obtain ⟨k, m, g⟩ := Limb.Height.project j rfl
    exact ⟨k, m, _, l, g⟩

theorem required (a : ∀ t, Fit 0 p t → ∃ u, Fit 0 q u ∧ Needs u 1 t) :
    Move false p q 1 := by
  rintro n ⟨t, i, v, j, f, rfl⟩
  obtain ⟨u, b, c⟩ := a t i
  obtain ⟨w, r, s, le⟩ := Limb.Recurrence.project c j f
  exact ⟨_, le, u, b, w, r, s, rfl⟩

theorem under : Move false (.l m b) (expose 0 b) 1 := by
  apply required
  intro t i
  cases i with
  | abs e => exact ⟨_, opening e, .under .here⟩

theorem funPart (hn : neu p = true) : Move false (.a m p q) p 1 := by
  apply required
  intro t i
  cases i with
  | ap l _ => exact ⟨_, l, .funPart (neutral l hn) .here⟩

theorem argPart (hn : neu p = true) : Move false (.a m p q) q 1 := by
  apply required
  intro t i
  cases i with
  | ap l r => exact ⟨_, r, .arg (neutral l hn) .here⟩

structure Rule where
  src : P
  dst : P
  ok : Red src dst

def rule (db : Array Rule) (op i j : Nat) : Option Rule := do
  match op with
  | 0 => return ⟨.dot, .dot, .id _⟩
  | 1 => return ⟨.ref i, .ref i, .id _⟩
  | 2 =>
    let a ← db[i]?
    return ⟨.abs a.src, _, a.ok.abs⟩
  | 3 =>
    let a ← db[i]?
    let b ← db[j]?
    return ⟨.ap a.src b.src, _, a.ok.ap b.ok⟩
  | 4 =>
    let ⟨p, q, a⟩ ← db[i]?
    let ⟨r, s, b⟩ ← db[j]?
    if eq : q = r then
      return ⟨p, s, a.trans (eq.symm ▸ b)⟩
    else none
  | 5 =>
    let ⟨p, .a _ (.l _ _) _, h⟩ ← db[i]? | none
    return ⟨p, _, h.trans .root⟩
  | 6 =>
    let a ← db[i]?
    if eq : outer a.dst then return ⟨_, _, a.ok.erase eq⟩
    else none
  | 7 => return ⟨.hole, .hole, .id _⟩
  | 8 =>
    let a ← db[i]?
    return ⟨a.src, .hole, fun _ _ _ => ⟨_, .refl, .hole⟩⟩
  | _ => none

structure Dest (h : Bool) (p : P) where
  pat : P
  delta : Nat
  ok : Move h p pat delta

def hop (db : Array Rule) (h : Bool) (p : P) (op : Nat) : Option (Dest h p) :=
  match op, h, p with
  | 0, true, .a _ (.l _ _) _ => some ⟨_, _, stepHead⟩
  | 0, false, .a _ (.l _ _) _ => some ⟨_, _, Red.root.move false⟩
  | 1, false, .l _ _ => some ⟨_, _, under⟩
  | 2, false, .a _ f _ => if hn : neu f then some ⟨_, _, funPart hn⟩ else none
  | 3, false, .a _ f _ => if hn : neu f then some ⟨_, _, argPart hn⟩ else none
  | 4, true, .a _ _ _ => some ⟨_, _, projectLeft⟩
  | i + 5, h, p => do
    let ⟨q, r, a⟩ ← db[i]?
    if eq : p = q then return ⟨r, 0, (show Red p r from eq.symm ▸ a).move h⟩
    else none
  | _, _, _ => none

def walk (db : Array Rule) (h : Bool) (p : P) : List Nat → Option (Dest h p)
  | [] => some ⟨p, 0, fun n c => ⟨n, Nat.le_refl n, c⟩⟩
  | op :: xs => do
    let a ← hop db h p op
    let b ← walk db h a.pat xs
    return ⟨_, _, a.ok.join b.ok⟩

theorem start (h : Bool) (x : Cost false p n) : ∃ k, Cost h p k := by
  cases h with
  | false => exact ⟨_, x⟩
  | true =>
    obtain ⟨t, a, v, b, c, _⟩ := x
    obtain ⟨k, z⟩ := Limb.Height.standard (t := t) ⟨v, b, c⟩
    exact ⟨k, t, a, z⟩

def verified (n : Nat) (db : Array Rule) (head : Bool) (before stem cycle : List Nat) :
    Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let a ← walk db false (init t) before
    let b ← walk db head a.pat stem
    let c ← walk db head b.pat cycle
    if eq : c.pat = b.pat then
      if pos : 0 < c.delta then
        return ⟨t, dec, by
          rintro ⟨v, r, f⟩
          obtain ⟨_, _, m⟩ := a.ok (size v) ⟨t, fits _ _, v, r, f, rfl⟩
          obtain ⟨_, j⟩ := start head m
          obtain ⟨_, _, y⟩ := b.ok _ j
          have z : Move head b.pat b.pat c.delta := by
            exact Eq.mp (congrArg (fun q => Move head b.pat q c.delta) eq) c.ok
          exact z.loop pos y⟩
      else none
    else none

def codes (s : String) : Option (List Nat) :=
  if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?

def checkLine (line : String) :
    Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  let ns :: mode :: a :: b :: c :: rules := line.trimAscii.toString.splitOn " " | none
  let n ← ns.toNat?
  guard (mode == "H" || mode == "R")
  let mut db := #[]
  for r in rules do
    let [x, i, j] ← codes r | none
    let d ← rule db x i j
    db := db.push d
  let z ← verified n db (mode == "H") (← codes a) (← codes b) (← codes c)
  return ⟨n, z.down⟩

-- Soundness checks: Omega head loop accepted, normalizing 0 & 21185 rejected.
#guard (checkLine "441 H - - 0").isSome
#guard (checkLine "0 H - - 0").isNone
#guard (checkLine "21185 H - - 0").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Pattern rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate pattern LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Pattern count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do
    throw (IO.userError s!"Expected {expected} patterns, read {count}")
  IO.println s!"Verified {count} pattern recurrences"

end Limb.Theory.Patterns
