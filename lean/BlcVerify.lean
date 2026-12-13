import Verify

/-!
Independent Lean 4 Binary Lambda Calculus (BLC) parser and divergence certificate verifier.
Parses Tromp's prefix-free BLC bitstrings (`0`/`1` ASCII) directly into `Limb.Trap.Term`
(0-based De Bruijn indices, matching `limb-codec::blc` bit-for-bit) and proves soundness
of `B <bitstring> <k> <idx|-p> [r<path> ...]` certificates via `Limb.Trap.Safe` and
`Limb.Verify.Batch`.
-/
open Limb.Trap Limb.Trap.Term Limb.Verify
namespace Limb.BlcVerify

/-- Count leading `'1'` bits terminated by `'0'`, returning the 0-based De Bruijn index. -/
def countOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => countOnes cs (acc + 1)
  | '0' :: cs, acc => some (acc, cs)
  | _, _ => none

/-- Fuel-bounded recursive descent parser for BLC terms at binder depth `depth`. -/
def parseBlcAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do
    let (b, rest) ← parseBlcAux fuel cs (depth + 1)
    return (lam b, rest)
  | fuel + 1, '0' :: '1' :: cs, depth => do
    let (f, mid) ← parseBlcAux fuel cs depth
    let (a, rest) ← parseBlcAux fuel mid depth
    return (app f a, rest)
  | _ + 1, '1' :: cs, depth => do
    let (idx, rest) ← countOnes cs 0
    guard (idx < depth)
    return (var idx, rest)
  | _, _, _ => none

/-- Parse a closed BLC bitstring (`0`/`1`) into `Limb.Trap.Term` (exact consumption). -/
def parseBlc (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs 0
  guard rest.isEmpty
  return t

/-- Core BLC non-termination verifier: `k` complete developments, optional beta `paths`,
followed by either a safe marking table (`some rows`) or periodic development (`none`, `period`). -/
def verifyBlc (bits : String) (k : Nat) (rows : Option (List Row)) (period : Nat := 1)
    (paths : List Path := []) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ =>
      match rows with
      | some rs => check rs u
      | none => decide (0 < period) && reducible u && decide (iterDev period u = u)

/-- Soundness of `verifyBlc`: any accepted certificate proves the parsed BLC term has no β-NF. -/
theorem blcVerified {bits k rows period paths}
    (h : verifyBlc bits k rows period paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlc at h
  cases e : parseBlc bits with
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

/-- Fast indexed table verifier over `Limb.Verify.Batch.Table`. -/
def verifyBlcTable (bits : String) (k : Nat) (p : Batch.Table) (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ => Batch.accepts p u

theorem verifyBlcTable_eq (bits : String) (k : Nat) (p : Batch.Table) (paths : List Path) :
    verifyBlcTable bits k p paths = verifyBlc bits k (some p.rows) 1 paths := by
  unfold verifyBlcTable verifyBlc
  rw [Batch.accepts_eq]

/-- Soundness of `verifyBlcTable` via exact equivalence with `verifyBlc`. -/
theorem blcTableVerified {bits k p paths}
    (h : verifyBlcTable bits k p paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t :=
  blcVerified ((verifyBlcTable_eq bits k p paths).symm.trans h)

-- Golden compile-time kernel checks (matching `limb-codec::blc` bit-for-bit).
#guard parseBlc "0010" == some (lam (var 0))
#guard parseBlc "0000110" == some (lam (lam (var 1)))
#guard parseBlc "" == none
#guard parseBlc "10" == none
#guard parseBlc "00101" == none
#guard
  let omegaRows : List Row :=
    [(1, some 0, 1), (0, none, 0), (0, some 1, 1), (0, some 1, 2), (2, some 2, 1)]
  let tbl := Batch.prepareTable omegaRows
  let omegaBlc := "010001101000011010"
  -- 46-bit closed BLC term (> 43 bits): λ^{14}. Ω
  let wideBlc := "0000000000000000000000000000010001101000011010"
  verifyBlcTable omegaBlc 0 tbl [] &&
  verifyBlcTable wideBlc 0 tbl [] &&
  verifyBlc omegaBlc 0 none 1 [] &&
  !verifyBlcTable "0010" 0 tbl [] &&
  !verifyBlcTable "01000010010001101000011010" 0 tbl [] &&
  !verifyBlc "0010" 0 none 1 []

/-- Streaming auditor for `T <rules...>` and `B <bitstring> <k> <idx|-p> [r<path> ...]` files.
Enforces distinct BLC bitstrings across all `B` lines. -/
def auditBlc (stream : IO.FS.Stream) (expected := 0) : IO Unit := do
  let mut tables : Array Batch.Table := #[]
  let mut seen : Std.HashMap String Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [""] => continue
    | "T" :: data =>
      let some rs := parseRows data | throw (IO.userError s!"Invalid table line: {line}")
      tables := tables.push (Batch.prepareTable rs)
    | "B" :: bits :: rounds :: spec :: rest =>
      let some k := rounds.toNat? | throw (IO.userError s!"Invalid rounds: {line}")
      let some paths := rest.mapM parsePath | throw (IO.userError s!"Invalid paths: {line}")
      unless k ≤ 64 do throw (IO.userError s!"Rounds out of bounds: {line}")
      if seen.contains bits then
        throw (IO.userError s!"Duplicate BLC certificate: {bits}")
      let ok ← if spec.startsWith "-" then do
        let some p := (spec.drop 1).toString.toNat? | throw (IO.userError line)
        unless p > 0 && p ≤ 64 do throw (IO.userError line)
        pure (verifyBlc bits k none p paths)
      else do
        let some idx := spec.toNat? | throw (IO.userError line)
        let some tbl := tables[idx]? | throw (IO.userError line)
        pure (verifyBlcTable bits k tbl paths)
      unless ok do throw (IO.userError s!"BLC certificate rejected: {line}")
      seen := seen.insert bits ()
      count := count + 1
    | _ => throw (IO.userError s!"Malformed BLC certificate line: {line}")
  if expected > 0 then
    unless count == expected do
      throw (IO.userError s!"Unexpected BLC cert count {count} != {expected}")
  IO.println s!"Lean 4.36.0 verified: {count} non-normalizing BLC terms"

end Limb.BlcVerify

/-- Standalone entry point for streaming BLC divergence certificate auditing. -/
def blcMain (args : List String) : IO Unit := do
  match args with
  | [path] => Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path)
  | [path, total] =>
    let some expected := total.toNat? | throw (IO.userError total)
    Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path) expected
  | _ => throw (IO.userError "Usage: blc_verify <cert-file|-> [expected]")
