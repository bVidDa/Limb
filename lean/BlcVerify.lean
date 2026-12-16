import Verify
import Routes
import Theory.Schemes
import Theory.Patterns
import Theory.Rates
import Theory.Unitaries
import Theory.Intersections
import Theory.IndSchemes
import Theory.CounterMarks
import Theory.IndexedMarks
import Theory.Towers2

/-!
Independent Lean 4 Binary Lambda Calculus (BLC) parser and certificate verifier.
Parses Tromp's prefix-free BLC bitstrings (`0`/`1` ASCII) directly into `Limb.Trap.Term`
(0-based De Bruijn indices, matching `limb-codec::blc` bit-for-bit) and proves soundness
of `B`, `BN`, `BH`, `BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, `BI`, `BInd`, and `BC` certificates
with zero LID ceiling.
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

/-- Verify a BLC β-normalization witness (`BN <bits> <nf_bits|-> [r<path> ...]`). -/
def verifyBlcNormal (bits : String) (target : Option String) (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ =>
      !(runMem (redD u)).val && match target with
      | none => true
      | some dest => decide (parseBlc dest = some u)

/-- Soundness of `verifyBlcNormal`: accepted `BN` lines prove β-normalization to `target`. -/
theorem blcNormalVerified {bits target paths}
    (h : verifyBlcNormal bits target paths = true) :
    ∃ t u, parseBlc bits = some t ∧ Steps t u ∧ Normal u ∧
      ∀ dest, target = some dest → parseBlc dest = some u := by
  unfold verifyBlcNormal at h
  cases e : parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w, Bool.and_eq_true, Bool.not_eq_true'] at h
      have er := (runMem (redD u)).property
      refine ⟨t, u, rfl, s, irreducible (er.symm.trans h.1), ?_⟩
      rintro dest rfl
      exact of_decide_eq_true h.2

/-- Verify a BLC head-descent (`BH`) or structural-recurrence (`BR`) route certificate. -/
def verifyBlcRoute (bits : String) (head : Bool) (k : Nat) (paths : List Path)
    (requiredPath : Path := []) (left : Path := []) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨u, p⟩ ← walk t (paths.take k)
    let b ← Limb.Routes.selectTerm u requiredPath
    let ⟨_, h⟩ ← Limb.Routes.needs b u
    let evidence ← Limb.Routes.certify b head (paths.drop k) left
    return ⟨⟨t, eq, backwards p (Limb.Routes.required h evidence.down)⟩⟩

theorem blcRouteVerified {bits head k paths requiredPath left}
    (h : (verifyBlcRoute bits head k paths requiredPath left).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcRoute bits head k paths requiredPath left with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC DAG pattern recurrence certificate (`BP`). -/
def verifyBlcPattern (bits : String) (db : Array Limb.Theory.Patterns.Rule)
    (head : Bool) (before stem cycle : List Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let a ← Limb.Theory.Patterns.walk db false (Limb.Theory.Patterns.init t) before
    let b ← Limb.Theory.Patterns.walk db head a.pat stem
    let c ← Limb.Theory.Patterns.walk db head b.pat cycle
    if heq : c.pat = b.pat then
      if pos : 0 < c.delta then
        return ⟨t, eq, by
          rintro ⟨v, r, f⟩
          obtain ⟨_, _, m⟩ := a.ok (Limb.Recurrence.size v)
            ⟨t, Limb.Theory.Patterns.fits _ _, v, r, f, rfl⟩
          obtain ⟨_, j⟩ := Limb.Theory.Patterns.start head m
          obtain ⟨_, _, y⟩ := b.ok _ j
          have z : Limb.Theory.Patterns.Move head b.pat b.pat c.delta :=
            Eq.mp (congrArg (fun q => Limb.Theory.Patterns.Move head b.pat q c.delta) heq) c.ok
          exact z.loop pos y⟩
      else none
    else none

theorem blcPatternVerified {bits db head before stem cycle}
    (h : (verifyBlcPattern bits db head before stem cycle).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcPattern bits db head before stem cycle with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC affine-rate wrapper divergence certificate (`BA`). -/
def verifyBlcRate (bits : String) (pre : List Path) (lams extra p a b : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then
          match hf : f with
          | lam body =>
            match hi : Limb.Theory.Rates.stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : Limb.Theory.Rates.evalSym 0 z =
                  some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
                  (noNormalForm Limb.Theory.Rates.safe
                    (Limb.Theory.Rates.stripExtra_holds he (by
                      have hF : ∀ Γ, Limb.Theory.Rates.holds Γ
                          (lam (Limb.Theory.Rates.iter (p + 1) (var 0) (lam z))) (1, 0) :=
                        fun Γ => Limb.Theory.Rates.finish p (fun r => a * r + b + 1)
                          (fun r => Limb.Theory.Rates.function
                            (Limb.Theory.Rates.evalSym_takes hsym r))
                      rw [← hfg, hf, Limb.Theory.Rates.stripIter_eq hi]
                      exact Limb.Theory.Rates.use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none

theorem blcRateVerified {bits pre lams extra p a b}
    (h : (verifyBlcRate bits pre lams extra p a b).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcRate bits pre lams extra p a b with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Prefix-notation scheme term parser using dynamic fuel `s.length + 1` (no 512-node cap). -/
def parseSchemeTerm (s : String) : Option Term := do
  let cs := s.toList
  let (t, []) ← Limb.Theory.Schemes.parseTermAux (cs.length + 1) cs | none
  return t

def parseSchemePhase (t paths pos b : String) : Option Limb.Theory.Schemes.Phase := do
  return ⟨← parseSchemeTerm t, ← Limb.Theory.Schemes.parseSteps paths,
    ← parsePath pos, ← parseSchemeTerm b⟩

def parseSchemeRest : List String → Option (List Limb.Theory.Schemes.Phase)
  | [] => some []
  | t :: paths :: pos :: b :: xs => do
    return (← parseSchemePhase t paths pos b) :: (← parseSchemeRest xs)
  | _ => none

/-- Verify a BLC parametric divergence scheme certificate (`BS`). -/
def verifyBlcScheme (bits : String) (head : Bool) (pre : List Path) (required left : Path)
    (w : Term) (m : Limb.Theory.Schemes.Phase) (rest : List Limb.Theory.Schemes.Phase) :
    Option (PLift ((∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t) ∧
      ∀ a, ¬ HasNormalForm (subst 0 a m.pattern))) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, p⟩ ← walk t pre
    let sel ← Limb.Theory.Schemes.focus false 0 v required
    guard (Limb.Theory.Schemes.inScope sel.depth w)
    guard (head || left.isEmpty)
    let ⟨b, s⟩ ← Limb.Theory.Schemes.spine sel.node left
    if heq : head = false → b = sel.node then
      if inst : b = subst 0 w m.pattern then
        let cycle ← Limb.Theory.Schemes.chain head m m.pattern rest
        return ⟨⟨⟨t, eq, backwards p
          (Limb.Theory.Schemes.reject cycle.down sel.raw s heq inst)⟩,
          Limb.Theory.Schemes.family cycle.down⟩⟩
      else none
    else none

theorem blcSchemeVerified {bits head pre required left w m rest}
    (h : (verifyBlcScheme bits head pre required left w m rest).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcScheme bits head pre required left w m rest with
  | none => rw [e] at h; contradiction
  | some res => exact res.down.1

/-- Verify a BLC unitary-rate infinite marking table certificate (`BU`). -/
def verifyBlcUnitary (bits : String) (pre : List Path) (lams extra : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | none => none
      | some w =>
        if hu : Limb.Theory.Unitaries.evalU [] w = some (0, 0) then
          return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
            (noNormalForm Limb.Theory.Unitaries.uSafe
              (Limb.Theory.Unitaries.uStripExtra he
                (Limb.Theory.Unitaries.evalU_sound hu initial (fun _ _ _ h => by simp at h)))))⟩
        else none

theorem blcUnitaryVerified {bits pre lams extra}
    (h : (verifyBlcUnitary bits pre lams extra).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcUnitary bits pre lams extra with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC generalized nested-λ affine-rate certificate (`BNR`). -/
def verifyBlcNestedRate (bits : String) (pre : List Path) (lams extra p a b : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then
          match hf : f with
          | lam body =>
            match hi : Limb.Theory.Rates.stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : Limb.Theory.Unitaries.evalNested 0 z =
                  some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
                  (noNormalForm Limb.Theory.Rates.safe
                    (Limb.Theory.Rates.stripExtra_holds he (by
                      have hF : ∀ Γ, Limb.Theory.Rates.holds Γ
                          (lam (Limb.Theory.Rates.iter (p + 1) (var 0) (lam z))) (1, 0) :=
                        fun Γ => Limb.Theory.Rates.finish p (fun r => a * r + b + 1) fun r =>
                          Limb.Theory.Rates.function fun s k => by
                            obtain ⟨v, mv, hv⟩ := Limb.Theory.Unitaries.evalNested_sound hsym
                              (push (push Γ (some (Limb.Theory.Rates.C (r + 1) 0)))
                                (some (Limb.Theory.Rates.C s k))) rfl rfl
                            have veq : v = Limb.Theory.Rates.takes (a * r + b + 1) s k := by
                              by_cases hk : a * r + (b + 1) ≤ k
                              · obtain ⟨_, e⟩ := hv.1 hk
                                rw [e, Limb.Theory.Rates.takes, ite_eq_left (by omega)]
                                simp [Nat.add_assoc]
                              · have hb := hv.2 (by omega)
                                rw [Limb.Theory.Rates.takes, ite_eq_right (by omega)]
                                exact Prod.ext hb.1 (Nat.eq_zero_of_le_zero hb.2)
                            exact veq ▸ mv
                      rw [← hfg, hf, Limb.Theory.Rates.stripIter_eq hi]
                      exact Limb.Theory.Rates.use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none

theorem blcNestedRateVerified {bits pre lams extra p a b}
    (h : (verifyBlcNestedRate bits pre lams extra p a b).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcNestedRate bits pre lams extra p a b with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC finite mark-intersection certificate (`BI`). -/
def verifyBlcInter (bits : String) (rs : List Limb.Theory.Intersections.Row)
    (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ => Limb.Theory.Intersections.check rs u

theorem blcInterVerified {bits rs paths}
    (h : verifyBlcInter bits rs paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcInter at h
  cases e : parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w] at h
      exact ⟨t, rfl, backwards s (Limb.Theory.Intersections.sound h)⟩

/-- Verify a BLC inductive parametric divergence scheme certificate (`BInd`). -/
def verifyBlcInd (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.IndSchemes.verifyIndTerm t args
    return ⟨t, e, h⟩

theorem blcIndVerified {bits args}
    (h : (verifyBlcInd bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcInd bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC counter-mark divergence certificate (`BC`). -/
def verifyBlcCounter (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.CounterMarks.verifyCounterTerm t args
    return ⟨t, e, h⟩

theorem blcCounterVerified {bits args}
    (h : (verifyBlcCounter bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcCounter bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC indexed-mark divergence certificate (`BIx`). -/
def verifyBlcIndexed (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.IndexedMarks.verifyIndexedTerm t args
    return ⟨t, e, h⟩

theorem blcIndexedVerified {bits args}
    (h : (verifyBlcIndexed bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcIndexed bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC Towers2 divergence certificate (`BT2`). -/
def verifyBlcTowers2 (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.Towers2.verifyTowers2Term t args
    return ⟨t, e, h⟩

theorem blcTowers2Verified {bits args}
    (h : (verifyBlcTowers2 bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcTowers2 bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

-- Golden compile-time kernel checks across all BLC tags (including > 43-bit terms).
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
  let wideBlc := "0000000000000000000000000000010001101000011010" -- 46-bit: λ^{14}. Ω
  let p18 := "000000000000000000000000000000000000" -- 18 outer lambdas (36 bits)
  let norm46 := p18 ++ "0100100010" -- 46-bit: λ^{18}. (λx. x) (λy. y)
  let nf40 := p18 ++ "0010"
  let rec46 := "0000000000000000000001000001110110000001110110" -- 46-bit: λ^{10}. (λx y. x x)^2
  let rate44 := "00000000000001000110000111010000110000111010" -- 44-bit: λ^6. (λx. x (λy. x y))^2
  let unitary41 := "01000110100001100001011100011001100111010" -- 41-bit: LID 154798569
  let nested40 := "0100011010000110000111000011100111000110" -- 40-bit: LID 31818537
  let interRows : List Limb.Theory.Intersections.Row :=
    [(1, [0], 1), (0, [], 0), (0, [1], 1), (0, [1], 2), (2, [2], 1)]
  let badInterRows : List Limb.Theory.Intersections.Row := [(0, [0], 1), (1, [0], 1)]
  let scheme48 := "010100000101110110011010000001011101100110100010" -- 48-bit: (λx y. x x (y y))^2 I
  let schemePhase : Option Limb.Theory.Schemes.Phase :=
    parseSchemePhase "aallaav1v1av0v0llaav1v1av0v0v0" "r0,r" "r" "av0v0"
  let schemeOk := match parseSchemeTerm "lv0", schemePhase with
    | some w, some ph =>
      (verifyBlcScheme scheme48 true [] [] [] w ph []).isSome &&
      (verifyBlcScheme norm46 true [] [] [] w ph []).isNone
    | _, _ => false
  -- B (table & periodic)
  verifyBlcTable omegaBlc 0 tbl [] &&
  verifyBlcTable wideBlc 0 tbl [] &&
  verifyBlc omegaBlc 0 none 1 [] &&
  !verifyBlcTable "0010" 0 tbl [] &&
  !verifyBlcTable "01000010010001101000011010" 0 tbl [] &&
  !verifyBlc "0010" 0 none 1 [] &&
  -- BN (normal)
  verifyBlcNormal norm46 (some nf40) [List.replicate 18 false] &&
  verifyBlcNormal norm46 none [List.replicate 18 false] &&
  !verifyBlcNormal norm46 (some norm46) [List.replicate 18 false] &&
  !verifyBlcNormal omegaBlc none [[]] &&
  -- BH (head route)
  (verifyBlcRoute wideBlc true 0 [[]] (List.replicate 14 false) []).isSome &&
  (verifyBlcRoute norm46 true 0 [[]] (List.replicate 18 false) []).isNone &&
  -- BR (recurrence route)
  (verifyBlcRoute rec46 false 0 [[]] (List.replicate 10 false) []).isSome &&
  (verifyBlcRoute norm46 false 0 [[]] (List.replicate 18 false) []).isNone &&
  -- BP (pattern recurrence)
  (verifyBlcPattern wideBlc #[] true (List.replicate 14 1) [] [0]).isSome &&
  (verifyBlcPattern norm46 #[] true (List.replicate 18 1) [] [0]).isNone &&
  -- BA (affine rate)
  (verifyBlcRate rate44 [] 6 0 0 1 0).isSome &&
  (verifyBlcRate norm46 [] 18 0 0 1 0).isNone &&
  -- BS (parametric scheme)
  schemeOk &&
  -- BU (unitary-rate infinite table)
  (verifyBlcUnitary unitary41 [[]] 0 0).isSome &&
  (verifyBlcUnitary norm46 [[]] 0 0).isNone &&
  -- BNR (nested-λ affine rate)
  (verifyBlcNestedRate nested40 [[]] 0 0 0 1 0).isSome &&
  (verifyBlcNestedRate norm46 [[]] 0 0 0 1 0).isNone &&
  -- BI (mark intersection table)
  verifyBlcInter omegaBlc interRows [] &&
  verifyBlcInter wideBlc interRows [] &&
  !verifyBlcInter "0010" interRows [] &&
  !verifyBlcInter omegaBlc badInterRows []

/-- Streaming auditor for `T`, `B`, `BN`, `BH`, `BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, and `BI`
certificate files. Enforces distinct BLC bitstrings across all verified term lines. -/
def auditBlc (stream : IO.FS.Stream) (expected := 0) : IO Unit := do
  let mut tables : Array Batch.Table := #[]
  let mut seen : Std.HashMap String Unit := {}
  let mut count := 0
  let mut normals := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let tokens := line.trimAscii.toString.splitOn " "
    match tokens with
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
    | "BN" :: bits :: target :: rest =>
      let some paths := rest.mapM parsePath | throw (IO.userError s!"Invalid paths: {line}")
      if seen.contains bits then
        throw (IO.userError s!"Duplicate BLC certificate: {bits}")
      let tgt := if target == "-" then none else some target
      unless verifyBlcNormal bits tgt paths do
        throw (IO.userError s!"BLC normal certificate rejected: {line}")
      seen := seen.insert bits ()
      count := count + 1
      normals := normals + 1
    | tag :: bits :: start :: rest =>
      if tag == "BH" || tag == "BR" then
        let head := tag == "BH"
        let some k := start.toNat? | throw (IO.userError s!"Invalid route prefix: {line}")
        let some (paths, sel, left) := Limb.Routes.parseProof k rest
          | throw (IO.userError s!"Invalid route proof: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        unless k < paths.length && (verifyBlcRoute bits head k paths sel left).isSome do
          throw (IO.userError s!"BLC route certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BP" then
        let a :: b :: c :: rules := rest | throw (IO.userError s!"Malformed BP line: {line}")
        let mode := start
        unless mode == "H" || mode == "R" do
          throw (IO.userError s!"Invalid BP mode: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        let mut db : Array Limb.Theory.Patterns.Rule := #[]
        for r in rules do
          let some [x, i, j] := Limb.Theory.Patterns.codes r
            | throw (IO.userError s!"Invalid BP rule: {line}")
          let some d := Limb.Theory.Patterns.rule db x i j
            | throw (IO.userError s!"Rejected BP rule: {line}")
          db := db.push d
        let some before := Limb.Theory.Patterns.codes a | throw (IO.userError line)
        let some stem := Limb.Theory.Patterns.codes b | throw (IO.userError line)
        let some cycle := Limb.Theory.Patterns.codes c | throw (IO.userError line)
        unless (verifyBlcPattern bits db (mode == "H") before stem cycle).isSome do
          throw (IO.userError s!"BLC pattern certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BA" then
        let [ls, es, ps, as, bs] := rest | throw (IO.userError s!"Malformed BA line: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        let some pre := Limb.Theory.Schemes.parseSteps start | throw (IO.userError line)
        let some lams := ls.toNat? | throw (IO.userError line)
        let some extra := es.toNat? | throw (IO.userError line)
        let some p := ps.toNat? | throw (IO.userError line)
        let some a := as.toNat? | throw (IO.userError line)
        let some b := bs.toNat? | throw (IO.userError line)
        unless (verifyBlcRate bits pre lams extra p a b).isSome do
          throw (IO.userError s!"BLC rate certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BS" then
        let kind := bits
        let blcBits := start
        let pre :: required :: left :: pat :: arg :: paths :: pos :: b :: xs := rest
          | throw (IO.userError s!"Malformed BS line: {line}")
        unless kind == "H" || kind == "R" do
          throw (IO.userError s!"Invalid BS mode: {line}")
        if seen.contains blcBits then
          throw (IO.userError s!"Duplicate BLC certificate: {blcBits}")
        let some preSteps := Limb.Theory.Schemes.parseSteps pre | throw (IO.userError line)
        let some reqPath := parsePath required | throw (IO.userError line)
        let some leftPath := parsePath left | throw (IO.userError line)
        let some w := parseSchemeTerm arg | throw (IO.userError line)
        let some ph := parseSchemePhase pat paths pos b | throw (IO.userError line)
        let some more := parseSchemeRest xs | throw (IO.userError line)
        unless (verifyBlcScheme blcBits (kind == "H") preSteps reqPath leftPath w ph more).isSome do
          throw (IO.userError s!"BLC scheme certificate rejected: {line}")
        seen := seen.insert blcBits ()
        count := count + 1
      else if tag == "BU" then
        let [ls, es] := rest | throw (IO.userError s!"Malformed BU line: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        let some pre := Limb.Theory.Schemes.parseSteps start | throw (IO.userError line)
        let some lams := ls.toNat? | throw (IO.userError line)
        let some extra := es.toNat? | throw (IO.userError line)
        unless (verifyBlcUnitary bits pre lams extra).isSome do
          throw (IO.userError s!"BLC unitary certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BNR" then
        let [ls, es, ps, as, bs] := rest | throw (IO.userError s!"Malformed BNR line: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        let some pre := Limb.Theory.Schemes.parseSteps start | throw (IO.userError line)
        let some lams := ls.toNat? | throw (IO.userError line)
        let some extra := es.toNat? | throw (IO.userError line)
        let some p := ps.toNat? | throw (IO.userError line)
        let some a := as.toNat? | throw (IO.userError line)
        let some b := bs.toNat? | throw (IO.userError line)
        unless (verifyBlcNestedRate bits pre lams extra p a b).isSome do
          throw (IO.userError s!"BLC nested-rate certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BI" then
        if rest.isEmpty then throw (IO.userError s!"Malformed BI line: {line}")
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        let some pre := Limb.Theory.Intersections.parseSteps start | throw (IO.userError line)
        let some rs := rest.mapM Limb.Theory.Intersections.parseRow | throw (IO.userError line)
        unless verifyBlcInter bits rs pre do
          throw (IO.userError s!"BLC intersection certificate rejected: {line}")
        seen := seen.insert bits ()
        count := count + 1
      else if tag == "BInd" then
        let kind := bits
        let blcBits := start
        if seen.contains blcBits then
          throw (IO.userError s!"Duplicate BLC certificate: {blcBits}")
        unless (verifyBlcInd blcBits (kind :: rest)).isSome do
          throw (IO.userError s!"BLC inductive-scheme certificate rejected: {line}")
        seen := seen.insert blcBits ()
        count := count + 1
      else if tag == "BC" then
        let kind := bits
        let blcBits := start
        if seen.contains blcBits then
          throw (IO.userError s!"Duplicate BLC certificate: {blcBits}")
        unless (verifyBlcCounter blcBits (kind :: rest)).isSome do
          throw (IO.userError s!"BLC counter-mark certificate rejected: {line}")
        seen := seen.insert blcBits ()
        count := count + 1
      else if tag == "BIx" then
        let kind := bits
        let blcBits := start
        if seen.contains blcBits then
          throw (IO.userError s!"Duplicate BLC certificate: {blcBits}")
        unless (verifyBlcIndexed blcBits (kind :: rest)).isSome do
          throw (IO.userError s!"BLC indexed-mark certificate rejected: {line}")
        seen := seen.insert blcBits ()
        count := count + 1
      else if tag == "BT2" then
        let kind := bits
        let blcBits := start
        if seen.contains blcBits then
          throw (IO.userError s!"Duplicate BLC certificate: {blcBits}")
        unless (verifyBlcTowers2 blcBits (kind :: rest)).isSome do
          throw (IO.userError s!"BLC Towers2 certificate rejected: {line}")
        seen := seen.insert blcBits ()
        count := count + 1
      else
        throw (IO.userError s!"Malformed BLC certificate line: {line}")
    | _ => throw (IO.userError s!"Malformed BLC certificate line: {line}")
  if expected > 0 then
    unless count == expected do
      throw (IO.userError s!"Unexpected BLC cert count {count} != {expected}")
  if normals == 0 then
    IO.println s!"Lean 4.37.0 verified: {count} non-normalizing BLC terms"
  else
    IO.println s!"Lean 4.37.0 verified: {count} BLC certificates ({normals} normal, {count - normals} divergent)"

end Limb.BlcVerify

/-- Standalone entry point for streaming BLC certificate auditing. -/
def blcMain (args : List String) : IO Unit := do
  match args with
  | [path] => Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path)
  | [path, total] =>
    let some expected := total.toNat? | throw (IO.userError total)
    Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path) expected
  | _ => throw (IO.userError "Usage: blc_verify <cert-file|-> [expected]")
