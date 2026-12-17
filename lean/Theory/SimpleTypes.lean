import Trap
import Confluence
import Verify

/-!
Pure-beta Simply Typed Lambda Calculus (STLC) Strong Normalization via Kripke-Tait
reducibility candidates (`Red`), with two zero-`partial` decidable checkers:
1. `BT H <bits> <k>`: O(n) homogeneous tower checker (`T(0)=o, T(i+1)=T(i)→T(i)`),
   requiring zero type annotations (credit: rain-1 / Astra 6.3, PR #1).
2. `BT G <bits> <k> <pool> <binder_ids>`: Church-annotated general STLC checker
   over a DAG-shared type pool (`inferTy`).

Zero `sorry`, zero `partial`, zero warnings, standard Lean axioms only.
-/
namespace Limb.Theory.SimpleTypes
open Limb.Trap Limb.Trap.Term Limb.Verify

-- ============================================================================
-- 1. Simple Types, Typing Judgment, and Parallel Substitution
-- ============================================================================

inductive Ty where
  | base : Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

def pushTy (Γ : Nat → Ty) (A : Ty) : Nat → Ty
  | 0 => A
  | i + 1 => Γ i

inductive HasType : (Nat → Ty) → Term → Ty → Prop where
  | var : HasType Γ (var i) (Γ i)
  | lam : HasType (pushTy Γ A) b B → HasType Γ (lam b) (.arr A B)
  | app : HasType Γ f (.arr A B) → HasType Γ a A → HasType Γ (app f a) B

def shiftSub (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => lift 0 (σ i)

def consSub (u : Term) (σ : Nat → Term) : Nat → Term
  | 0 => u
  | i + 1 => σ i

def psub (σ : Nat → Term) : Term → Term
  | var i => σ i
  | lam b => lam (psub (shiftSub σ) b)
  | app f a => app (psub σ f) (psub σ a)

theorem shiftSub_var : shiftSub var = var := by
  funext i
  cases i with
  | zero => rfl
  | succ j => rfl

theorem psub_var (t : Term) : psub var t = t := by
  induction t with
  | var _ => rfl
  | lam b ih => simp only [psub, shiftSub_var, ih]
  | app f a ihf iha => simp only [psub, ihf, iha]

theorem lift_psub (k : Nat) (σ : Nat → Term) (t : Term) :
    lift k (psub σ t) = psub (fun i => lift k (σ i)) t := by
  induction t generalizing k σ with
  | var _ => rfl
  | lam b ih =>
    simp only [psub, lift]
    congr 1
    rw [ih (k + 1) (shiftSub σ)]
    congr 1
    funext i
    cases i with
    | zero =>
      simp only [shiftSub, lift, Nat.zero_lt_succ, ↓reduceIte]
    | succ j =>
      simp only [shiftSub]
      exact (lift_lift (σ j) (Nat.zero_le k)).symm
  | app f a ihf iha =>
    simp only [psub, lift, ihf, iha]

theorem subst_psub (k : Nat) (u : Term) (σ : Nat → Term) (t : Term) :
    subst k u (psub σ t) = psub (fun i => subst k u (σ i)) t := by
  induction t generalizing k u σ with
  | var _ => rfl
  | lam b ih =>
    simp only [psub, subst]
    congr 1
    rw [ih (k + 1) (lift 0 u) (shiftSub σ)]
    congr 1
    funext i
    cases i with
    | zero =>
      simp only [shiftSub, subst, Nat.zero_lt_succ, ↓reduceIte]
    | succ j =>
      simp only [shiftSub]
      exact (lift_sub_lo (σ j) u (Nat.zero_le k)).symm
  | app f a ihf iha =>
    simp only [psub, subst, ihf, iha]

theorem subst_psub_shift (u : Term) (σ : Nat → Term) (b : Term) :
    subst 0 u (psub (shiftSub σ) b) = psub (consSub u σ) b := by
  rw [subst_psub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ j => exact sub_lift (σ j) u 0

-- ============================================================================
-- 2. Strong Normalization and Kripke-Tait Reducibility Candidates (CR1–CR3)
-- ============================================================================

def SN (t : Term) : Prop := Acc (fun u v => Beta v u) t

theorem exists_beta_of_reducible {t : Term} (h : reducible t = true) : ∃ u, Beta t u := by
  induction t with
  | var _ => cases h
  | lam b ih =>
    obtain ⟨u, hb⟩ := ih h
    exact ⟨lam u, .body hb⟩
  | app f a ihf iha =>
    simp only [reducible, Bool.or_eq_true] at h
    rcases h with (hr | hf) | ha
    · cases f with
      | lam b => exact ⟨subst 0 a b, .root⟩
      | _ => cases hr
    · obtain ⟨u, hu⟩ := ihf hf
      exact ⟨app u a, .left hu⟩
    · obtain ⟨u, hu⟩ := iha ha
      exact ⟨app f u, .right hu⟩

theorem SN.hasNormalForm {t : Term} (h : SN t) : HasNormalForm t := by
  induction h with
  | intro x _ ih =>
    cases hr : reducible x with
    | false => exact ⟨x, .refl, irreducible hr⟩
    | true =>
      obtain ⟨u, hb⟩ := exists_beta_of_reducible hr
      obtain ⟨nf, st, norm⟩ := ih u hb
      exact ⟨nf, .next hb st, norm⟩

theorem beta_subst_left {k : Nat} {u b b' : Term} (h : Beta b b') :
    Beta (subst k u b) (subst k u b') := by
  induction h generalizing k u with
  | root =>
    simp only [subst]
    rw [sub_sub _ _ _ (Nat.zero_le k)]
    exact .root
  | body _ ih => exact .body (ih (k := k + 1) (u := lift 0 u))
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem SN.of_app_left {t a : Term} (h : SN (app t a)) : SN t := by
  suffices ∀ x, SN x → ∀ t a, x = app t a → SN t from this _ h t a rfl
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro t a heq
    subst heq
    exact Acc.intro t fun t' hb => ih (app t' a) (.left hb) t' a rfl

theorem SN.of_subst {k : Nat} {u b : Term} (h : SN (subst k u b)) : SN b := by
  suffices ∀ x, SN x → ∀ b, x = subst k u b → SN b from this _ h b rfl
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro b heq
    subst heq
    exact Acc.intro b fun b' hb => ih (subst k u b') (beta_subst_left hb) b' rfl

def Neutral : Term → Prop
  | lam _ => False
  | _ => True

def Red : Ty → Term → Prop
  | .base, t => SN t
  | .arr A B, t => ∀ u, Red A u → Red B (app t u)

theorem red_cr (A : Ty) :
    (∀ t, Red A t → SN t) ∧
    (∀ t u, Red A t → Beta t u → Red A u) ∧
    (∀ t, Neutral t → (∀ u, Beta t u → Red A u) → Red A t) := by
  induction A with
  | base =>
    refine ⟨fun _ h => h, fun _ _ h b => h.inv b, fun t _ h => Acc.intro t h⟩
  | arr A B ihA ihB =>
    obtain ⟨cr1A, cr2A, cr3A⟩ := ihA
    obtain ⟨cr1B, cr2B, cr3B⟩ := ihB
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hv : Red A (var 0) := cr3A (var 0) trivial fun _ hb => nomatch hb
      exact (cr1B (app t (var 0)) (ht (var 0) hv)).of_app_left
    · intro t t' ht hb u hu
      exact cr2B (app t u) (app t' u) (ht u hu) (.left hb)
    · intro t hneut ht u hu
      have hsnU : SN u := cr1A u hu
      induction hsnU with
      | intro u _ ihU =>
        refine cr3B (app t u) trivial fun w hw => ?_
        cases hw with
        | root => exact False.elim hneut
        | left hb => exact ht _ hb u hu
        | right hb => exact ihU _ hb (cr2A _ _ hu hb)

theorem cr1 {A t} (h : Red A t) : SN t := (red_cr A).1 t h
theorem cr2 {A t u} (h : Red A t) (b : Beta t u) : Red A u := (red_cr A).2.1 t u h b
theorem cr3 {A t} (hn : Neutral t) (h : ∀ u, Beta t u → Red A u) : Red A t := (red_cr A).2.2 t hn h

theorem red_var (A : Ty) (i : Nat) : Red A (var i) :=
  cr3 trivial fun _ hb => nomatch hb

theorem red_lam {A B : Ty} {b : Term} (h : ∀ u, Red A u → Red B (subst 0 u b)) :
    Red (.arr A B) (lam b) := by
  have hsnB : SN b := (cr1 (h (var 0) (red_var A 0))).of_subst
  suffices ∀ b, SN b → (∀ w, Red A w → Red B (subst 0 w b)) →
      ∀ u, SN u → Red A u → Red B (app (lam b) u) from
    fun u hu => this b hsnB h u (cr1 hu) hu
  intro b hb
  induction hb with
  | intro b _ ihB =>
    intro hsub u hu
    induction hu with
    | intro u _ ihU =>
      intro hru
      refine cr3 trivial fun w hw => ?_
      cases hw with
      | root => exact hsub u hru
      | left hlam =>
        cases hlam with
        | body hb' =>
          exact ihB _ hb' (fun v hv => cr2 (hsub v hv) (beta_subst_left hb')) u (cr1 hru) hru
      | right hu' =>
        exact ihU _ hu' (cr2 hru hu')

theorem fundamental {Γ : Nat → Ty} {t : Term} {A : Ty} (ht : HasType Γ t A)
    {σ : Nat → Term} (hσ : ∀ i, Red (Γ i) (σ i)) : Red A (psub σ t) := by
  induction ht generalizing σ with
  | var => exact hσ _
  | app _ _ ihf iha => exact ihf hσ _ (iha hσ)
  | @lam Γ' A' b' B' _ ih =>
    refine red_lam fun u hu => ?_
    rw [subst_psub_shift]
    refine ih fun i => ?_
    cases i with
    | zero => exact hu
    | succ j => exact hσ j

theorem HasType.sn {Γ : Nat → Ty} {t : Term} {A : Ty} (ht : HasType Γ t A) : SN t := by
  have h := cr1 (fundamental ht (fun i => red_var (Γ i) i))
  rwa [psub_var] at h

theorem HasType.hasNormalForm {Γ : Nat → Ty} {t : Term} {A : Ty} (ht : HasType Γ t A) :
    HasNormalForm t :=
  ht.sn.hasNormalForm

theorem HasType.of_iterDev {Γ : Nat → Ty} {t : Term} {A : Ty} (k : Nat)
    (ht : HasType Γ (iterDev k t) A) : HasNormalForm t := by
  obtain ⟨nf, st, norm⟩ := ht.hasNormalForm
  exact ⟨nf, (iterDevSteps k t).trans st, norm⟩

-- ============================================================================
-- 3. Decidable Checker 1: O(n) Homogeneous Tower (`BT H <bits> <k>`)
-- ============================================================================

/-- Homogeneous type tower `T(0) = o`, `T(i + 1) = T(i) → T(i)`. -/
def towerTy : Nat → Ty
  | 0 => .base
  | n + 1 => .arr (towerTy n) (towerTy n)

def maxLamDepth : Term → Nat
  | var _ => 0
  | lam b => 1 + maxLamDepth b
  | app f a => max (maxLamDepth f) (maxLamDepth a)

def checkHomog (env : List Nat) (lvl : Nat) : Term → Bool
  | var i =>
    match env[i]? with
    | some l => l == lvl
    | none => false
  | lam b =>
    match lvl with
    | 0 => false
    | l + 1 => checkHomog (l :: env) l b
  | app f a => checkHomog env (lvl + 1) f && checkHomog env lvl a

def envTowerTy (env : List Nat) : Nat → Ty :=
  fun i => match env[i]? with | some l => towerTy l | none => .base

theorem checkHomog_sound (env : List Nat) (lvl : Nat) (t : Term)
    (h : checkHomog env lvl t = true) : HasType (envTowerTy env) t (towerTy lvl) := by
  induction t generalizing env lvl with
  | var i =>
    simp only [checkHomog] at h
    cases hi : env[i]? with
    | none => simp [hi] at h
    | some l =>
      simp only [hi, beq_iff_eq] at h
      subst h
      have heq : envTowerTy env i = towerTy l := by simp [envTowerTy, hi]
      rw [← heq]
      exact .var
  | lam b ih =>
    cases lvl with
    | zero => cases h
    | succ l =>
      have hb := ih (l :: env) l h
      have heq : envTowerTy (l :: env) = pushTy (envTowerTy env) (towerTy l) := by
        funext i; cases i <;> rfl
      rw [heq] at hb
      exact .lam hb
  | app f a ihf iha =>
    simp only [checkHomog, Bool.and_eq_true] at h
    exact .app (ihf env (lvl + 1) h.1) (iha env lvl h.2)

-- ============================================================================
-- 4. Decidable Checker 2: General Annotated STLC (`BT G <bits> <k> <pool> <bids>`)
-- ============================================================================

def envListTy (env : List Ty) : Nat → Ty :=
  fun i => match env[i]? with | some A => A | none => .base

/-- Structural-recursion type inference checking preorder Church binder annotations. -/
def inferTy (pool : Array Ty) (env : List Ty) : Term → List Nat → Option (Ty × List Nat)
  | var i, ids =>
    match env[i]? with
    | some A => some (A, ids)
    | none => none
  | lam b, id :: rest =>
    match pool[id]? with
    | none => none
    | some argTy =>
      match inferTy pool (argTy :: env) b rest with
      | some (retTy, rem) => some (.arr argTy retTy, rem)
      | none => none
  | lam _, [] => none
  | app f a, ids =>
    match inferTy pool env f ids with
    | none => none
    | some (.arr dom cod, ids1) =>
      match inferTy pool env a ids1 with
      | some (aTy, ids2) => if dom == aTy then some (cod, ids2) else none
      | none => none
    | some (.base, _) => none

theorem inferTy_sound (pool : Array Ty) (env : List Ty) (t : Term) (ids rem : List Nat) (A : Ty)
    (h : inferTy pool env t ids = some (A, rem)) : HasType (envListTy env) t A := by
  induction t generalizing env ids rem A with
  | var i =>
    simp only [inferTy] at h
    cases hi : env[i]? with
    | none => simp [hi] at h
    | some B =>
      simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have heq : envListTy env i = B := by simp [envListTy, hi]
      rw [← heq]
      exact .var
  | lam b ih =>
    cases ids with
    | nil => cases h
    | cons id rest =>
      simp only [inferTy] at h
      cases hp : pool[id]? with
      | none => simp [hp] at h
      | some argTy =>
        simp only [hp] at h
        cases hb : inferTy pool (argTy :: env) b rest with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨retTy, rem'⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          have hty := ih (argTy :: env) rest rem' retTy hb
          have heq : envListTy (argTy :: env) = pushTy (envListTy env) argTy := by
            funext i; cases i <;> rfl
          rw [heq] at hty
          exact .lam hty
  | app f a ihf iha =>
    simp only [inferTy] at h
    cases hf : inferTy pool env f ids with
    | none => simp [hf] at h
    | some resF =>
      rcases resF with ⟨fTy, ids1⟩
      simp only [hf] at h
      cases fTy with
      | base => simp at h
      | arr dom cod =>
        simp only at h
        cases ha : inferTy pool env a ids1 with
        | none => simp [ha] at h
        | some resA =>
          rcases resA with ⟨aTy, ids2⟩
          simp only [ha] at h
          split at h
          · rename_i heq
            have hdom : dom = aTy := eq_of_beq heq
            subst hdom
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact .app (ihf env ids ids1 (.arr dom cod) hf) (iha env ids1 ids2 dom ha)
          · cases h

-- ============================================================================
-- 5. BLC Parser, Wire Format Decoders, and Exported Verifiers
-- ============================================================================

def countOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => countOnes cs (acc + 1)
  | '0' :: cs, acc => some (acc, cs)
  | _, _ => none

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

def parseBlc (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs 0
  guard rest.isEmpty
  return t

def parsePoolEntry (pool : Array Ty) (tok : String) : Option Ty :=
  if tok == "o" then some .base
  else match tok.splitOn ">" with
    | [ls, rs] => do
      let li ← ls.toNat?
      let ri ← rs.toNat?
      let l ← pool[li]?
      let r ← pool[ri]?
      return .arr l r
    | _ => none

def parsePool (s : String) : Option (Array Ty) :=
  if s == "-" then some #[]
  else (s.splitOn ",").foldlM (fun acc tok => do
    let ty ← parsePoolEntry acc tok
    return acc.push ty) #[]

def parseNatList (s : String) : Option (List Nat) :=
  if s == "-" then some []
  else (s.splitOn ",").mapM String.toNat?

/-- Term-level verifier reusable directly by `BlcVerify.lean`:
accepts `["H", k]` or `["G", k, pool, binder_ids]`. -/
def verifySimpleTypeTerm (t : Term) : List String → Bool
  | ["H", ks] =>
    match ks.toNat? with
    | some k =>
      if k ≤ 64 then
        let u := iterDev k t
        checkHomog [] (maxLamDepth u) u
      else false
    | none => false
  | ["G", ks, poolStr, idsStr] =>
    match ks.toNat?, parsePool poolStr, parseNatList idsStr with
    | some k, some pool, some ids =>
      if k ≤ 64 then
        match inferTy pool [] (iterDev k t) ids with
        | some (_, []) => true
        | _ => false
      else false
    | _, _, _ => false
  | _ => false

theorem verifySimpleTypeTerm_sound {t : Term} {spec : List String}
    (h : verifySimpleTypeTerm t spec = true) : HasNormalForm t := by
  cases spec with
  | nil => cases h
  | cons mode rest =>
    by_cases hH : mode = "H"
    · subst hH
      cases rest with
      | nil => cases h
      | cons ks tl =>
        cases tl with
        | cons _ _ => cases h
        | nil =>
          simp only [verifySimpleTypeTerm] at h
          cases hk : ks.toNat? with
          | none => simp [hk] at h
          | some k =>
            simp only [hk] at h
            split at h
            · exact HasType.of_iterDev k (checkHomog_sound [] (maxLamDepth (iterDev k t)) (iterDev k t) h)
            · cases h
    · by_cases hG : mode = "G"
      · subst hG
        cases rest with
        | nil => cases h
        | cons ks tl1 =>
          cases tl1 with
          | nil => cases h
          | cons poolStr tl2 =>
            cases tl2 with
            | nil => cases h
            | cons idsStr tl3 =>
              cases tl3 with
              | cons _ _ => cases h
              | nil =>
                simp only [verifySimpleTypeTerm] at h
                cases hk : ks.toNat? with
                | none => simp [hk] at h
                | some k =>
                  cases hp : parsePool poolStr with
                  | none => simp [hk, hp] at h
                  | some pool =>
                    cases hi : parseNatList idsStr with
                    | none => simp [hk, hp, hi] at h
                    | some ids =>
                      simp only [hk, hp, hi] at h
                      split at h
                      · cases hinf : inferTy pool [] (iterDev k t) ids with
                        | none => simp [hinf] at h
                        | some res =>
                          rcases res with ⟨A, rem⟩
                          cases rem with
                          | nil => exact HasType.of_iterDev k (inferTy_sound pool [] (iterDev k t) ids [] A hinf)
                          | cons _ _ => simp [hinf] at h
                      · cases h
      · cases rest <;> simp [verifySimpleTypeTerm, hH, hG] at h

/-- Extract `(bits, spec)` from either `["BT", mode, bits, ...]` or `[mode, bits, ...]`. -/
def splitBlcSimpleTypeArgs : List String → Option (String × List String)
  | "BT" :: mode :: bits :: rest => some (bits, mode :: rest)
  | mode :: bits :: rest =>
    if mode == "H" || mode == "G" then some (bits, mode :: rest) else none
  | _ => none

/-- Verify a `BT H <bits> <k>` or `BT G <bits> <k> <pool> <binder_ids>` line (with or without leading `"BT"`). -/
def verifyBlcSimpleTypeLine (args : List String) : Bool :=
  match splitBlcSimpleTypeArgs args with
  | some (bits, spec) =>
    match parseBlc bits with
    | some t => verifySimpleTypeTerm t spec
    | none => false
  | none => false

theorem verifyBlcSimpleTypeLine_sound {args : List String}
    (h : verifyBlcSimpleTypeLine args = true) :
    ∃ bits spec t, splitBlcSimpleTypeArgs args = some (bits, spec) ∧
      parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcSimpleTypeLine at h
  cases hs : splitBlcSimpleTypeArgs args with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨bits, spec⟩
    simp only [hs] at h
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t =>
      simp only [hp] at h
      exact ⟨bits, spec, t, rfl, hp, verifySimpleTypeTerm_sound h⟩

-- ============================================================================
-- 6. Golden Compile-Time Guards (43-bit STLC Pair + Negative Omega Guard)
-- ============================================================================

-- 43b STLC #1: (λx. x x x) (λf x. f (f (λz. f x z))) ->_dev L L L (homogeneous)
#guard verifyBlcSimpleTypeLine ["BT", "H", "0100010110101000000111001110000101111011010", "1"] = true
-- 43b STLC #2: (λx. x x) (λx. x (x (λf x. f (f (λz. x z))))) ->_dev^3 pure M tree (homogeneous)
#guard verifyBlcSimpleTypeLine ["BT", "H", "0100011010000110011000000111001110000111010", "3"] = true
-- General STLC checker (`BT G`) on K I = (λx y. x) (λz. z)
#guard verifyBlcSimpleTypeLine ["BT", "G", "0100001100010", "0", "o,0>0", "1,0,0"] = true
-- Negative guards rejecting Ω = (λx. x x) (λx. x x)
#guard verifyBlcSimpleTypeLine ["BT", "H", "010001101000011010", "0"] = false
#guard verifyBlcSimpleTypeLine ["BT", "H", "010001101000011010", "2"] = false
#guard verifyBlcSimpleTypeLine ["BT", "G", "010001101000011010", "0", "o,0>0", "1,1"] = false

end Limb.Theory.SimpleTypes
