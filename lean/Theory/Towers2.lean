import Theory.IndexedMarks
/-!
Wave 3 Towers2 Safe Marking Theories (`Tag M`, `Tag F`, `Tag C`):
- Part 1 (`Tag M`): `MaxDrop` tropical affine safe marking (`MaxDropRule p q`, `PreMD`, `evalMD`, `verifyM`).
- Part 2 (`Tag F`): Unified `Flip-GR2` 5-constructor mark algebra (`FMark`, `FlipRule`, `PreF`, `evalF`, `verifyF`).
- Part 3 (`Tag C`): `CFMark` / `CompFlip-GR2` 6-constructor mark algebra (`CFMark`, `cfDrop`, `cfDrop_add`, `CFRule`, `PreCF`, `evalCF`, `verifyC`).
- Unified `verifyTowers2Term`, `checkLine`, `verifyBlcTowers2Line`, strict `audit`, and `#guard` tests.
Zero `sorry`, zero warnings, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.Towers2
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
open Limb.Theory.Rates (C C_pos C_inj stripLams stripLams_bad stripExtra)
open Limb.Theory.CounterMarks (RLin)
open Limb.Theory.IndexedMarks (SafeB PreSafeB MarkedB noNormalFormB subConst)
def firstSome {α β} (f : α → Option β) : List α → Option β
  | [] => none | x :: xs => match f x with | some y => some y | none => firstSome f xs
theorem firstSome_mem {α β} {f : α → Option β} {xs : List α} {b : β} (h : firstSome f xs = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with | nil => cases h | cons x xs ih =>
    simp only [firstSome] at h; cases hx : f x with
    | some y => simp [hx] at h; subst h; exact ⟨x, List.mem_cons_self .., hx⟩
    | none => simp [hx] at h; obtain ⟨a, hm, hf⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ hm, hf⟩

-- ============================================================================
-- Part 1 (`Tag M`): `MaxDrop` Tropical Affine Safe Marking
-- ============================================================================
inductive MaxDropRule (p q : Nat) : Rule where
  | base : MaxDropRule p q 1 (some 0) 1
  | absorb : MaxDropRule p q 1 none 1
  | step (n m : Nat) : MaxDropRule p q (n + 2) (some (m + 1)) (max ((n + 1) - p) (m - q) + 1)
def PreMD (m1 m2 : Nat) : Prop := m1 = m2 ∨ (1 ≤ m1 ∧ m1 ≤ m2)
theorem safeB_MD (p q : Nat) : SafeB (MaxDropRule p q) (· = 1) where
  no_zero := by decide
  zero := by intro _ _ h; cases h
  step_bad := fun _ hb => by subst hb; exact ⟨some 0, 1, .base, (fun _ hx => Option.some.inj hx.symm), rfl⟩
theorem preSafeB_MD (p q : Nat) : PreSafeB (MaxDropRule p q) PreMD (· = 1) where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, _⟩ <;> omega
  zero_r _ h := by rcases h with rfl | ⟨_, _⟩ <;> omega
  bad_down _ _ h hb := by subst hb; rcases h with rfl | ⟨_, _⟩ <;> omega
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨h1, hle⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · cases m1 with
      | zero => omega
      | succ m1' => cases m1' with
        | zero =>
          have hb1 : 1 ≤ b := by cases hr <;> omega
          exact ⟨none, 1, .absorb, (fun _ hx => by cases hx), Or.inr ⟨by omega, hb1⟩⟩
        | succ n1 =>
          cases hr with
          | base | absorb => omega
          | step n2 m => exact ⟨some (m + 1), max ((n1 + 1) - p) (m - q) + 1, .step n1 m, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inr ⟨by omega, by omega⟩⟩
abbrev MDM (p q : Nat) := MarkedB (MaxDropRule p q) PreMD
theorem mdWeaken {p q Γ1 Γ2 t m} (h : MDM p q Γ1 t m) (hs : ∀ i x, Γ1 i x → Γ2 i x) : MDM p q Γ2 t m := by
  induction h generalizing Γ2 with
  | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
  | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
  | sub _ hp ih => exact .sub (ih hs) hp
inductive MDAtom where | c (n : Nat) | v (id add sub : Nat) deriving DecidableEq
def MDAtom.eval (ρ : Nat → Nat) : MDAtom → Nat | .c n => n | .v id a s => (ρ id + a) - s
def MDAtom.subC (d : Nat) : MDAtom → MDAtom | .c n => .c (n - d) | .v id a s => .v id a (s + d)
def MDAtom.addC (d : Nat) : MDAtom → MDAtom | .c n => .c (n + d) | .v id a s => .v id (a + d) s
def MDAtom.pos : MDAtom → Bool | .c n => decide (1 ≤ n) | .v _ a s => decide (s < a)
def MDAtom.le : MDAtom → MDAtom → Bool
  | .c 0, _ => true | .c n, .c m => decide (n ≤ m)
  | .v i a1 s1, .v j a2 s2 => i == j && decide (a1 + s2 ≤ a2 + s1) | _, _ => false
def MDAtom.hasVar (vid : Nat) : MDAtom → Bool | .c _ => false | .v id _ _ => id == vid
def MDAtom.lt (lim : Nat) : MDAtom → Prop | .c _ => True | .v id _ _ => id < lim
def mdMax (ρ : Nat → Nat) : List MDAtom → Nat | [] => 0 | a :: as => max (a.eval ρ) (mdMax ρ as)
theorem mdMax_append (ρ xs ys) : mdMax ρ (xs ++ ys) = max (mdMax ρ xs) (mdMax ρ ys) := by
  induction xs with | nil => simp [mdMax] | cons x _ ih => simp only [List.cons_append, mdMax, ih]; omega
theorem mdMax_subC (ρ d xs) : mdMax ρ (xs.map (.subC d)) = mdMax ρ xs - d := by
  induction xs with | nil => simp [mdMax] | cons x _ ih =>
    simp only [List.map_cons, mdMax, ih]; have : (x.subC d).eval ρ = x.eval ρ - d := by cases x <;> simp [MDAtom.subC, MDAtom.eval]; omega
    rw [this]; omega
theorem mdMax_pos {xs} (h : xs.any MDAtom.pos = true) (ρ) : 1 ≤ mdMax ρ xs := by
  induction xs with | nil => cases h | cons x _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h; simp only [mdMax]
    rcases h with hx | hxs
    · cases x <;> simp [MDAtom.pos, MDAtom.eval] at hx ⊢ <;> omega
    · have := ih hxs; omega
theorem mdMax_zero {xs} (h : xs.all (· == .c 0) = true) (ρ) : mdMax ρ xs = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h; rw [mdMax, h.1, ih h.2]; rfl
theorem mdMax_agree (ρ1 ρ2 : Nat → Nat) {xs : List MDAtom} {lim : Nat} (hlt : ∀ a ∈ xs, a.lt lim) (hag : ∀ i, i < lim → ρ1 i = ρ2 i) : mdMax ρ1 xs = mdMax ρ2 xs := by
  induction xs with | nil => rfl | cons a as ih =>
    simp only [mdMax]; have ha : a.eval ρ1 = a.eval ρ2 := by cases a with | c _ => rfl | v id _ _ => simp [MDAtom.eval, hag id (hlt _ (List.mem_cons_self ..))]
    rw [ha, ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)]
theorem MDAtom.le_sound {a b : MDAtom} (h : a.le b = true) (ρ) : a.eval ρ ≤ b.eval ρ := by
  cases a with
  | c n => cases n with | zero => simp [eval] | succ _ => cases b with | c _ => simp [le, eval] at h ⊢; exact h | v _ _ _ => simp [le] at h
  | v i a1 s1 => cases b with | c _ => simp [le] at h | v j a2 s2 => simp [le, eval] at h ⊢; obtain ⟨rfl, _⟩ := h; omega
def evalMD (p q : Nat) : Nat → List (Option (List MDAtom)) → Term → Nat → Option (List MDAtom)
  | 0, _, _, _ => none
  | fuel + 1, env, t, nvid => match t with
    | var i => match env[i]? with | some (some xs) => some xs | _ => none
    | app f a => match evalMD p q fuel env f nvid with
      | none => none
      | some xs => if xs.all (· == .c 0) then some [.c 0] else match evalMD p q fuel env a nvid with
        | none => none | some ys => some (xs.map (.subC p) ++ ys.map (.subC q))
    | lam body =>
      let z0 : Bool := match evalMD p q fuel (none :: env) body nvid with | some xs => xs.all (· == .c 0) | none => false
      if z0 then some [.c 0]
      else match evalMD p q fuel (some [.v nvid 0 0] :: env) body (nvid + 1) with
        | none => none
        | some res =>
          let (vs, rest) := res.partition (MDAtom.hasVar nvid)
          if vs.all (fun a => a.le (.v nvid 0 q)) then
            let lifted := rest.map (MDAtom.addC p)
            some (if lifted.any MDAtom.pos then lifted else .c 1 :: lifted)
          else none
theorem evalMD_sound {p q} : ∀ fuel env t nvid xs, evalMD p q fuel env t nvid = some xs →
    (∀ (i : Nat) (ys : List MDAtom), env[i]? = some (some ys) → ∀ a ∈ ys, MDAtom.lt nvid a) →
    (∀ a ∈ xs, MDAtom.lt nvid a) ∧ ∀ ρ Γ, (∀ (i : Nat) (ys : List MDAtom), env[i]? = some (some ys) → Γ i (mdMax ρ ys + 1)) → MDM p q Γ t (mdMax ρ xs + 1) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; cases h | succ fuel ih =>
  intro env t nvid xs h henvLt; cases t with
  | var i =>
    simp only [evalMD] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some ys =>
      simp only [hi] at h; cases Option.some.inj h; exact ⟨henvLt i xs hi, fun ρ Γ hΓ => .ref (hΓ i xs hi)⟩
  | app f a =>
    simp only [evalMD] at h; cases hf : evalMD p q fuel env f nvid with | none => simp [hf] at h | some fxs =>
      obtain ⟨hfLt, hfm⟩ := ih env f nvid fxs hf henvLt; simp only [hf] at h; split at h
      · rename_i hz; cases Option.some.inj h; refine ⟨fun x hx => by simp at hx; subst hx; trivial, fun ρ Γ hΓ => ?_⟩
        have mf := hfm ρ Γ hΓ; rw [mdMax_zero hz ρ] at mf; exact .ap mf .absorb (fun _ hm => by cases hm)
      · cases ha : evalMD p q fuel env a nvid with | none => simp [ha] at h | some ays =>
          obtain ⟨haLt, ham⟩ := ih env a nvid ays ha henvLt; simp only [ha] at h; cases Option.some.inj h
          refine ⟨fun x hx => ?_, fun ρ Γ hΓ => ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1; cases z with | c _ => trivial | v id a s => exact hfLt (.v id a s) hz
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h2; cases z with | c _ => trivial | v id a s => exact haLt (.v id a s) hz
          · have mf := hfm ρ Γ hΓ; have ma := ham ρ Γ hΓ; rw [mdMax_append, mdMax_subC, mdMax_subC]
            cases hfv : mdMax ρ fxs with
            | zero => rw [hfv] at mf; exact .sub (.ap mf .absorb (fun _ hm => by cases hm)) (Or.inr ⟨by omega, by omega⟩)
            | succ n => rw [hfv] at mf; exact .ap mf (.step n (mdMax ρ ays)) (fun j hj => by cases Option.some.inj hj; exact ma)
  | lam body =>
    simp only [evalMD] at h
    by_cases hz0 : (match evalMD p q fuel (none :: env) body nvid with | some xs => xs.all (· == .c 0) | none => false) = true
    · simp only [hz0, ↓reduceIte] at h; cases Option.some.inj h
      cases hb0 : evalMD p q fuel (none :: env) body nvid with | none => simp [hb0] at hz0 | some bxs =>
        simp only [hb0] at hz0
        obtain ⟨_, hbm⟩ := ih (none :: env) body nvid bxs hb0 (fun i ys hi => by cases i with | zero => cases hi | succ i => exact henvLt i ys hi)
        refine ⟨fun x hx => by simp at hx; subst hx; trivial, fun ρ Γ hΓ => ?_⟩
        have hsub := hbm ρ (push Γ none) (fun i ys hi => by cases i with | zero => cases hi | succ i => exact hΓ i ys hi)
        rw [mdMax_zero hz0 ρ] at hsub; change MDM p q Γ (lam body) 1
        apply MarkedB.abs (by decide); intro a b hr; generalize he : (1 : Nat) = z at hr
        cases hr with | base | absorb => exact mdWeaken hsub (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx) | step _ _ => omega
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hz0)] at h; cases hb : evalMD p q fuel (some [.v nvid 0 0] :: env) body (nvid + 1) with | none => simp [hb] at h | some res =>
        obtain ⟨hresLt, hbm⟩ := ih (some [.v nvid 0 0] :: env) body (nvid + 1) res hb (fun i ys hi => by cases i with | zero => cases hi; intro a ha; simp at ha; subst ha; exact Nat.lt_succ_self _ | succ i => intro a ha; cases a with | c _ => trivial | v id _ _ => exact Nat.lt_succ_of_lt (henvLt i ys hi _ ha))
        simp only [hb] at h; (split at h <;> try (cases h; done)); rename_i hall; cases Option.some.inj h
        have hpart : ∀ a ∈ res, (a.hasVar nvid = true ∧ a ∈ (res.partition (MDAtom.hasVar nvid)).1) ∨ (a.hasVar nvid = false ∧ a ∈ (res.partition (MDAtom.hasVar nvid)).2) := fun a ha => by
          rw [List.partition_eq_filter_filter]; cases hv : a.hasVar nvid; right; exact ⟨rfl, List.mem_filter.mpr ⟨ha, by simp [hv]⟩⟩; left; exact ⟨rfl, List.mem_filter.mpr ⟨ha, hv⟩⟩
        have hrestLt : ∀ a ∈ (res.partition (MDAtom.hasVar nvid)).2, MDAtom.lt nvid a := fun a ha => by
          rw [List.partition_eq_filter_filter] at ha; obtain ⟨hm, hf⟩ := List.mem_filter.mp ha
          cases a with | c _ => trivial | v id _ _ => have hlt := hresLt _ hm; simp [MDAtom.hasVar] at hf; simp [MDAtom.lt] at hlt ⊢; omega
        have hliftedLt : ∀ a ∈ (res.partition (MDAtom.hasVar nvid)).2.map (MDAtom.addC p), MDAtom.lt nvid a := fun a ha => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha; cases z with | c _ => trivial | v id a s => exact hrestLt (.v id a s) hz
        let lifted := (res.partition (MDAtom.hasVar nvid)).2.map (MDAtom.addC p)
        let ts : List MDAtom := if lifted.any MDAtom.pos then lifted else .c 1 :: lifted
        have hxsLt : ∀ a ∈ ts, MDAtom.lt nvid a := by
          dsimp only [ts]; split; exact hliftedLt; intro a ha; rcases List.mem_cons.mp ha with rfl | h2; trivial; exact hliftedLt a h2
        refine ⟨hxsLt, fun ρ Γ hΓ => ?_⟩
        have htsPos : 1 ≤ mdMax ρ ts := by dsimp only [ts]; split; rename_i hp; exact mdMax_pos hp ρ; simp only [mdMax, MDAtom.eval]; omega
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : mdMax ρ ts ≠ 0); change MDM p q Γ (lam body) (mdMax ρ ts + 1); rw [hn]
        apply MarkedB.abs (by omega); intro a b hr; generalize he : n + 2 = z at hr
        cases hr with | base | absorb => omega | step n' m =>
          have hnn : n' = n := by omega
          rcases hnn with rfl
          let ρ' : Nat → Nat := fun j => if j = nvid then m else ρ j
          have hsub := hbm ρ' (push Γ (some (m + 1))) (fun i ys hi => by
            cases i with
            | zero => cases hi; simp [push, mdMax, MDAtom.eval, ρ']
            | succ i => rw [push, mdMax_agree ρ' ρ (henvLt i ys hi) (fun j hj => by simp [ρ', show j ≠ nvid by omega])]; exact hΓ i ys hi)
          have hleMax : mdMax ρ' res ≤ max ((n' + 1) - p) (m - q) := by
            have hleEach : ∀ a ∈ res, a.eval ρ' ≤ max (mdMax ρ ts - p) (m - q) := fun a ha => by
              rcases hpart a ha with ⟨_, hmem⟩ | ⟨_, hmem⟩
              · have hle := MDAtom.le_sound (List.all_eq_true.mp hall a hmem) ρ'
                have hvr : (MDAtom.v nvid 0 q).eval ρ' = m - q := by simp [MDAtom.eval, ρ']
                omega
              · have haLt : a.lt nvid := hrestLt a hmem
                have hag : a.eval ρ' = a.eval ρ := by cases a with | c _ => rfl | v id _ _ => simp [MDAtom.eval, ρ', show id ≠ nvid by exact Nat.ne_of_lt haLt]
                have hmemTs : a.addC p ∈ ts := by
                  have hm1 : a.addC p ∈ lifted := List.mem_map.mpr ⟨a, hmem, rfl⟩
                  dsimp only [ts]; split; exact hm1; exact List.mem_cons_of_mem _ hm1
                have hleTs : ∀ {l : List MDAtom} {x : MDAtom}, x ∈ l → x.eval ρ ≤ mdMax ρ l := fun {l} {x} hx => by
                  induction l with | nil => cases hx | cons y ys ihl => cases List.mem_cons.mp hx with | inl h1 => subst h1; simp only [mdMax]; omega | inr h2 => have := ihl h2; simp only [mdMax]; omega
                have h1 := hleTs hmemTs; have h2 : a.eval ρ ≤ (a.addC p).eval ρ - p := by cases a <;> simp [MDAtom.addC, MDAtom.eval] <;> omega
                omega
            have hgen : ∀ l : List MDAtom, (∀ a ∈ l, a.eval ρ' ≤ max (mdMax ρ ts - p) (m - q)) → mdMax ρ' l ≤ max (mdMax ρ ts - p) (m - q) := fun l hl => by
              induction l with | nil => exact Nat.zero_le _ | cons y ys ihl => simp only [mdMax]; have := hl y (List.mem_cons_self ..); have := ihl fun z hz => hl z (List.mem_cons_of_mem _ hz); omega
            have := hgen res hleEach; rwa [hn] at this
          exact .sub hsub (Or.inr ⟨by omega, by omega⟩)
theorem mdStripExtra {p q Γ t u n} (h : stripExtra n t = some u) (hu : MDM p q Γ u 1) : MDM p q Γ t 1 := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) .absorb (fun _ hm => by cases hm) | _ => cases h
def verifyM (t : Term) (pre : List Path) (lams extra p q : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w => match hchk : evalMD p q 48 [] w 0 with
      | none => none
      | some xs =>
        if hz : xs.all (· == .c 0) then
          have ⟨_, hwm⟩ := evalMD_sound 48 [] w 0 xs hchk (fun _ _ h => by simp at h)
          have hw1 : MDM p q initial w 1 := by simpa [mdMax_zero hz] using hwm (fun _ => 0) initial (fun _ _ h => by simp at h)
          return ⟨backwards hw (stripLams_bad hl (noNormalFormB (safeB_MD p q) (preSafeB_MD p q) rfl (mdStripExtra he hw1)))⟩
        else none

-- ============================================================================
-- Part 2 (`Tag F`): Unified `Flip-GR2` 5-Constructor Mark Algebra
-- ============================================================================
inductive FMark where | z | bad | appB | c (r k : Nat) | flip (s k : Nat) deriving DecidableEq
def fEnc : FMark → Nat
  | .z => 0 | .bad => 1 | .appB => 2
  | .c r k => 2 * C r k + 3 | .flip s k => 2 * C s k + 4
theorem fEnc_inj {a b : FMark} (h : fEnc a = fEnc b) : a = b := by
  cases a <;> cases b <;> simp only [fEnc] at h <;> try first | rfl | omega
  · rename_i r1 k1 r2 k2; obtain ⟨rfl, rfl⟩ := C_inj (show C r1 k1 = C r2 k2 by omega); rfl
  · rename_i s1 k1 s2 k2; obtain ⟨rfl, rfl⟩ := C_inj (show C s1 k1 = C s2 k2 by omega); rfl
theorem fEnc_ne_zero {m : FMark} (h : m ≠ .z) : fEnc m ≠ 0 := by cases m <;> simp [fEnc] at h ⊢
def cMark (s k : Nat) : FMark := if s == 0 && k == 0 then .flip 0 0 else .c s k
@[simp] theorem cMark_zero : cMark 0 0 = .flip 0 0 := rfl
@[simp] theorem cMark_succ (s k : Nat) : cMark s (k + 1) = .c s (k + 1) := by unfold cMark; simp
@[simp] theorem cMark_succ_l (r : Nat) : cMark (r + 1) 0 = .c (r + 1) 0 := by unfold cMark; simp
theorem cMark_ne_z (s k : Nat) : cMark s k ≠ .z := by unfold cMark; split <;> intro h <;> cases h
def fDrop (r s k : Nat) : FMark := if r ≤ k then .flip s (k - r) else .flip 0 0
theorem fDrop_ne_z (r s k : Nat) : fDrop r s k ≠ .z := by unfold fDrop; split <;> intro h <;> cases h
inductive FlipRule : Rule where
  | base : FlipRule (fEnc .bad) (some (fEnc .z)) (fEnc .bad)
  | absorb : FlipRule (fEnc .bad) none (fEnc .bad)
  | zBad : FlipRule (fEnc .z) (some (fEnc .bad)) (fEnc .bad)
  | zF0 : FlipRule (fEnc .z) (some (fEnc (.flip 0 0))) (fEnc .bad)
  | appBBad : FlipRule (fEnc .appB) (some (fEnc .bad)) (fEnc .bad)
  | appBF0 : FlipRule (fEnc .appB) (some (fEnc (.flip 0 0))) (fEnc (.flip 0 0))
  | unwrap (s k : Nat) : FlipRule (fEnc (.c s (k + 1))) none (fEnc (cMark s k))
  | callBad (r : Nat) : FlipRule (fEnc (.c (r + 1) 0)) (some (fEnc .bad)) (fEnc (.flip 0 0))
  | callC (r s k : Nat) : FlipRule (fEnc (.c (r + 1) 0)) (some (fEnc (cMark s k))) (fEnc (fDrop (r + 1) s k))
  | f0Z : FlipRule (fEnc (.flip 0 0)) (some (fEnc .z)) (fEnc .bad)
  | f0F0 : FlipRule (fEnc (.flip 0 0)) (some (fEnc (.flip 0 0))) (fEnc (.flip 0 0))
  | f0C01 : FlipRule (fEnc (.flip 0 0)) (some (fEnc (.c 0 1))) (fEnc (.flip 0 0))
  | f0AppB : FlipRule (fEnc (.flip 0 0)) (some (fEnc .appB)) (fEnc (.flip 0 0))
  | flipBad (s k : Nat) : FlipRule (fEnc (.flip s k)) (some (fEnc .bad)) (fEnc .bad)
  | flipC (s k r : Nat) : FlipRule (fEnc (.flip s k)) (some (fEnc (.c (r + 1) 0))) (fEnc (fDrop (r + 1) s k))
def FBad (m : Nat) : Prop := m = fEnc .bad ∨ m = fEnc (.flip 0 0)
def PreF (m1 m2 : Nat) : Prop := m1 = m2 ∨ (m1 = fEnc .bad ∧ m2 ≠ 0)
theorem safeB_F : SafeB FlipRule FBad where
  no_zero := by rintro (h | h) <;> simp [fEnc] at h
  zero := by
    intro a b h; generalize he : (0 : Nat) = z at h; cases h with
    | zBad => exact Or.inr ⟨fEnc .bad, rfl, Or.inl rfl⟩ | zF0 => exact Or.inr ⟨fEnc (.flip 0 0), rfl, Or.inr rfl⟩
    | _ => simp [fEnc] at he
  step_bad := by
    intro b hb; rcases hb with rfl | rfl
    · exact ⟨some 0, fEnc .bad, .base, (fun _ hx => Option.some.inj hx.symm), Or.inl rfl⟩
    · exact ⟨some 0, fEnc .bad, .f0Z, (fun _ hx => Option.some.inj hx.symm), Or.inl rfl⟩
theorem preSafeB_F : PreSafeB FlipRule PreF FBad where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, h0⟩; rfl; exact absurd rfl h0
  zero_r _ h := by rcases h with rfl | ⟨h1, _⟩; rfl; simp [fEnc] at h1
  bad_down _ _ h hb := by rcases h with rfl | ⟨rfl, _⟩; exact hb; exact Or.inl rfl
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨rfl, _⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by cases hr <;> first | exact fEnc_ne_zero (cMark_ne_z _ _) | exact fEnc_ne_zero (fDrop_ne_z _ _ _) | decide
      exact ⟨none, fEnc .bad, .absorb, (fun _ hx => by cases hx), Or.inr ⟨rfl, hb0⟩⟩
abbrev FM := MarkedB FlipRule PreF
theorem fmWeak {Γ1 Γ2 t m} (h : FM Γ1 t m) (hs : ∀ i x, Γ1 i x → Γ2 i x) : FM Γ2 t m := by
  induction h generalizing Γ2 with
  | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
  | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
  | sub _ hp ih => exact .sub (ih hs) hp
theorem fSubBad {Γ t m} (h : FM Γ t (fEnc .bad)) (hne : m ≠ .z) : FM Γ t (fEnc m) := .sub h (Or.inr ⟨rfl, fEnc_ne_zero hne⟩)
theorem fQuiet {Γ t} (h : FM (push Γ none) t (fEnc .bad)) : FM Γ (lam t) (fEnc .bad) := by
  apply MarkedB.abs (by decide); intro a b hr; generalize he : fEnc .bad = z at hr
  cases hr with
  | base | absorb => exact fmWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx)
  | _ => have := fEnc_inj he; cases this
theorem fWrap {Γ t s k} (h : FM (push Γ none) t (fEnc (cMark s k))) : FM Γ (lam t) (fEnc (.c s (k + 1))) := by
  apply MarkedB.abs (fEnc_ne_zero (fun h => by cases h)); intro a b hr; generalize he : fEnc (.c s (k + 1)) = z at hr
  cases hr with | unwrap _ _ => obtain ⟨rfl, hk⟩ := FMark.c.inj (fEnc_inj he); cases Nat.succ.inj hk; exact h | _ => have := fEnc_inj he; cases this
theorem fFlip0Lam {Γ t} (h : FM (push Γ none) t (fEnc (.flip 0 0))) : FM Γ (lam (app (var 0) t)) (fEnc (.flip 0 0)) := by
  have ht : ∀ a, FM (push Γ a) t (fEnc (.flip 0 0)) := fun a => fmWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx)
  apply MarkedB.abs (fEnc_ne_zero (fun h => by cases h)); intro a b hr; generalize he : fEnc (.flip 0 0) = z at hr
  cases hr with
  | f0Z => exact .ap (.ref rfl) .zF0 (fun _ hm => by cases hm; exact ht _)
  | f0F0 => exact .ap (.ref rfl) .f0F0 (fun _ hm => by cases hm; exact ht _)
  | f0C01 => exact .ap (.ref rfl) (.unwrap 0 0) (fun _ hm => by cases hm)
  | f0AppB => exact .ap (.ref rfl) .appBF0 (fun _ hm => by cases hm; exact ht _)
  | flipBad _ _ => exact .ap (.ref rfl) .absorb (fun _ hm => by cases hm)
  | flipC _ _ r => obtain ⟨rfl, rfl⟩ := FMark.flip.inj (fEnc_inj he); exact .ap (.ref rfl) (.callC r 0 0) (fun _ hm => by cases hm; exact ht _)
  | _ => have := fEnc_inj he; cases this
theorem fFlipSLam {Γ t s k} (h : FM (push Γ none) t (fEnc (cMark s k))) : FM Γ (lam (app (var 0) t)) (fEnc (.flip s k)) := by
  by_cases h0 : s = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h0; exact fFlip0Lam h
  · have ht : ∀ a, FM (push Γ a) t (fEnc (cMark s k)) := fun a => fmWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx)
    apply MarkedB.abs (fEnc_ne_zero (fun h => by cases h)); intro a b hr; generalize he : fEnc (.flip s k) = z at hr
    cases hr with
    | f0Z | f0F0 | f0C01 | f0AppB => obtain ⟨rfl, rfl⟩ := FMark.flip.inj (fEnc_inj he); exact absurd ⟨rfl, rfl⟩ h0
    | flipBad _ _ => exact .ap (.ref rfl) .absorb (fun _ hm => by cases hm)
    | flipC _ _ r => obtain ⟨rfl, rfl⟩ := FMark.flip.inj (fEnc_inj he); exact .ap (.ref rfl) (.callC r s k) (fun _ hm => by cases hm; exact ht _)
    | _ => have := fEnc_inj he; cases this
theorem fAppBLam {Γ t} (hb : FM (push Γ (some (fEnc .bad))) t (fEnc .bad)) (hf0 : FM (push Γ (some (fEnc (.flip 0 0)))) t (fEnc (.flip 0 0))) : FM Γ (lam t) (fEnc .appB) := by
  apply MarkedB.abs (fEnc_ne_zero (fun h => by cases h)); intro a b hr; generalize he : fEnc .appB = z at hr
  cases hr with | appBBad => exact hb | appBF0 => exact hf0 | _ => have := fEnc_inj he; cases this
theorem fFuncLam {Γ t r} (hb : FM (push Γ (some (fEnc .bad))) t (fEnc (.flip 0 0)))
    (hc : ∀ s k, FM (push Γ (some (fEnc (cMark s k)))) t (fEnc (fDrop (r + 1) s k))) : FM Γ (lam t) (fEnc (.c (r + 1) 0)) := by
  apply MarkedB.abs (fEnc_ne_zero (fun h => by cases h)); intro a b hr; generalize he : fEnc (.c (r + 1) 0) = z at hr
  cases hr with | callBad _ => exact hb | callC _ s k => obtain ⟨er, _⟩ := FMark.c.inj (fEnc_inj he); cases Nat.succ.inj er; exact hc s k | _ => have := fEnc_inj he; cases this
theorem fDrop_step {Γ f a m r s k} (hf : FM Γ f (fEnc (fDrop m s k))) (ha : FM Γ a (fEnc (.c (r + 1) 0))) : FM Γ (app f a) (fEnc (fDrop (m + (r + 1)) s k)) := by
  unfold fDrop at hf ⊢; by_cases hm : m ≤ k
  · simp only [hm, ↓reduceIte] at hf; have h1 : FM Γ (app f a) (fEnc (fDrop (r + 1) s (k - m))) := .ap hf (.flipC s (k - m) r) (fun _ h => by cases h; exact ha)
    unfold fDrop at h1; by_cases hmr : m + (r + 1) ≤ k
    · simp only [hmr, ↓reduceIte]; simp only [show r + 1 ≤ k - m by omega, ↓reduceIte] at h1; simpa [show k - m - (r + 1) = k - (m + (r + 1)) by omega] using h1
    · simp only [hmr, ↓reduceIte]; simpa [show ¬ (r + 1 ≤ k - m) by omega] using h1
  · simp only [hm, ↓reduceIte] at hf; simp only [show ¬ (m + (r + 1) ≤ k) by omega, ↓reduceIte]
    simpa [fDrop] using (.ap hf (.flipC 0 0 r) (fun _ h => by cases h; exact ha) : FM Γ (app f a) (fEnc (fDrop (r + 1) 0 0)))
inductive FVal where | bad | appB | f0 | c (r : RLin) (k : Nat) deriving DecidableEq
def FVal.mark (ρ : Nat → Nat) : FVal → FMark | .bad => .bad | .appB => .appB | .f0 => .flip 0 0 | .c r k => cMark (r.eval ρ) k
def FVal.lt (lim : Nat) : FVal → Prop | .c r _ => ∀ x ∈ r.vs, x < lim | _ => True
inductive FArg where | bad | f0 | fixed (r : RLin) (k : Nat) | symC (p : Nat) | symCSub1 | symFlip (m : RLin) deriving DecidableEq
def FArg.Holds (ρ : Nat → Nat) (s k : Nat) (Γ : Env) (t : Term) : FArg → Prop
  | .bad => FM Γ t (fEnc .bad) | .f0 => FM Γ t (fEnc (.flip 0 0)) | .fixed r j => FM Γ t (fEnc (cMark (r.eval ρ) j))
  | .symC p => FM Γ t (fEnc (cMark s (k + p))) | .symCSub1 => FM Γ t (fEnc (cMark s (k - 1))) | .symFlip m => FM Γ t (fEnc (fDrop (m.eval ρ) s k))
def evalFArg : Nat → Bool → Nat → List (Option FVal) → Term → Option FArg
  | 0, _, _, _, _ => none
  | fuel + 1, kPos, d, env, t => match t with
    | var i => if i == d then some (.symC 0) else if i < d then none else match env[i - d - 1]? with
      | some (some .bad) => some .bad | some (some .f0) => some .f0 | some (some (.c r k)) => some (.fixed r k) | _ => none
    | lam (app (var 0) b) => match evalFArg fuel kPos (d + 1) env b with
      | some .bad | some .f0 => some .f0 | some (.symC 0) => some (.symFlip (RLin.const 0))
      | some .symCSub1 => if kPos then some (.symFlip (RLin.const 1)) else none | _ => none
    | lam b => match evalFArg fuel kPos (d + 1) env b with
      | some .bad => some .bad | some .f0 => some (.fixed (RLin.const 0) 1) | some (.fixed r k) => some (.fixed r (k + 1))
      | some (.symC p) => some (.symC (p + 1)) | _ => none
    | app f a => match evalFArg fuel kPos d env f with
      | some .bad => some .bad | some (.fixed r (k + 1)) => some (.fixed r k)
      | some (.symC (p + 1)) => some (.symC p)
      | some (.symC 0) => if kPos then some .symCSub1 else none
      | some (.fixed r 0) => if 1 ≤ r.c then match evalFArg fuel kPos d env a with
          | some .bad | some .f0 => some .f0
          | some (.symC p) => if p ≤ r.c then some (.symFlip (subConst r p)) else none | _ => none
        else none
      | some (.symFlip m) => match evalFArg fuel kPos d env a with
        | some (.fixed r 0) => if 1 ≤ r.c then some (.symFlip (RLin.add m r)) else none | _ => none
      | _ => none
theorem evalFArg_sound : ∀ fuel kPos d env t v, evalFArg fuel kPos d env t = some v →
    ∀ ρ s k Γ, (kPos = true → 1 ≤ k) → Γ d (fEnc (cMark s k)) →
    (∀ i fv, env[i]? = some (some fv) → Γ (d + 1 + i) (fEnc (fv.mark ρ))) → v.Holds ρ s k Γ t := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ _ h; cases h | succ fuel ih =>
  intro kPos d env t v h ρ s k Γ hk hd he; cases t with
  | var i =>
    simp only [evalFArg] at h; split at h
    · rename_i eq; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _; have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
      cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some fv =>
        cases fv <;> simp [hl] at h <;> subst h <;> exact .ref (eq ▸ he _ _ hl)
  | lam b =>
    have he1 : ∀ i fv, env[i]? = some (some fv) → push Γ none (d + 1 + 1 + i) (fEnc (fv.mark ρ)) := fun i fv hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i fv hi
    have hlamGen : ∀ u, (match evalFArg fuel kPos (d + 1) env u with | some .bad => some .bad | some .f0 => some (.fixed (RLin.const 0) 1) | some (.fixed r k) => some (.fixed r (k + 1)) | some (.symC p) => some (.symC (p + 1)) | _ => none) = some v → v.Holds ρ s k Γ (lam u) := by
      intro u hm; cases hu : evalFArg fuel kPos (d + 1) env u with | none => simp [hu] at hm | some bv =>
        have sub := ih kPos (d + 1) env u bv hu ρ s k (push Γ none) hk hd he1
        cases bv <;> simp [hu] at hm <;> subst hm
        · exact fQuiet sub
        · simpa [FArg.Holds, RLin.const, RLin.eval] using fWrap (s := 0) (k := 0) sub
        · simpa [FArg.Holds] using fWrap sub
        · simp only [FArg.Holds, Nat.add_succ, cMark_succ]; exact fWrap sub
    cases b with
    | app f1 a1 => cases f1 with
      | var j => cases j with
        | zero =>
          simp only [evalFArg] at h; cases ha : evalFArg fuel kPos (d + 1) env a1 with | none => simp [ha] at h | some av =>
            have sub := ih kPos (d + 1) env a1 av ha ρ s k (push Γ none) hk hd he1
            cases av with
            | bad => simp [ha] at h; subst h; exact fFlip0Lam (fSubBad sub (by decide))
            | f0 => simp [ha] at h; subst h; exact fFlip0Lam sub
            | symC p => cases p with | zero => simp [ha] at h; subst h; simpa [FArg.Holds, RLin.const, RLin.eval, fDrop] using fFlipSLam sub | succ _ => simp [ha] at h
            | symCSub1 => simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hkp; cases Option.some.inj h; have hk1 := hk hkp; simpa [FArg.Holds, RLin.const, RLin.eval, fDrop, hk1] using fFlipSLam sub
            | fixed _ _ | symFlip _ => simp [ha] at h
        | succ _ => simp only [evalFArg] at h; exact hlamGen _ h
      | lam _ | app _ _ => simp only [evalFArg] at h; exact hlamGen _ h
    | var _ | lam _ => simp only [evalFArg] at h; exact hlamGen _ h
  | app f a =>
    simp only [evalFArg] at h; cases hf : evalFArg fuel kPos d env f with | none => simp [hf] at h | some fv =>
      have mf := ih kPos d env f fv hf ρ s k Γ hk hd he
      cases fv with
      | bad => simp [hf] at h; subst h; exact .ap mf .absorb (fun _ hm => by cases hm)
      | f0 | symCSub1 => simp [hf] at h
      | symC p => cases p with
        | succ p' => simp [hf] at h; subst h; simp only [FArg.Holds, Nat.add_succ, cMark_succ] at mf ⊢; exact .ap mf (.unwrap s (k + p')) (fun _ hm => by cases hm)
        | zero =>
          simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hkp; cases Option.some.inj h
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hk hkp; omega : k ≠ 0)
          simp only [FArg.Holds, Nat.add_zero, cMark_succ] at mf; simpa [FArg.Holds] using (.ap mf (.unwrap s k') (fun _ hm => by cases hm))
      | fixed r j => cases j with
        | succ j' => simp [hf] at h; subst h; simp only [FArg.Holds, cMark_succ] at mf ⊢; exact .ap mf (.unwrap (r.eval ρ) j') (fun _ hm => by cases hm)
        | zero =>
          simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hrc
          have hrpos : 1 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0)
          have mf' : FM Γ f (fEnc (.c (r' + 1) 0)) := by simpa [FArg.Holds, cMark, hr'] using mf
          cases ha : evalFArg fuel kPos d env a with | none => simp [ha] at h | some av =>
            have ma := ih kPos d env a av ha ρ s k Γ hk hd he
            cases av with
            | bad => simp [ha] at h; subst h; exact .ap mf' (.callBad r') (fun _ hm => by cases hm; exact ma)
            | f0 => simp [ha] at h; subst h; exact .ap mf' (.callC r' 0 0) (fun _ hm => by cases hm; exact ma)
            | symC p =>
              simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hpr; cases Option.some.inj h
              have hsc : (subConst r p).eval ρ = (r' + 1) - p := by cases r with | mk c vs => simp [subConst, RLin.eval] at hr' hpr ⊢; omega
              have hple : p ≤ r' + 1 := by cases r with | mk c vs => simp [RLin.eval] at hr'; dsimp only at hpr; omega
              have hc : FM Γ (app f a) (fEnc (fDrop (r' + 1) s (k + p))) := .ap mf' (.callC r' s (k + p)) (fun _ hm => by cases hm; exact ma)
              simp only [FArg.Holds, hsc, fDrop] at hc ⊢
              by_cases hle : r' + 1 ≤ k + p
              · simp only [hle, show r' + 1 - p ≤ k by omega, ↓reduceIte] at hc ⊢; rwa [show k + p - (r' + 1) = k - (r' + 1 - p) by omega] at hc
              · simp only [hle, show ¬ (r' + 1 - p ≤ k) by omega, ↓reduceIte] at hc ⊢; exact hc
            | fixed _ _ | symCSub1 | symFlip _ => simp [ha] at h
      | symFlip m =>
        simp only [hf] at h; cases ha : evalFArg fuel kPos d env a with | none => simp [ha] at h | some av => cases av with
          | fixed r j => cases j with | succ _ => simp [ha] at h | zero =>
              simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hrc; cases Option.some.inj h
              have ma := ih kPos d env a (.fixed r 0) ha ρ s k Γ hk hd he
              have hrpos : 1 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
              obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0)
              simpa [FArg.Holds, RLin.eval_add, hr'] using fDrop_step mf (by simpa [FArg.Holds, cMark, hr'] using ma)
          | _ => simp [ha] at h
def evalF : Nat → Nat → List (Option FVal) → Term → Option FVal
  | 0, _, _, _ => none
  | fuel + 1, nvid, env, t => match t with
    | var i => match env[i]? with | some (some v) => some v | _ => none
    | app f a => match evalF fuel nvid env f with
      | some .bad => some .bad
      | some (.c r (k + 1)) => some (if r == RLin.const 0 && k == 0 then .f0 else .c r k)
      | some .f0 => match evalF fuel nvid env a with
        | some .bad => some .bad | some .f0 | some .appB | some (.c ⟨0, []⟩ 1) => some .f0
        | some (.c r 0) => if 1 ≤ r.c then some .f0 else none | _ => none
      | some (.c r 0) => if 1 ≤ r.c then match evalF fuel nvid env a with
          | some .bad | some .f0 => some .f0
          | some (.c ra 0) => if 1 ≤ ra.c then some .f0 else none | _ => none
        else none
      | _ => none
    | lam (app (var 0) b) => match evalF fuel nvid (none :: env) b with
      | some .bad | some .f0 => some .f0 | _ => none
    | lam body => match evalF fuel nvid (none :: env) body with
      | some .bad => some .bad | some .f0 => some (.c (RLin.const 0) 1) | some (.c r k) => some (.c r (k + 1))
      | _ =>
        if evalF fuel nvid (some .bad :: env) body == some .bad && evalF fuel nvid (some .f0 :: env) body == some .f0 then some .appB
        else if evalF fuel nvid (some .bad :: env) body != some .f0 then none
        else
          let rs := env.filterMap fun o => match o with | some (.c r 0) => some r | _ => none
          let cands : List RLin := ([RLin.const 1, RLin.const 2] ++ rs.flatMap fun r => [r, RLin.add (RLin.scale2 r) r, (RLin.add (RLin.scale2 r) r).pred]).eraseDups
          firstSome (fun R =>
            if 1 ≤ R.c && R.vs.all (· < nvid) &&
               ((evalFArg fuel false 0 env body == some (.symFlip R)) ||
                (evalF fuel nvid (some .f0 :: env) body == some .f0 &&
                 evalF fuel (nvid + 1) (some (.c ⟨1, [nvid]⟩ 0) :: env) body == some .f0 &&
                 evalFArg fuel true 0 env body == some (.symFlip R)))
            then some (.c R 0) else none) cands
theorem evalF_sound : ∀ fuel nvid env t v, evalF fuel nvid env t = some v →
    (∀ (i : Nat) (fv : FVal), env[i]? = some (some fv) → fv.lt nvid) →
    ∀ ρ Γ, (∀ (i : Nat) (fv : FVal), env[i]? = some (some fv) → Γ i (fEnc (fv.mark ρ))) → FM Γ t (fEnc (v.mark ρ)) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; simp [evalF] at h | succ fuel ih =>
  intro nvid env t v h henvLt ρ Γ henv; cases t with
  | var i => simp only [evalF] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some fv => simp [hi] at h; subst h; exact .ref (henv i fv hi)
  | app f a =>
    simp only [evalF] at h; cases hf : evalF fuel nvid env f with | none => simp [hf] at h | some fv =>
      have mf := ih nvid env f fv hf henvLt ρ Γ henv; cases fv with
      | bad => simp [hf] at h; subst h; exact .ap mf .absorb (fun _ hm => by cases hm)
      | appB => simp [hf] at h
      | f0 =>
        simp only [hf] at h; cases ha : evalF fuel nvid env a with | none => simp [ha] at h | some av =>
          have ma := ih nvid env a av ha henvLt ρ Γ henv; cases av with
          | bad => simp [ha] at h; subst h; exact .ap mf (.flipBad 0 0) (fun _ hm => by cases hm; exact ma)
          | f0 => simp [ha] at h; subst h; exact .ap mf .f0F0 (fun _ hm => by cases hm; exact ma)
          | appB => simp [ha] at h; subst h; exact .ap mf .f0AppB (fun _ hm => by cases hm; exact ma)
          | c ra ka => cases ka with
            | zero =>
              simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hrc; cases Option.some.inj h
              have hpos : 1 ≤ ra.eval ρ := by cases ra with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
              obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ra.eval ρ ≠ 0)
              simpa [FVal.mark, fDrop] using (.ap mf (.flipC 0 0 r') (fun _ hm => by cases hm; simpa [FVal.mark, cMark, hr'] using ma))
            | succ ka' => cases ra with | mk c vs => cases c with | succ _ => simp [ha] at h | zero => cases vs with | cons _ _ => simp [ha] at h | nil => cases ka' with | succ _ => simp [ha] at h | zero => simp [ha] at h; subst h; exact .ap mf .f0C01 (fun _ hm => by cases hm; simpa [FVal.mark, cMark, RLin.eval] using ma)
      | c rf kf => cases kf with
        | succ kf' =>
          simp only [hf] at h; cases Option.some.inj h; simp only [FVal.mark, cMark_succ] at mf
          have hu : FM Γ (app f a) (fEnc (cMark (rf.eval ρ) kf')) := .ap mf (.unwrap (rf.eval ρ) kf') (fun _ hm => by cases hm)
          split; rename_i hz; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hu; simpa [FVal.mark, cMark, RLin.const, RLin.eval] using hu; exact hu
        | zero =>
          simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hrc
          have hpos : 1 ≤ rf.eval ρ := by cases rf with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rf.eval ρ ≠ 0)
          have mf' : FM Γ f (fEnc (.c (r' + 1) 0)) := by simpa [FVal.mark, cMark, hr'] using mf
          cases ha : evalF fuel nvid env a with | none => simp [ha] at h | some av =>
            have ma := ih nvid env a av ha henvLt ρ Γ henv; cases av with
            | bad => simp [ha] at h; subst h; exact .ap mf' (.callBad r') (fun _ hm => by cases hm; exact ma)
            | f0 => simp [ha] at h; subst h; exact .ap mf' (.callC r' 0 0) (fun _ hm => by cases hm; exact ma)
            | appB => simp [ha] at h
            | c ra ka => cases ka with | succ _ => simp [ha] at h | zero => simp only [ha] at h; (split at h <;> try (cases h; done)); cases Option.some.inj h; simpa [FVal.mark, fDrop] using (.ap mf' (.callC r' (ra.eval ρ) 0) (fun _ hm => by cases hm; exact ma))
  | lam body =>
    have hlamGen : ∀ body', (match evalF fuel nvid (none :: env) body' with
        | some .bad => some .bad | some .f0 => some (.c (RLin.const 0) 1) | some (.c r k) => some (.c r (k + 1))
        | _ => if evalF fuel nvid (some .bad :: env) body' == some .bad && evalF fuel nvid (some .f0 :: env) body' == some .f0 then some .appB
          else if evalF fuel nvid (some .bad :: env) body' != some .f0 then none
          else firstSome (fun R =>
            if 1 ≤ R.c && R.vs.all (· < nvid) &&
               ((evalFArg fuel false 0 env body' == some (.symFlip R)) ||
                (evalF fuel nvid (some .f0 :: env) body' == some .f0 &&
                 evalF fuel (nvid + 1) (some (.c ⟨1, [nvid]⟩ 0) :: env) body' == some .f0 &&
                 evalFArg fuel true 0 env body' == some (.symFlip R)))
            then some (.c R 0) else none) (([RLin.const 1, RLin.const 2] ++ (env.filterMap fun o => match o with | some (.c r 0) => some r | _ => none).flatMap fun r => [r, RLin.add (RLin.scale2 r) r, (RLin.add (RLin.scale2 r) r).pred]).eraseDups)) = some v →
        FM Γ (lam body') (fEnc (v.mark ρ)) := by
      intro body' hb
      have hfb : (if evalF fuel nvid (some .bad :: env) body' == some .bad && evalF fuel nvid (some .f0 :: env) body' == some .f0 then some .appB
          else if evalF fuel nvid (some .bad :: env) body' != some .f0 then none
          else firstSome (fun R =>
            if 1 ≤ R.c && R.vs.all (· < nvid) &&
               ((evalFArg fuel false 0 env body' == some (.symFlip R)) ||
                (evalF fuel nvid (some .f0 :: env) body' == some .f0 &&
                 evalF fuel (nvid + 1) (some (.c ⟨1, [nvid]⟩ 0) :: env) body' == some .f0 &&
                 evalFArg fuel true 0 env body' == some (.symFlip R)))
            then some (.c R 0) else none) (([RLin.const 1, RLin.const 2] ++ (env.filterMap fun o => match o with | some (.c r 0) => some r | _ => none).flatMap fun r => [r, RLin.add (RLin.scale2 r) r, (RLin.add (RLin.scale2 r) r).pred]).eraseDups)) = some v →
          FM Γ (lam body') (fEnc (v.mark ρ)) := by
        intro hfb; split at hfb
        · rename_i hab; cases Option.some.inj hfb; simp only [Bool.and_eq_true, beq_iff_eq] at hab
          exact fAppBLam (ih nvid _ body' .bad hab.1 (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ _ (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi))
            (ih nvid _ body' .f0 hab.2 (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ _ (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi))
        · (split at hfb <;> try (cases hfb; done)); rename_i _ hbadB
          have hbad : evalF fuel nvid (some .bad :: env) body' = some .f0 := by simpa using hbadB
          obtain ⟨R, _, hR⟩ := firstSome_mem hfb; (split at hR <;> try (cases hR; done)); rename_i hok; cases Option.some.inj hR
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
          obtain ⟨⟨hRc, _⟩, hcases⟩ := hok
          have hRpos : 1 ≤ R.eval ρ := by cases R with | mk c vs => simp [RLin.eval] at hRc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.eval ρ ≠ 0)
          have hmB := ih nvid _ body' .f0 hbad (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ (push Γ (some (fEnc .bad))) (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi)
          simpa [FVal.mark, cMark, hr'] using fFuncLam hmB fun s k => by
            rcases hcases with hall | ⟨⟨hf0, hcs⟩, hkp⟩
            · simpa [FArg.Holds, hr'] using evalFArg_sound fuel false 0 env body' (.symFlip R) hall ρ s k (push Γ (some (fEnc (cMark s k)))) (fun h => by cases h) rfl (fun i fv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i fv hi)
            · cases k with
              | zero => cases s with
                | zero => simpa [FVal.mark, fDrop] using ih nvid _ body' .f0 hf0 (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ (push Γ (some (fEnc (.flip 0 0)))) (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi)
                | succ s' =>
                  let ρ' : Nat → Nat := fun j => if j = nvid then s' else ρ j
                  have hag : ∀ fv : FVal, fv.lt nvid → fv.mark ρ' = fv.mark ρ := fun fv hlt => by
                    cases fv with | c r j => simp only [FVal.mark]; rw [RLin.eval_agree ρ' ρ r (fun x hx => by simp [ρ', show x ≠ nvid by have := hlt x hx; omega])] | _ => rfl
                  simpa [FVal.mark, fDrop] using ih (nvid + 1) _ body' .f0 hcs
                    (fun i fv hi => by cases i with | zero => cases hi; intro x hx; simp at hx; omega | succ i => cases fv with | c r _ => intro x hx; exact Nat.lt_succ_of_lt (henvLt i (.c r _) hi x hx) | _ => trivial)
                    ρ' (push Γ (some (fEnc (.c (s' + 1) 0))))
                    (fun i fv hi => by cases i with | zero => cases hi; simp [push, FVal.mark, cMark, RLin.eval, ρ', Nat.add_comm] | succ i => rw [push, hag fv (henvLt i fv hi)]; exact henv i fv hi)
              | succ k' => simpa [FArg.Holds, hr'] using evalFArg_sound fuel true 0 env body' (.symFlip R) hkp ρ s (k' + 1) (push Γ (some (fEnc (cMark s (k' + 1))))) (fun _ => by omega) rfl (fun i fv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i fv hi)
      cases h0 : evalF fuel nvid (none :: env) body' with
      | some bv =>
        have sub := ih nvid (none :: env) body' bv h0 (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henvLt i fv hi) ρ (push Γ none) (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henv i fv hi)
        cases bv with
        | bad => simp [h0] at hb; subst hb; exact fQuiet sub
        | f0 => simp [h0] at hb; subst hb; simpa [FVal.mark, RLin.const, RLin.eval] using fWrap (s := 0) (k := 0) sub
        | c r k => simp [h0] at hb; subst hb; simpa [FVal.mark] using fWrap sub
        | appB => simp only [h0] at hb; exact hfb hb
      | none => simp only [h0] at hb; exact hfb hb
    cases body with
    | app f1 a1 => cases f1 with
      | var j => cases j with
        | zero =>
          simp only [evalF] at h; cases ha : evalF fuel nvid (none :: env) a1 with | none => simp [ha] at h | some av =>
            have sub := ih nvid (none :: env) a1 av ha (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henvLt i fv hi) ρ (push Γ none) (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henv i fv hi)
            cases av with
            | bad => simp [ha] at h; subst h; exact fFlip0Lam (fSubBad sub (by decide))
            | f0 => simp [ha] at h; subst h; exact fFlip0Lam sub
            | appB | c _ _ => simp [ha] at h
        | succ _ => simp only [evalF] at h; exact hlamGen _ h
      | lam _ | app _ _ => simp only [evalF] at h; exact hlamGen _ h
    | var _ | lam _ => simp only [evalF] at h; exact hlamGen _ h
theorem fStripExtra {Γ t u n} (h : stripExtra n t = some u) (hu : FM Γ u (fEnc .bad)) : FM Γ t (fEnc .bad) := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) .absorb (fun _ hm => by cases hm) | _ => cases h
def verifyF (t : Term) (pre : List Path) (lams extra : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w => match hchk : evalF 32 0 [] w with
      | some .bad =>
        have hw1 := evalF_sound 32 0 [] w .bad hchk (fun _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ h => by simp at h)
        return ⟨backwards hw (stripLams_bad hl (noNormalFormB safeB_F preSafeB_F (Or.inl rfl) (fStripExtra he hw1)))⟩
      | some .f0 =>
        if hx : extra == 0 then
          have heq : u = w := by simp only [beq_iff_eq] at hx; rw [hx] at he; cases he; rfl
          have hw1 := evalF_sound 32 0 [] w .f0 hchk (fun _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ h => by simp at h)
          return ⟨backwards hw (stripLams_bad hl (noNormalFormB safeB_F preSafeB_F (Or.inr rfl) (heq ▸ hw1)))⟩
        else none
      | _ => none

-- ============================================================================
-- Part 3 (`Tag C`): `CFMark` / `CompFlip-GR2` 6-Constructor Mark Algebra
-- ============================================================================
inductive CFMark where | Z | Bad | C (r : Nat) | R (p : Nat) | K (m : CFMark) | CF2 (r : Nat) (m : CFMark) deriving DecidableEq
def cfEnc : CFMark → Nat
  | .Z => 0 | .Bad => 1 | .C r => 4 * r + 2 | .R p => 4 * p + 3
  | .K m => 4 * cfEnc m + 4 | .CF2 r m => 4 * C r (cfEnc m) + 5
theorem cfEnc_inj {a b : CFMark} (h : cfEnc a = cfEnc b) : a = b := by
  cases a <;> cases b <;> simp only [cfEnc] at h <;> try first | rfl | omega | (congr 1; omega)
  · exact congrArg CFMark.K (cfEnc_inj (by omega))
  · rename_i r1 m1 r2 m2; obtain ⟨rfl, hm⟩ := C_inj (show C r1 (cfEnc m1) = C r2 (cfEnc m2) by omega); exact congrArg (CFMark.CF2 r1) (cfEnc_inj hm)
def cfDrop : Nat → CFMark → CFMark
  | 0, m => m | n + 1, .K m => cfDrop n m | n + 1, .CF2 r m => cfDrop (n + 3 * (r + 1)) m | _ + 1, _ => .Bad
theorem cfDrop_bad (n : Nat) : cfDrop n .Bad = .Bad := by cases n <;> rfl
theorem cfDrop_add (a b : Nat) (m : CFMark) : cfDrop a (cfDrop b m) = cfDrop (a + b) m := by
  induction m generalizing a b with
  | K m ih => cases b with | zero => rfl | succ b' => simp only [cfDrop]; exact ih a b'
  | CF2 r m ih => cases b with | zero => rfl | succ b' =>
      change cfDrop a (cfDrop (b' + 3 * (r + 1)) m) = cfDrop ((a + b') + 3 * (r + 1)) m
      rw [show (a + b') + 3 * (r + 1) = a + (b' + 3 * (r + 1)) by omega]; exact ih a (b' + 3 * (r + 1))
  | Z | Bad | C _ | R _ => cases b with | zero => rfl | succ b' => simp only [cfDrop, cfDrop_bad]
def noR : CFMark → Prop | .Z | .R _ => False | .Bad | .C _ => True | .K m | .CF2 _ m => noR m
theorem noR_ne_z {m : CFMark} (h : noR m) : m ≠ .Z := by cases m <;> simp [noR] at h ⊢
theorem cfEnc_ne_z {m : CFMark} (h : m ≠ .Z) : cfEnc m ≠ 0 := by cases m <;> simp [cfEnc] at h ⊢
theorem noR_cfDrop (n : Nat) {m : CFMark} (h : noR m) : noR (cfDrop n m) := by
  induction m generalizing n with
  | K m ih => cases n with | zero => exact h | succ n' => exact ih n' h
  | CF2 r m ih => cases n with | zero => exact h | succ n' => exact ih (n' + 3 * (r + 1)) h
  | Z => cases h | R _ => cases h | Bad | C _ => cases n <;> trivial
inductive CFRule : Rule where
  | base : CFRule (cfEnc .Bad) (some (cfEnc .Z)) (cfEnc .Bad)
  | absorb : CFRule (cfEnc .Bad) none (cfEnc .Bad)
  | kUnwrap {m : CFMark} : noR m → CFRule (cfEnc (.K m)) none (cfEnc m)
  | cCall (r : Nat) {m : CFMark} : noR m → CFRule (cfEnc (.C r)) (some (cfEnc m)) (cfEnc (cfDrop (r + 1) m))
  | rBad (p : Nat) : CFRule (cfEnc (.R p)) (some (cfEnc .Bad)) (cfEnc .Bad)
  | rK2 (p : Nat) {m : CFMark} : noR m → CFRule (cfEnc (.R p)) (some (cfEnc (.K (.K m)))) (cfEnc (cfDrop p m))
  | cfBad (r : Nat) {m : CFMark} : noR m → CFRule (cfEnc (.CF2 r m)) (some (cfEnc .Bad)) (cfEnc .Bad)
  | cfK (r : Nat) {m x : CFMark} : noR m → noR x → CFRule (cfEnc (.CF2 r m)) (some (cfEnc (.K x))) (cfEnc (cfDrop (r + 1) x))
  | cfC (r s : Nat) {m : CFMark} : noR m → CFRule (cfEnc (.CF2 r m)) (some (cfEnc (.C s))) (cfEnc (cfDrop (r + 1 + (s + 1)) (.K (.K m))))
  | cfR (r p : Nat) {m : CFMark} : noR m → CFRule (cfEnc (.CF2 r m)) (some (cfEnc (.R p))) (cfEnc (cfDrop (r + 1 + (p + 2)) (.K (.K m))))
def PreCF (m1 m2 : Nat) : Prop := m1 = m2 ∨ (m1 = 1 ∧ m2 ≠ 0)
theorem safeB_CF : SafeB CFRule (· = 1) where
  no_zero := by decide
  zero := by intro _ _ h; generalize he : (0 : Nat) = z at h; cases h <;> simp [cfEnc] at he
  step_bad := fun _ hb => by subst hb; exact ⟨some 0, 1, .base, (fun _ hx => Option.some.inj hx.symm), rfl⟩
theorem preSafeB_CF : PreSafeB CFRule PreCF (· = 1) where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, h0⟩; rfl; exact absurd rfl h0
  zero_r _ h := by rcases h with rfl | ⟨h1, _⟩; rfl; omega
  bad_down _ _ h hb := by rcases h with rfl | ⟨rfl, _⟩; exact hb; rfl
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨rfl, _⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by cases hr <;> first | exact cfEnc_ne_z (noR_ne_z ‹_›) | exact cfEnc_ne_z (noR_ne_z (noR_cfDrop _ ‹_›)) | decide
      exact ⟨none, 1, .absorb, (fun _ hx => by cases hx), Or.inr ⟨rfl, hb0⟩⟩
abbrev CFM := MarkedB CFRule PreCF
theorem cfmWeak {Γ1 Γ2 t m} (h : CFM Γ1 t m) (hs : ∀ i x, Γ1 i x → Γ2 i x) : CFM Γ2 t m := by
  induction h generalizing Γ2 with
  | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
  | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
  | sub _ hp ih => exact .sub (ih hs) hp
theorem cfQuiet {Γ t} (h : CFM (push Γ none) t (cfEnc .Bad)) : CFM Γ (lam t) (cfEnc .Bad) := by
  apply MarkedB.abs (by decide); intro a b hr; generalize he : cfEnc .Bad = z at hr
  cases hr with | base | absorb => exact cfmWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx) | _ => have := cfEnc_inj he; cases this
theorem cfKWrap {Γ t m} (_hm : noR m) (h : CFM (push Γ none) t (cfEnc m)) : CFM Γ (lam t) (cfEnc (.K m)) := by
  apply MarkedB.abs (cfEnc_ne_z (fun h => by cases h)); intro a b hr; generalize he : cfEnc (.K m) = z at hr
  cases hr with | kUnwrap _ => cases CFMark.K.inj (cfEnc_inj he); exact h | _ => have := cfEnc_inj he; cases this
theorem cfRLam {Γ t p} (hb : CFM (push Γ (some (cfEnc .Bad))) t (cfEnc .Bad)) (hk : ∀ m, noR m → CFM (push Γ (some (cfEnc (.K (.K m))))) t (cfEnc (cfDrop p m))) : CFM Γ (lam t) (cfEnc (.R p)) := by
  apply MarkedB.abs (cfEnc_ne_z (fun h => by cases h)); intro a b hr; generalize he : cfEnc (.R p) = z at hr
  cases hr with | rBad _ => exact hb | rK2 _ hm => cases CFMark.R.inj (cfEnc_inj he); exact hk _ hm | _ => have := cfEnc_inj he; cases this
theorem cfCF2Lam {Γ f arg r m} (hm : noR m) (hf : CFM (push Γ none) f (cfEnc (.C r))) (harg : CFM (push Γ none) arg (cfEnc (.K (.K m)))) : CFM Γ (lam (app f (app (var 0) arg))) (cfEnc (.CF2 r m)) := by
  have hfW : ∀ a, CFM (push Γ a) f (cfEnc (.C r)) := fun a => cfmWeak hf (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx)
  have haW : ∀ a, CFM (push Γ a) arg (cfEnc (.K (.K m))) := fun a => cfmWeak harg (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx)
  apply MarkedB.abs (cfEnc_ne_z (fun h => by cases h)); intro a b hr; generalize he : cfEnc (.CF2 r m) = z at hr
  cases hr with
  | cfBad _ _ => exact .ap (hfW _) (.cCall r (m := .Bad) trivial) (fun _ h => by cases h; exact .ap (.ref (m := cfEnc .Bad) rfl) .absorb (fun _ h2 => by cases h2))
  | cfK _ _ hx => obtain ⟨rfl, rfl⟩ := CFMark.CF2.inj (cfEnc_inj he); exact .ap (hfW _) (.cCall r hx) (fun _ h => by cases h; exact .ap (.ref (m := cfEnc (.K _)) rfl) (.kUnwrap hx) (fun _ h2 => by cases h2))
  | cfC _ s _ =>
    obtain ⟨rfl, rfl⟩ := CFMark.CF2.inj (cfEnc_inj he)
    have h1 : CFM (push Γ (some (cfEnc (.C s)))) (app (var 0) arg) (cfEnc (cfDrop (s + 1) (.K (.K m)))) := .ap (.ref (m := cfEnc (.C s)) rfl) (.cCall s (m := .K (.K m)) hm) (fun _ h => by cases h; exact haW _)
    have h2 : CFM (push Γ (some (cfEnc (.C s)))) (app f (app (var 0) arg)) (cfEnc (cfDrop (r + 1) (cfDrop (s + 1) (.K (.K m))))) := .ap (hfW _) (.cCall r (noR_cfDrop (s + 1) (m := .K (.K m)) hm)) (fun _ h => by cases h; exact h1)
    rwa [cfDrop_add] at h2
  | cfR _ p _ =>
    obtain ⟨rfl, rfl⟩ := CFMark.CF2.inj (cfEnc_inj he)
    have h1 : CFM (push Γ (some (cfEnc (.R p)))) (app (var 0) arg) (cfEnc (cfDrop p m)) := .ap (.ref (m := cfEnc (.R p)) rfl) (.rK2 p hm) (fun _ h => by cases h; exact haW _)
    have h2 : cfDrop (r + 1 + (p + 2)) (.K (.K m)) = cfDrop (r + 1) (cfDrop p m) := by rw [← cfDrop_add]; rfl
    rw [h2]; exact .ap (hfW _) (.cCall r (noR_cfDrop p hm)) (fun _ h => by cases h; exact h1)
  | _ => have := cfEnc_inj he; cases this
theorem cfCLam {Γ t r} (hb : CFM (push Γ (some (cfEnc .Bad))) t (cfEnc .Bad))
    (hk : ∀ x, noR x → CFM (push Γ (some (cfEnc (.K x)))) t (cfEnc (cfDrop r x)))
    (hc : ∀ s, CFM (push Γ (some (cfEnc (.C s)))) t (cfEnc .Bad))
    (hcf : ∀ r' m, noR m → CFM (push Γ (some (cfEnc (.CF2 r' m)))) t (cfEnc (cfDrop (r + 3 * (r' + 1)) m))) : CFM Γ (lam t) (cfEnc (.C r)) := by
  apply MarkedB.abs (cfEnc_ne_z (fun h => by cases h)); intro a b hr; generalize he : cfEnc (.C r) = z at hr
  cases hr with
  | cCall _ hm =>
    cases CFMark.C.inj (cfEnc_inj he); rename_i m
    cases m with
    | Z | R _ => cases hm
    | Bad => exact hb | K x => exact hk x hm | C s => exact hc s | CF2 r' m => exact hcf r' m hm
  | _ => have := cfEnc_inj he; cases this
inductive CFVal where | bad | c (rv : RLin) | r (pv : RLin) | k (d : Nat) (v : CFVal) | drop (n : RLin) (mid : Nat) | cf2 (rv : RLin) (m : CFVal) deriving DecidableEq
def CFVal.mkK : Nat → CFVal → CFVal | 0, v => v | d, .k d' v => .k (d + d') v | d, v => .k d v
def mkKMark : Nat → CFMark → CFMark | 0, m => m | d + 1, m => .K (mkKMark d m)
theorem mkKMark_add (a b : Nat) (m : CFMark) : mkKMark (a + b) m = mkKMark a (mkKMark b m) := by
  induction a with | zero => simp [mkKMark] | succ a' ih => simp only [Nat.succ_add, mkKMark, ih]
theorem noR_mkKMark (d : Nat) {m : CFMark} (h : noR m) : noR (mkKMark d m) := by induction d with | zero => exact h | succ _ ih => exact ih
def CFVal.eval (ρ : Nat → Nat) (σ : Nat → CFMark) : CFVal → CFMark
  | .bad => .Bad | .c rv => .C (rv.eval ρ - 1) | .r pv => .R (pv.eval ρ - 2)
  | .k d v => mkKMark d (v.eval ρ σ) | .drop n id => cfDrop (n.eval ρ) (σ id) | .cf2 rv m => .CF2 (rv.eval ρ - 1) (m.eval ρ σ)
theorem CFVal.eval_mkK (ρ σ d v) : (CFVal.mkK d v).eval ρ σ = (CFVal.k d v).eval ρ σ := by
  cases d with | zero => rfl | succ d' => cases v with | k d2 v2 => simp only [mkK, eval, mkKMark_add] | _ => rfl
def CFVal.noRVal : CFVal → Bool | .r _ => false | .bad | .c _ | .drop _ _ => true | .k _ v | .cf2 _ v => v.noRVal
theorem CFVal.noR_eval {v : CFVal} (h : v.noRVal = true) {ρ σ} (hσ : ∀ i, noR (σ i)) : noR (v.eval ρ σ) := by
  induction v with
  | bad | c _ => trivial | r _ => cases h | drop n id => exact noR_cfDrop _ (hσ id)
  | cf2 _ _ ih => exact ih h | k d _ ih => exact noR_mkKMark d (ih h)
def CFVal.lt (nvid nmid : Nat) : CFVal → Prop
  | .bad => True | .c rv | .r rv => ∀ x ∈ rv.vs, x < nvid | .k _ v => v.lt nvid nmid
  | .drop n id => (∀ x ∈ n.vs, x < nvid) ∧ id < nmid | .cf2 rv m => (∀ x ∈ rv.vs, x < nvid) ∧ m.lt nvid nmid
theorem CFVal.eval_agree {v : CFVal} {nvid nmid : Nat} (hlt : v.lt nvid nmid) {ρ1 ρ2 σ1 σ2}
    (hρ : ∀ x, x < nvid → ρ1 x = ρ2 x) (hσ : ∀ i, i < nmid → σ1 i = σ2 i) : v.eval ρ1 σ1 = v.eval ρ2 σ2 := by
  induction v with
  | bad => rfl | c rv => simp only [lt] at hlt; simp only [eval, RLin.eval_agree ρ1 ρ2 rv (fun x hx => hρ x (hlt x hx))]
  | r pv => simp only [lt] at hlt; simp only [eval, RLin.eval_agree ρ1 ρ2 pv (fun x hx => hρ x (hlt x hx))]
  | drop n id => simp only [lt] at hlt; simp only [eval, RLin.eval_agree ρ1 ρ2 n (fun x hx => hρ x (hlt.1 x hx)), hσ id hlt.2]
  | cf2 rv m ih => simp only [lt] at hlt; simp only [eval, RLin.eval_agree ρ1 ρ2 rv (fun x hx => hρ x (hlt.1 x hx)), ih hlt.2]
  | k d _ ih => simp only [lt] at hlt; simp only [eval, ih hlt]
def scale3 (r : RLin) : RLin := RLin.add (RLin.scale2 r) r
def cfDropVal : RLin → CFVal → Option CFVal
  | ⟨0, []⟩, v => some v
  | n, .bad => if 1 ≤ n.c then some .bad else none
  | n, .c _ => if 1 ≤ n.c then some .bad else none
  | n, .r _ => if 1 ≤ n.c then some .bad else none
  | n, .drop m id => some (.drop (RLin.add m n) id)
  | n, .k 0 v => cfDropVal n v
  | n, .k (d + 1) v => if 1 ≤ n.c then cfDropVal (subConst n 1) (.k d v) else none
  | n, .cf2 r m => if 1 ≤ n.c && 1 ≤ r.c then cfDropVal (RLin.add (subConst n 1) (scale3 r)) m else none
theorem cfDropVal_sound : ∀ n v w, cfDropVal n v = some w → ∀ ρ σ, w.eval ρ σ = cfDrop (n.eval ρ) (v.eval ρ σ) := by
  intro n v; induction v generalizing n with
  | bad => intro w h ρ σ; cases n with | mk c vs => cases c with
    | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h
    | succ c' => simp [cfDropVal] at h; subst h; simp [CFVal.eval, RLin.eval, Nat.succ_add, cfDrop]
  | c rv => intro w h ρ σ; cases n with | mk c vs => cases c with
    | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h
    | succ c' => simp [cfDropVal] at h; subst h; simp [CFVal.eval, RLin.eval, Nat.succ_add, cfDrop]
  | r pv => intro w h ρ σ; cases n with | mk c vs => cases c with
    | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h
    | succ c' => simp [cfDropVal] at h; subst h; simp [CFVal.eval, RLin.eval, Nat.succ_add, cfDrop]
  | drop m id => intro w h ρ σ; cases n with | mk c vs => cases c with
    | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h; subst h; simp [CFVal.eval, RLin.eval_add, cfDrop_add, Nat.add_comm]
    | succ _ => simp [cfDropVal] at h; subst h; simp [CFVal.eval, RLin.eval_add, cfDrop_add, Nat.add_comm]
  | k d v ih =>
    induction d generalizing n with
    | zero => intro w h ρ σ; cases n with | mk c vs => cases c with
      | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp only [cfDropVal] at h; exact ih _ w h ρ σ
      | succ _ => simp only [cfDropVal] at h; exact ih _ w h ρ σ
    | succ d' ihd => intro w h ρ σ; cases n with | mk c vs => cases c with
      | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h
      | succ c' =>
        simp only [cfDropVal, show 1 ≤ c' + 1 by omega, ↓reduceIte] at h
        have h1 := ihd (subConst ⟨c' + 1, vs⟩ 1) w h ρ σ
        have heq : (RLin.eval ρ ⟨c' + 1, vs⟩) = (subConst ⟨c' + 1, vs⟩ 1).eval ρ + 1 := by simp [subConst, RLin.eval]; omega
        rw [h1, heq]; rfl
  | cf2 r m ih => intro w h ρ σ; cases n with | mk c vs => cases c with
    | zero => cases vs with | nil => simp [cfDropVal] at h; subst h; simp [RLin.eval, cfDrop] | cons _ _ => simp [cfDropVal] at h
    | succ c' =>
      simp only [cfDropVal, show 1 ≤ c' + 1 by omega, decide_true, Bool.true_and] at h; (split at h <;> try (cases h; done)); rename_i hrc
      have h1 := ih _ w h ρ σ
      have heq1 : RLin.eval ρ ⟨c' + 1, vs⟩ = (subConst ⟨c' + 1, vs⟩ 1).eval ρ + 1 := by simp [subConst, RLin.eval]; omega
      have hsc : (scale3 r).eval ρ = 3 * ((r.eval ρ - 1) + 1) := by cases r with | mk rc rvs => simp [scale3, RLin.add, RLin.scale2, RLin.eval, List.map_append, List.sum_append] at hrc ⊢; omega
      rw [h1, heq1]; simp only [CFVal.eval, cfDrop, RLin.eval_add, hsc]
def evalCF : Nat → Nat → Nat → List (Option CFVal) → Term → Option CFVal
  | 0, _, _, _, _ => none
  | fuel + 1, nvid, nmid, env, t => match t with
    | var i => match env[i]? with | some (some v) => some v | _ => none
    | app f a => match evalCF fuel nvid nmid env f with
      | some .bad => some .bad
      | some (.k (d + 1) v) => if v.noRVal then some (CFVal.mkK d v) else none
      | some (.c r) => if 1 ≤ r.c then match evalCF fuel nvid nmid env a with | some va => if va.noRVal then cfDropVal r va else none | none => none else none
      | some (.r p) => if 2 ≤ p.c then match evalCF fuel nvid nmid env a with
          | some .bad => some .bad | some (.k (d + 2) v) => if v.noRVal then cfDropVal (subConst p 2) (CFVal.mkK d v) else none | _ => none
        else none
      | some (.cf2 r m) => if 1 ≤ r.c && m.noRVal then match evalCF fuel nvid nmid env a with
          | some .bad => some .bad
          | some (.k (d + 1) v) => if v.noRVal then cfDropVal r (CFVal.mkK d v) else none
          | some (.c s) => if 1 ≤ s.c then cfDropVal (RLin.add r s) (CFVal.mkK 2 m) else none
          | some (.r p) => if 2 ≤ p.c then cfDropVal (RLin.add r p) (CFVal.mkK 2 m) else none
          | _ => none
        else none
      | _ => none
    | lam body =>
      let cf2Opt : Option CFVal := match body with
        | app f (app (var 0) arg) => match evalCF fuel nvid nmid (none :: env) f, evalCF fuel nvid nmid (none :: env) arg with
          | some (.c r), some .bad => if 1 ≤ r.c then some (.cf2 r .bad) else none
          | some (.c r), some (.k (d + 2) m) => if 1 ≤ r.c && m.noRVal then some (.cf2 r (CFVal.mkK d m)) else none | _, _ => none
        | _ => none
      match cf2Opt with
      | some v => some v
      | none => match evalCF fuel nvid nmid (none :: env) body with
        | some .bad => some .bad
        | some v => if v.noRVal then some (CFVal.mkK 1 v) else none
        | none =>
          let rs := env.filterMap fun o => match o with | some (.c r) => some r | some (.cf2 r _) => some r | _ => none
          let rCands : List RLin := rs.map (·.addConst 2)
          let rpRes := firstSome (fun p =>
            if 2 ≤ p.c && p.vs.all (· < nvid) &&
               evalCF fuel nvid nmid (some .bad :: env) body == some .bad &&
               evalCF fuel nvid (nmid + 1) (some (.k 2 (.drop (RLin.const 0) nmid)) :: env) body == some (.drop (subConst p 2) nmid)
            then some (.r p) else none) rCands
          match rpRes with
          | some v => some v
          | none =>
            let cCands : List RLin := ([RLin.const 1, RLin.const 2] ++ rs.flatMap fun r => let r2 := RLin.scale2 r; let r4 := RLin.scale2 r2; [r, subConst r4 2]).eraseDups
            firstSome (fun R =>
              let ok := 1 ≤ R.c && R.vs.all (· < nvid) &&
                evalCF fuel nvid nmid (some .bad :: env) body == some .bad &&
                evalCF fuel nvid (nmid + 1) (some (.k 1 (.drop (RLin.const 0) nmid)) :: env) body == some (.drop (subConst R 1) nmid) &&
                evalCF fuel (nvid + 1) nmid (some (.c ⟨1, [nvid]⟩) :: env) body == some .bad &&
                (let rcf := evalCF fuel (nvid + 1) (nmid + 1) (some (.cf2 ⟨1, [nvid]⟩ (.drop (RLin.const 0) nmid)) :: env) body
                 rcf == some .bad || rcf == some (.drop (RLin.add (subConst R 1) (scale3 ⟨1, [nvid]⟩)) nmid))
              if ok then some (.c R) else none) cCands
theorem evalCF_sound : ∀ fuel nvid nmid env t v, evalCF fuel nvid nmid env t = some v →
    (∀ (i : Nat) (fv : CFVal), env[i]? = some (some fv) → fv.lt nvid nmid) →
    ∀ ρ σ Γ, (∀ i, noR (σ i)) → (∀ (i : Nat) (fv : CFVal), env[i]? = some (some fv) → Γ i (cfEnc (fv.eval ρ σ))) → CFM Γ t (cfEnc (v.eval ρ σ)) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ _ h; simp [evalCF] at h | succ fuel ih =>
  intro nvid nmid env t v h henvLt ρ σ Γ hσ henv; cases t with
  | var i => simp only [evalCF] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some fv => simp [hi] at h; subst h; exact .ref (henv i fv hi)
  | app f a =>
    simp only [evalCF] at h; cases hf : evalCF fuel nvid nmid env f with | none => simp [hf] at h | some fv =>
      have mf := ih nvid nmid env f fv hf henvLt ρ σ Γ hσ henv; cases fv with
      | bad => simp [hf] at h; subst h; exact .ap mf .absorb (fun _ hm => by cases hm)
      | drop _ _ => simp [hf] at h
      | k d kv => cases d with | zero => simp [hf] at h | succ d' =>
        simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hnr; cases Option.some.inj h
        have hnr' : noR ((CFVal.k d' kv).eval ρ σ) := CFVal.noR_eval (v := .k d' kv) hnr hσ
        simpa [CFVal.eval_mkK] using (.ap mf (.kUnwrap hnr') (fun _ hm => by cases hm))
      | c rf =>
        simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hrc
        have hrpos : 1 ≤ rf.eval ρ := by cases rf with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
        cases ha : evalCF fuel nvid nmid env a with | none => simp [ha] at h | some va =>
          simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hnr
          have ma := ih nvid nmid env a va ha henvLt ρ σ Γ hσ henv; have hdw := cfDropVal_sound rf va v h ρ σ
          rw [hdw, show rf.eval ρ = (rf.eval ρ - 1) + 1 by omega]; exact .ap mf (.cCall (rf.eval ρ - 1) (CFVal.noR_eval hnr hσ)) (fun _ hm => by cases hm; exact ma)
      | r rp =>
        simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hpc
        have hp2 : 2 ≤ rp.eval ρ := by cases rp with | mk c vs => simp [RLin.eval] at hpc ⊢; omega
        cases ha : evalCF fuel nvid nmid env a with | none => simp [ha] at h | some va =>
          have ma := ih nvid nmid env a va ha henvLt ρ σ Γ hσ henv; cases va with
          | bad => simp [ha] at h; subst h; exact .ap mf (.rBad (rp.eval ρ - 2)) (fun _ hm => by cases hm; exact ma)
          | k d kv => cases d with | zero => simp [ha] at h | succ d1 => cases d1 with | zero => simp [ha] at h | succ d' =>
            simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hnr
            have hsc : (subConst rp 2).eval ρ = rp.eval ρ - 2 := by cases rp with | mk c vs => simp [subConst, RLin.eval] at hpc ⊢; omega
            rw [cfDropVal_sound (subConst rp 2) (CFVal.mkK d' kv) v h ρ σ, hsc, CFVal.eval_mkK]; exact .ap mf (.rK2 (rp.eval ρ - 2) (CFVal.noR_eval (v := .k d' kv) hnr hσ)) (fun _ hm => by cases hm; exact ma)
          | _ => simp [ha] at h
      | cf2 rf mv =>
        simp only [hf] at h; (split at h <;> try (cases h; done)); rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hrpos : 1 ≤ rf.eval ρ := by cases rf with | mk c vs => simp [RLin.eval] at hcond ⊢; omega
        have hmnr : noR (mv.eval ρ σ) := CFVal.noR_eval hcond.2 hσ; have heqr : (rf.eval ρ - 1) + 1 = rf.eval ρ := by omega
        cases ha : evalCF fuel nvid nmid env a with | none => simp [ha] at h | some va =>
          have ma := ih nvid nmid env a va ha henvLt ρ σ Γ hσ henv; cases va with
          | bad => simp [ha] at h; subst h; exact .ap mf (.cfBad (rf.eval ρ - 1) hmnr) (fun _ hm => by cases hm; exact ma)
          | k d kv => cases d with | zero => simp [ha] at h | succ d' =>
            simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hnr
            rw [cfDropVal_sound rf (CFVal.mkK d' kv) v h ρ σ, CFVal.eval_mkK, ← heqr]; exact .ap mf (.cfK (rf.eval ρ - 1) hmnr (CFVal.noR_eval (v := .k d' kv) hnr hσ)) (fun _ hm => by cases hm; exact ma)
          | c sv =>
            simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hsc
            have hspos : 1 ≤ sv.eval ρ := by cases sv with | mk c vs => simp [RLin.eval] at hsc ⊢; omega
            rw [cfDropVal_sound (RLin.add rf sv) (CFVal.mkK 2 mv) v h ρ σ, CFVal.eval_mkK, RLin.eval_add, ← heqr, show sv.eval ρ = (sv.eval ρ - 1) + 1 by omega]; exact .ap mf (.cfC (rf.eval ρ - 1) (sv.eval ρ - 1) hmnr) (fun _ hm => by cases hm; exact ma)
          | r pv =>
            simp only [ha] at h; (split at h <;> try (cases h; done)); rename_i hpc
            have hp2 : 2 ≤ pv.eval ρ := by cases pv with | mk c vs => simp [RLin.eval] at hpc ⊢; omega
            rw [cfDropVal_sound (RLin.add rf pv) (CFVal.mkK 2 mv) v h ρ σ, CFVal.eval_mkK, RLin.eval_add, ← heqr, show pv.eval ρ = (pv.eval ρ - 2) + 2 by omega]; exact .ap mf (.cfR (rf.eval ρ - 1) (pv.eval ρ - 2) hmnr) (fun _ hm => by cases hm; exact ma)
          | _ => simp [ha] at h
  | lam body =>
    have hNone : ∀ u v', evalCF fuel nvid nmid (none :: env) u = some v' → CFM (push Γ none) u (cfEnc (v'.eval ρ σ)) := fun u v' hu =>
      ih nvid nmid (none :: env) u v' hu (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henvLt i fv hi) ρ σ (push Γ none) hσ (fun i fv hi => by cases i with | zero => cases hi | succ i => exact henv i fv hi)
    simp only [evalCF] at h; split at h
    · rename_i v2 hcf2; cases Option.some.inj h
      cases body with | var _ | lam _ => simp at hcf2 | app f1 a1 => cases a1 with | var _ | lam _ => simp at hcf2 | app f2 arg => cases f2 with | lam _ | app _ _ => simp at hcf2 | var j => cases j with
      | succ _ => simp at hcf2
      | zero =>
        simp only at hcf2; cases hf : evalCF fuel nvid nmid (none :: env) f1 with | none => simp [hf] at hcf2 | some fv => cases fv with
        | c r => cases harg : evalCF fuel nvid nmid (none :: env) arg with | none => simp [hf, harg] at hcf2 | some av => cases av with
          | bad => simp only [hf, harg] at hcf2; (split at hcf2 <;> try (cases hcf2; done)); cases Option.some.inj hcf2; exact cfCF2Lam (m := .Bad) trivial (hNone _ _ hf) (.sub (hNone _ _ harg) (Or.inr ⟨rfl, cfEnc_ne_z (fun h => by cases h)⟩))
          | k d mv => cases d with | zero => simp [hf, harg] at hcf2 | succ d1 => cases d1 with | zero => simp [hf, harg] at hcf2 | succ d' =>
            simp only [hf, harg] at hcf2; (split at hcf2 <;> try (cases hcf2; done)); rename_i hcond; cases Option.some.inj hcf2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            simpa [CFVal.eval, CFVal.eval_mkK] using cfCF2Lam (CFVal.noR_eval (v := .k d' mv) hcond.2 hσ) (hNone _ _ hf) (hNone _ _ harg)
          | _ => simp [hf, harg] at hcf2
        | _ => simp [hf] at hcf2
    · cases h0 : evalCF fuel nvid nmid (none :: env) body with
      | some bv =>
        have sub := hNone _ _ h0; cases bv with
        | bad => simp [h0] at h; subst h; exact cfQuiet sub
        | _ => simp only [h0] at h; (split at h <;> try (cases h; done)); rename_i hnr; cases Option.some.inj h; simpa [CFVal.eval_mkK, CFVal.eval, mkKMark] using cfKWrap (CFVal.noR_eval hnr hσ) sub
      | none =>
        simp only [h0] at h
        have hltUp : ∀ {fv : CFVal} {dv dm : Nat}, fv.lt nvid nmid → fv.lt (nvid + dv) (nmid + dm) := fun {fv} {dv} {dm} hlt => by
          induction fv with | bad => trivial | c _ | r _ => intro x hx; have := hlt x hx; omega | k _ _ ihv => exact ihv hlt | drop _ _ => exact ⟨fun x hx => by have := hlt.1 x hx; omega, by have := hlt.2; omega⟩ | cf2 _ _ ihv => exact ⟨fun x hx => by have := hlt.1 x hx; omega, ihv hlt.2⟩
        split at h
        · rename_i vr hrp; cases Option.some.inj h
          obtain ⟨p, _, hp⟩ := firstSome_mem hrp; (split at hp <;> try (cases hp; done)); rename_i hok; cases Option.some.inj hp
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
          obtain ⟨⟨⟨hp2, _⟩, hb⟩, hk⟩ := hok
          have hmB := ih nvid nmid _ body .bad hb (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ σ (push Γ (some (cfEnc .Bad))) hσ (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi)
          exact cfRLam hmB fun m hm => by
            let σ' : Nat → CFMark := fun j => if j = nmid then m else σ j
            have hσ' : ∀ j, noR (σ' j) := fun j => by by_cases hj : j = nmid; subst hj; simpa [σ'] using hm; simpa [σ', hj] using hσ j
            have hsub := ih nvid (nmid + 1) _ body (.drop (subConst p 2) nmid) hk
              (fun i fv hi => by cases i with | zero => cases hi; exact ⟨(fun _ hx => by cases hx), Nat.lt_succ_self _⟩ | succ i => exact hltUp (dv := 0) (dm := 1) (henvLt i fv hi))
              ρ σ' (push Γ (some (cfEnc (.K (.K m))))) hσ'
              (fun i fv hi => by cases i with | zero => cases hi; simp [push, CFVal.eval, mkKMark, RLin.const, RLin.eval, cfDrop, σ'] | succ i => rw [push, CFVal.eval_agree (ρ2 := ρ) (σ2 := σ) (henvLt i fv hi) (fun _ _ => rfl) (fun j hj => by simp [σ', show j ≠ nmid by omega])]; exact henv i fv hi)
            have hsc : (subConst p 2).eval ρ = p.eval ρ - 2 := by cases p with | mk c vs => simp [subConst, RLin.eval] at hp2 ⊢; omega
            simpa [CFVal.eval, hsc, σ'] using hsub
        · obtain ⟨R, _, hR⟩ := firstSome_mem h; (split at hR <;> try (cases hR; done)); rename_i hok; cases Option.some.inj hR
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
          obtain ⟨⟨⟨⟨⟨hRc, hRV⟩, hb⟩, hk⟩, hc⟩, hcf⟩ := hok
          have hmB := ih nvid nmid _ body .bad hb (fun i fv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i fv hi) ρ σ (push Γ (some (cfEnc .Bad))) hσ (fun i fv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i fv hi)
          have hscR : (subConst R 1).eval ρ = R.eval ρ - 1 := by cases R with | mk c vs => simp [subConst, RLin.eval] at hRc ⊢; omega
          exact cfCLam hmB
            (fun x hx => by
              let σ' : Nat → CFMark := fun j => if j = nmid then x else σ j
              have hσ' : ∀ j, noR (σ' j) := fun j => by by_cases hj : j = nmid; subst hj; simpa [σ'] using hx; simpa [σ', hj] using hσ j
              have hsub := ih nvid (nmid + 1) _ body (.drop (subConst R 1) nmid) hk
                (fun i fv hi => by cases i with | zero => cases hi; exact ⟨(fun _ hx => by cases hx), Nat.lt_succ_self _⟩ | succ i => exact hltUp (dv := 0) (dm := 1) (henvLt i fv hi))
                ρ σ' (push Γ (some (cfEnc (.K x)))) hσ'
                (fun i fv hi => by cases i with | zero => cases hi; simp [push, CFVal.eval, mkKMark, RLin.const, RLin.eval, cfDrop, σ'] | succ i => rw [push, CFVal.eval_agree (ρ2 := ρ) (σ2 := σ) (henvLt i fv hi) (fun _ _ => rfl) (fun j hj => by simp [σ', show j ≠ nmid by omega])]; exact henv i fv hi)
              simpa [CFVal.eval, hscR, σ'] using hsub)
            (fun s => by
              let ρ' : Nat → Nat := fun j => if j = nvid then s else ρ j
              exact ih (nvid + 1) nmid _ body .bad hc
                (fun i fv hi => by cases i with | zero => cases hi; intro y hy; simp at hy; omega | succ i => exact hltUp (dv := 1) (dm := 0) (henvLt i fv hi))
                ρ' σ (push Γ (some (cfEnc (.C s)))) hσ
                (fun i fv hi => by cases i with | zero => cases hi; simp [push, CFVal.eval, RLin.eval, ρ'] | succ i => rw [push, CFVal.eval_agree (ρ2 := ρ) (σ2 := σ) (henvLt i fv hi) (fun j hj => by simp [ρ', show j ≠ nvid by omega]) (fun _ _ => rfl)]; exact henv i fv hi))
            (fun r' m hm => by
              let ρ' : Nat → Nat := fun j => if j = nvid then r' else ρ j
              let σ' : Nat → CFMark := fun j => if j = nmid then m else σ j
              have hσ' : ∀ j, noR (σ' j) := fun j => by by_cases hj : j = nmid; subst hj; simpa [σ'] using hm; simpa [σ', hj] using hσ j
              have henvLt' : ∀ (i : Nat) (fv : CFVal), (some (.cf2 ⟨1, [nvid]⟩ (.drop (RLin.const 0) nmid)) :: env)[i]? = some (some fv) → fv.lt (nvid + 1) (nmid + 1) := fun i fv hi => by
                cases i with | zero => cases hi; exact ⟨(fun y hy => by simp at hy; omega), ⟨(fun _ hy => by cases hy), Nat.lt_succ_self _⟩⟩ | succ i => exact hltUp (dv := 1) (dm := 1) (henvLt i fv hi)
              have henv' : ∀ (i : Nat) (fv : CFVal), (some (.cf2 ⟨1, [nvid]⟩ (.drop (RLin.const 0) nmid)) :: env)[i]? = some (some fv) → push Γ (some (cfEnc (.CF2 r' m))) i (cfEnc (fv.eval ρ' σ')) := fun i fv hi => by
                cases i with | zero => cases hi; simp [push, CFVal.eval, RLin.const, RLin.eval, cfDrop, ρ', σ'] | succ i => rw [push, CFVal.eval_agree (ρ2 := ρ) (σ2 := σ) (henvLt i fv hi) (fun j hj => by simp [ρ', show j ≠ nvid by omega]) (fun j hj => by simp [σ', show j ≠ nmid by omega])]; exact henv i fv hi
              rcases hcf with hcfB | hcfD
              · exact .sub (ih (nvid + 1) (nmid + 1) _ body .bad hcfB henvLt' ρ' σ' _ hσ' henv') (Or.inr ⟨rfl, cfEnc_ne_z (noR_ne_z (noR_cfDrop _ hm))⟩)
              · have hsub := ih (nvid + 1) (nmid + 1) _ body _ hcfD henvLt' ρ' σ' _ hσ' henv'
                have hagR : (subConst R 1).eval ρ' = R.eval ρ - 1 := by rw [RLin.eval_agree ρ' ρ (subConst R 1) (fun x hx => by have : x < nvid := hRV x hx; simp [ρ', show x ≠ nvid by omega])]; exact hscR
                have hsc3 : (scale3 ⟨1, [nvid]⟩).eval ρ' = 3 * (r' + 1) := by simp [scale3, RLin.add, RLin.scale2, RLin.eval, ρ']; omega
                simpa [CFVal.eval, RLin.eval_add, hagR, hsc3, σ'] using hsub)
theorem cfStripExtra {Γ t u n} (h : stripExtra n t = some u) (hu : CFM Γ u 1) : CFM Γ t 1 := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) .absorb (fun _ hm => by cases hm) | _ => cases h
def verifyC (t : Term) (pre : List Path) (lams extra : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hg : evalCF 32 0 0 [] w = some .bad then
        have hw1 : CFM initial w 1 := evalCF_sound 32 0 0 [] w .bad hg (fun _ _ h => by simp at h) (fun _ => 0) (fun _ => .Bad) initial (fun _ => trivial) (fun _ _ h => by simp at h)
        return ⟨backwards hw (stripLams_bad hl (noNormalFormB safeB_CF preSafeB_CF rfl (cfStripExtra he hw1)))⟩
      else none

-- ============================================================================
-- Unified `verifyTowers2Term`, `checkLine`, `verifyBlcTowers2Line`, `audit`
-- ============================================================================
/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BT2`. -/
def verifyTowers2Term (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | ["M", pre, ls, es, ps, qs] => do verifyM t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← ps.toNat?) (← qs.toNat?)
  | ["F", pre, ls, es, _] => do verifyF t (← parseSteps pre) (← ls.toNat?) (← es.toNat?)
  | ["C", pre, ls, es, _] => do verifyC t (← parseSteps pre) (← ls.toNat?) (← es.toNat?)
  | _ => none
/-- Verify `M <lid> <pre|-> <lams> <extra> <p> <q>`, `F <lid> <pre|-> <lams> <extra> flip`, or `C <lid> <pre|-> <lams> <extra> cf`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest => let n ← ns.toNat?; match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyTowers2Term t (tag :: rest); return ⟨n, t, dec, h⟩
  | _ => none
/-- BLC line verifier for `BT2 <M|F|C> <bits> ...` parameterized by a BLC parser (e.g. `BlcVerify.parseBlc`). -/
def verifyBlcTowers2Line (parseBlc : String → Option Term) (line : String) : Option (PLift (∃ bits t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match line.trimAscii.toString.splitOn " " with
  | "BT2" :: tag :: bits :: rest => match dec : parseBlc bits with | none => none | some t => let ⟨h⟩ ← verifyTowers2Term t (tag :: rest); return ⟨bits, t, dec, h⟩
  | _ => none
#guard (checkLine "M 112762809 - 0 0 1 1").isSome
#guard (checkLine "M 182216745 - 0 0 1 1").isSome
#guard (checkLine "M 170740665 - 0 0 1 1").isSome
#guard (checkLine "M 183057849 - 0 0 1 1").isSome
#guard (checkLine "F 182655441 r 0 0 flip").isSome
#guard (checkLine "C 165275433 r 0 0 cf").isSome
#guard (checkLine "M 0 - 0 0 1 1").isNone
#guard (checkLine "M 21185 - 0 0 1 1").isNone
#guard (checkLine "F 21185 - 0 0 flip").isNone
#guard (checkLine "C 21185 - 0 0 cf").isNone
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  if expected == 0 then throw (IO.userError "Towers2 audit requires expected > 0")
  let mut prev : Option Nat := none
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"Towers2 certificate rejected at line {count}")
    if let some p := prev then
      if lid == p then throw (IO.userError s!"Duplicate Towers2 LID {lid} at line {count}")
      if lid < p then throw (IO.userError s!"Unsorted Towers2 LID {lid} after {p} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"Towers2 count exceeded {expected} at line {count}")
    prev := some lid
  unless count == expected do throw (IO.userError s!"Expected {expected} Towers2 certs, read {count}")
  IO.println s!"Verified {count} Towers2 divergences"
end Limb.Theory.Towers2
