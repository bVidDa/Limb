import OmegaCore
import OmegaNormVerify

/-!
Formal Lean 4 verification of Limb v0.8.0's `R_v7` divergent grammar (`omega_div.rs`):
1. Clean, non-overloaded `Trap.Safe` marking table `rDivRows` (`R_v7`, 136 rows) certified via `decide`.
2. Factored `hasRow` / `apS` / `apN` / `ap61` / `row*_cases` and confluence-lifted `HasMark`.
3. Certified `R_v7` combinator & self-application families:
   - `I_17`/`I_12`/`I_7` (`(17,17,17)`, `(37,17,17)`), `K_7`/`K_59`, `M2` (`2`),
   - `M2_sym` (`37` + `56` + `(37, some 9, 1)` + `(37, some 0, 0)`), `m38`/`m40` (`38`/`39`/`40`),
   - `I`-absorbing `M2_I` & `f_55` (`54`/`55`), `K`-self-application `M2_kself` (`57`/`58`/`59`),
   - `D4`/`D7` `f_62 × g_60` & `g_60 × g_61` (`60`/`61`/`62`),
   - `D5`/`D7` 3D `InB2_2v`, `m2_open`, `M44` (`44`), `m3d` (`42`),
   - `D7` `I`-guarded `Delta` `m63` (`63`, `t1`/`t2`/`t3`),
   - 2D `InB2U0` & 2D `InB2Top` (`M2t`, mark `9`).
4. 3-tier `InDiv` (`dh_nf` / `dh_sh` / `dh_u0` / `dtr` / `dto`), `div_mark_sound`, and `dtop_divergent`.
-/
namespace Limb.OmegaVerify
open Limb.Trap Limb.Trap.Term

/-! ### Part 1: Clean, Non-Overloaded `Trap.Safe` Marking Table `R_v7` (136 Rows) -/

/-- Exact `R_v7` marking table matching `crates/limb-ait/src/omega_div.rs`.
    Marks `2` (`M2`) and `17` (`I_17`) are never overloaded. -/
def rDivRows : List Row :=
  [ (0, none, 0), (0, some 1, 1), (0, some 1, 6), (1, some 0, 1), (6, none, 6), (6, none, 1),
    (18, none, 0), (19, some 0, 0),
    (3, some 6, 6), (3, some 6, 1), (4, none, 3), (24, some 3, 4), (25, some 3, 3), (26, none, 25),
    (7, some 1, 1), (8, none, 7), (27, some 7, 8), (28, some 7, 7), (29, none, 28),
    (12, some 6, 6), (12, some 1, 1), (13, none, 12), (31, some 12, 13), (32, some 12, 12), (33, none, 32),
    (14, none, 1), (15, some 1, 14), (16, none, 6), (30, some 6, 16),
    (2, some 2, 6), (2, some 2, 1), (2, some 6, 6), (2, some 6, 1),
    (5, none, 2), (20, some 2, 5), (36, some 5, 5),
    (17, some 2, 2), (17, some 37, 37), (17, some 54, 54), (17, some 57, 57),
    (17, some 60, 60), (17, some 62, 62), (17, some 17, 17), (17, some 44, 44),
    (17, some 63, 63), (17, some 6, 6), (17, some 1, 1),
    (21, none, 17), (34, some 17, 17), (35, some 17, 21),
    (9, some 2, 1), (9, some 9, 1), (9, some 6, 1),
    (10, none, 9), (11, some 9, 10), (22, some 9, 9), (23, none, 22),
    (37, some 5, 2), (37, some 2, 6), (37, some 2, 1), (37, some 6, 6), (37, some 6, 1),
    (37, some 9, 1), (37, some 56, 37), (56, none, 37),
    (37, some 17, 17), (37, some 0, 0),
    (37, some 37, 6), (37, some 37, 1), (37, some 38, 6), (37, some 38, 1),
    (37, some 57, 6), (37, some 57, 1), (37, some 63, 6), (37, some 63, 1),
    (38, some 37, 6), (38, some 37, 1), (38, some 38, 6), (38, some 38, 1),
    (38, some 39, 38), (38, some 57, 6), (38, some 57, 1),
    (39, none, 38), (40, some 37, 6), (40, some 37, 1),
    (42, some 3, 6), (42, some 3, 1), (43, some 7, 1),
    (44, some 2, 2), (44, some 6, 2),
    (45, some 2, 2), (45, some 3, 3), (45, some 6, 6), (45, some 6, 1),
    (46, some 17, 6), (46, some 17, 1), (47, some 12, 6), (47, some 12, 1),
    (48, some 5, 6), (48, some 5, 1), (49, some 20, 6), (49, some 20, 1),
    (50, some 18, 6), (50, some 18, 1), (51, some 19, 6), (51, some 19, 1),
    (54, some 17, 2), (54, some 2, 6), (54, some 2, 1),
    (54, some 6, 6), (54, some 6, 1), (54, some 54, 6), (54, some 54, 1),
    (55, some 54, 6), (55, some 54, 1),
    (57, some 57, 6), (57, some 57, 1), (57, some 58, 57),
    (57, some 37, 6), (57, some 37, 1), (57, some 38, 6), (57, some 38, 1),
    (58, none, 57), (59, some 57, 58), (59, some 37, 56), (59, some 38, 39),
    (60, some 61, 6), (60, some 61, 1), (61, none, 60),
    (62, some 60, 6), (62, some 60, 1),
    (63, some 63, 6), (63, some 63, 1), (63, some 37, 6), (63, some 37, 1),
    (63, some 17, 17) ]

def safeRows (rows : List Row) : Bool :=
  rows.contains (1, some 0, 1) &&
  rows.all fun (f, a, b) => f != 0 || b == 0 || a == some 1

theorem safeRows_sound {rows : List Row} (h : safeRows rows = true) :
    Safe (Present rows) := by
  rw [safeRows, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨one, zero⟩ := h
  constructor
  · intro a b mem; simpa using zero (0, a, b) mem
  · exact List.mem_of_elem_eq_true one

theorem rDiv_safe : Safe (Present rDivRows) :=
  safeRows_sound (by decide)

/-! ### Part 2: `HasMark`, Environment Monotonicity, and Factored Row Helpers -/

/-- Confluence-lifted `Marked` invariant over `Present rDivRows`. -/
def HasMark (Γ : Env) (t : Term) (m : Nat) : Prop :=
  ∃ u, Steps t u ∧ Marked (Present rDivRows) Γ u m

theorem HasMark.ofMarked (h : Marked (Present rDivRows) Γ t m) : HasMark Γ t m := ⟨t, .refl, h⟩

theorem HasMark.steps {t u : Term} (s : Steps t u) (h : HasMark Γ u m) : HasMark Γ t m :=
  let ⟨v, sv, mv⟩ := h; ⟨v, s.trans sv, mv⟩

/-- β-lifted identity `Lam(App(I, Var 0))` preserves any `HasMark` in 2 β-steps. -/
theorem HasMark.app_li_v0 (h : HasMark Γ x m) :
    HasMark Γ (app (lam (app combI (var 0))) x) m := by
  have s1 : Beta (app (lam (app combI (var 0))) x) (app combI x) := by
    have r : Beta (app (lam (app combI (var 0))) x) (subst 0 x (app combI (var 0))) := .root
    simpa [combI, subst] using r
  exact h.steps (.next s1 (.next .root .refl))

/-- `L3_xy = Lam(Lam(App(Var 1, Var 0)))` preserves any non-zero function mark via 1 β-step. -/
theorem HasMark.app_l3xy {m : Nat} (hm : m ≠ 0) (hf : HasMark Γ f m) :
    HasMark Γ (app combL3xy f) m := by
  obtain ⟨u, su, mu⟩ := hf
  have s1 : Steps (app combL3xy f) (lam (app (lift 0 u) (var 0))) :=
    (steps_app .refl su).trans (.next .root .refl)
  refine ⟨lam (app (lift 0 u) (var 0)), s1, .abs hm fun a b r => ?_⟩
  have mu' : Marked (Present rDivRows) (push Γ a) (lift 0 u) m :=
    mu.weaken (fun i k hi => hi)
  exact .ap mu' r (fun _ e => .ref e)

theorem marked_mono {R : Rule} {Γ Δ : Env} (h : Marked R Γ t m)
    (sub : ∀ i k, Γ i k → Δ i k) : Marked R Δ t m := by
  induction h generalizing Δ with
  | ref hi => exact .ref (sub _ _ hi)
  | ap _ r _ il ir => exact .ap (il sub) r (fun k e => ir k e sub)
  | abs nz _ ih =>
    refine .abs nz fun a b r => ih a b r fun i k hi => ?_
    cases i with | zero => exact hi | succ i => exact sub i k hi

theorem HasMark.mono (h : HasMark Γ t m) (sub : ∀ i k, Γ i k → Δ i k) : HasMark Δ t m :=
  let ⟨u, s, mu⟩ := h; ⟨u, s, marked_mono mu sub⟩

theorem hasRow {f : Nat} {a : Option Nat} {b : Nat}
    (h : rDivRows.contains (f, a, b) = true) : Present rDivRows f a b :=
  List.mem_of_elem_eq_true h

theorem HasMark.ap (hf : HasMark Γ f fm) (hr : Present rDivRows fm a b)
    (ha : ∀ m, a = some m → HasMark Γ x m) : HasMark Γ (app f x) b := by
  obtain ⟨f', sf, mf⟩ := hf
  cases a with
  | none => exact ⟨app f' x, steps_app sf .refl, .ap mf hr (fun _ e => by cases e)⟩
  | some m =>
    obtain ⟨x', sx, mx⟩ := ha m rfl
    exact ⟨app f' x', steps_app sf sx, .ap mf hr (fun _ e => Option.some.inj e ▸ mx)⟩

private theorem mkApS {Γ : Env} {f x : Term} {fm am b : Nat}
    (hf : Marked (Present rDivRows) Γ f fm) (ha : Marked (Present rDivRows) Γ x am)
    (hr : rDivRows.contains (fm, some am, b) = true) : Marked (Present rDivRows) Γ (app f x) b :=
  .ap hf (hasRow hr) (fun _ e => Option.some.inj e ▸ ha)

private theorem mkApN {Γ : Env} {f x : Term} {fm b : Nat}
    (hf : Marked (Present rDivRows) Γ f fm) (hr : rDivRows.contains (fm, none, b) = true) :
    Marked (Present rDivRows) Γ (app f x) b :=
  .ap hf (hasRow hr) (fun _ e => by cases e)

private theorem HasMark.apS (hf : HasMark Γ f fm) (ha : HasMark Γ x am)
    (hr : rDivRows.contains (fm, some am, b) = true) : HasMark Γ (app f x) b :=
  hf.ap (hasRow hr) (fun _ e => Option.some.inj e ▸ ha)

private theorem HasMark.apN (hf : HasMark Γ f fm)
    (hr : rDivRows.contains (fm, none, b) = true) : HasMark Γ (app f x) b :=
  hf.ap (hasRow hr) (fun _ e => by cases e)

private theorem HasMark.ap61 (hf : HasMark Γ f fm) (ha : HasMark Γ x am)
    (h6 : rDivRows.contains (fm, some am, 6) = true)
    (h1 : rDivRows.contains (fm, some am, 1) = true) :
    HasMark Γ (app f x) 6 ∧ HasMark Γ (app f x) 1 :=
  ⟨hf.apS ha h6, hf.apS ha h1⟩

private theorem HasMark.apN61 (hf : HasMark Γ f 6) :
    HasMark Γ (app f x) 6 ∧ HasMark Γ (app f x) 1 :=
  ⟨hf.apN (by decide), hf.apN (by decide)⟩

theorem NeutralNormal.marked0 (h : NeutralNormal t) (h0 : ∀ i, Γ i 0) :
    Marked (Present rDivRows) Γ t 0 := by
  induction h with
  | var i => exact .ref (h0 i)
  | app _ _ ih => exact mkApN ih (by decide)

theorem HasNeutralNF.hasMark0 (h : HasNeutralNF t) (h0 : ∀ i, Γ i 0) : HasMark Γ t 0 :=
  let ⟨v, s, nv⟩ := h; ⟨v, s, nv.marked0 h0⟩

theorem NeutralNormal.marked0_no0 (h : NeutralNormal t) (hn0 : ¬ FreeIn 0 t)
    (h0 : ∀ i, 0 < i → Γ i 0) : Marked (Present rDivRows) Γ t 0 := by
  induction h with
  | var i => exact .ref (h0 i (Nat.pos_of_ne_zero fun e => hn0 e))
  | app _ _ ih => exact mkApN (ih fun p => hn0 (.inl p)) (by decide)

theorem HasNeutralNF.hasMark0_no0 (h : HasNeutralNF t) (hn0 : ¬ FreeIn 0 t)
    (h0 : ∀ i, 0 < i → Γ i 0) : HasMark Γ t 0 := by
  obtain ⟨v, sv, nv⟩ := h
  exact ⟨v, sv, nv.marked0_no0 (fun p => hn0 (steps_freeIn sv p)) h0⟩

theorem HasMark.divergent (h : HasMark initial t 1) : ¬ HasNormalForm t := by
  obtain ⟨u, s, mu⟩ := h; exact backwards s (noNormalForm rDiv_safe mu)

def EnvNone : Env := fun _ _ => False
def Var0None (Γ : Env) : Prop := ∀ i, 0 < i → Γ i 0
def AllZero (Γ : Env) : Prop := Ordinary Γ ∧ ∀ i, Γ i 0

theorem AllZero.initial : AllZero initial := ⟨fun _ _ h => h, fun _ => rfl⟩

theorem AllZero.under (h : AllZero Γ) : AllZero (push Γ (some 0)) :=
  ⟨h.1.under, fun i => match i with | 0 => rfl | i + 1 => h.2 i⟩

theorem AllZero.push_none (h : AllZero Γ) : Var0None (push Γ none) :=
  fun i hi => match i with | 0 => False.elim (Nat.lt_irrefl 0 hi) | j + 1 => h.2 j

theorem row_mem_abs {m : Nat} {p : Option Nat → Nat → Bool}
    (h : rDivRows.all (fun (f, a, b) => f != m || p a b) = true)
    (a : Option Nat) (b : Nat) (r : Present rDivRows m a b) : p a b = true := by
  rw [List.all_eq_true] at h
  have hr := h (m, a, b) r; simp only [bne_self_eq_false, Bool.false_or] at hr; exact hr

private theorem row1_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 1 a b) :
    a = some 0 ∧ b = 1 := by
  have h := row_mem_abs (m := 1) (p := fun a b => a == some 0 && b == 1) (by decide) a b r
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h

private theorem row2_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 2 a b) :
    (a = some 2 ∨ a = some 6) ∧ (b = 6 ∨ b = 1) := by
  have h := row_mem_abs (m := 2)
    (p := fun a b => (a == some 2 || a == some 6) && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem row6_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 6 a b) :
    a = none ∧ (b = 6 ∨ b = 1) := by
  have h := row_mem_abs (m := 6) (p := fun a b => a == none && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem row9_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 9 a b) :
    (a = some 2 ∨ a = some 9 ∨ a = some 6) ∧ b = 1 := by
  have h := row_mem_abs (m := 9)
    (p := fun a b => (a == some 2 || a == some 9 || a == some 6) && b == 1) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨(ha | ha) | ha, hb⟩
  · exact ⟨.inl ha, hb⟩
  · exact ⟨.inr (.inl ha), hb⟩
  · exact ⟨.inr (.inr ha), hb⟩

private theorem row37_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 37 a b) :
    (a = some 5 ∧ b = 2) ∨ (a = some 9 ∧ b = 1) ∨ (a = some 56 ∧ b = 37) ∨
    (a = some 17 ∧ b = 17) ∨ (a = some 0 ∧ b = 0) ∨
    ((a = some 2 ∨ a = some 6 ∨ a = some 37 ∨ a = some 38 ∨ a = some 57 ∨ a = some 63) ∧
      (b = 6 ∨ b = 1)) := by
  have h := row_mem_abs (m := 37) (p := fun a b =>
    (a == some 5 && b == 2) || (a == some 9 && b == 1) || (a == some 56 && b == 37) ||
    (a == some 17 && b == 17) || (a == some 0 && b == 0) ||
    ((a == some 2 || a == some 6 || a == some 37 || a == some 38 || a == some 57 || a == some 63) &&
      (b == 6 || b == 1))) (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | ⟨(((((ha | ha) | ha) | ha) | ha) | ha), hb⟩)
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr (.inl h5))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inl ha, hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inl ha), hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inl ha)), hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inr (.inl ha))), hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inr (.inr (.inl ha)))), hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inr (.inr (.inr ha)))), hb⟩))))

private theorem row44_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 44 a b) :
    (a = some 2 ∨ a = some 6) ∧ b = 2 := by
  have h := row_mem_abs (m := 44) (p := fun a b => (a == some 2 || a == some 6) && b == 2) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem row60_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 60 a b) :
    a = some 61 ∧ (b = 6 ∨ b = 1) := by
  have h := row_mem_abs (m := 60) (p := fun a b => a == some 61 && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h

private theorem row63_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 63 a b) :
    (a = some 17 ∧ b = 17) ∨ ((a = some 63 ∨ a = some 37) ∧ (b = 6 ∨ b = 1)) := by
  have h := row_mem_abs (m := 63) (p := fun a b =>
    (a == some 17 && b == 17) || ((a == some 63 || a == some 37) && (b == 6 || b == 1))) (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; exact h

private theorem row38_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 38 a b) :
    (a = some 39 ∧ b = 38) ∨
    ((a = some 37 ∨ a = some 38 ∨ a = some 57) ∧ (b = 6 ∨ b = 1)) := by
  have h := row_mem_abs (m := 38) (p := fun a b =>
    (a == some 39 && b == 38) ||
    ((a == some 37 || a == some 38 || a == some 57) && (b == 6 || b == 1))) (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h1 | ⟨((ha | ha) | ha), hb⟩
  · exact .inl h1
  · exact .inr ⟨.inl ha, hb⟩
  · exact .inr ⟨.inr (.inl ha), hb⟩
  · exact .inr ⟨.inr (.inr ha), hb⟩

private theorem row54_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 54 a b) :
    (a = some 17 ∧ b = 2) ∨ ((a = some 2 ∨ a = some 6 ∨ a = some 54) ∧ (b = 6 ∨ b = 1)) := by
  have h := row_mem_abs (m := 54) (p := fun a b =>
    (a == some 17 && b == 2) ||
    ((a == some 2 || a == some 6 || a == some 54) && (b == 6 || b == 1))) (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h1 | ⟨((ha | ha) | ha), hb⟩
  · exact .inl h1
  · exact .inr ⟨.inl ha, hb⟩
  · exact .inr ⟨.inr (.inl ha), hb⟩
  · exact .inr ⟨.inr (.inr ha), hb⟩

private theorem row57_cases {a : Option Nat} {b : Nat} (r : Present rDivRows 57 a b) :
    (a = some 58 ∧ b = 57) ∨
    ((a = some 57 ∨ a = some 37 ∨ a = some 38) ∧ (b = 6 ∨ b = 1)) := by
  have h := row_mem_abs (m := 57) (p := fun a b =>
    (a == some 58 && b == 57) ||
    ((a == some 57 || a == some 37 || a == some 38) && (b == 6 || b == 1))) (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h1 | ⟨((ha | ha) | ha), hb⟩
  · exact .inl h1
  · exact .inr ⟨.inl ha, hb⟩
  · exact .inr ⟨.inr (.inl ha), hb⟩
  · exact .inr ⟨.inr (.inr ha), hb⟩

/-! ### Part 3: Certified Combinators & `R_v6` Self-Application Families -/

theorem marked_combI_17 : Marked (Present rDivRows) Γ combI 17 :=
  .abs (by decide) fun a b r =>
    .ref (eq_of_beq (row_mem_abs (m := 17) (p := fun a b => a == some b) (by decide) a b r))

theorem marked_combI_12 : Marked (Present rDivRows) Γ combI 12 :=
  .abs (by decide) fun a b r =>
    .ref (eq_of_beq (row_mem_abs (m := 12) (p := fun a b => a == some b) (by decide) a b r))

theorem marked_combI_7 : Marked (Present rDivRows) Γ combI 7 :=
  .abs (by decide) fun a b r =>
    .ref (eq_of_beq (row_mem_abs (m := 7) (p := fun a b => a == some b) (by decide) a b r))

theorem marked_combK_7 : Marked (Present rDivRows) Γ combK 7 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 7) (p := fun a b => a == some 1 && b == 1) (by decide) a b r
  rw [Bool.and_eq_true] at h; rw [eq_of_beq h.1, eq_of_beq h.2]
  exact .abs (by decide) fun _ _ r' => by rw [(row1_cases r').2]; exact .ref rfl

private theorem marked_lam_var1_const (m : Nat) (hm : m ≠ 0) (v : Nat)
    (h : rDivRows.all (fun (f, _, b) => f != m || b == v) = true) :
    Marked (Present rDivRows) (push Γ (some v)) (lam (var 1)) m :=
  .abs hm fun a b r => by
    have hb : b = v := eq_of_beq (row_mem_abs (m := m) (p := fun _ b => b == v) h a b r)
    subst hb; exact .ref rfl

theorem marked_combK_59 : Marked (Present rDivRows) Γ combK 59 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 59) (p := fun a b =>
    (a == some 57 && b == 58) || (a == some 37 && b == 56) || (a == some 38 && b == 39))
    (by decide) a b r
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact marked_lam_var1_const 58 (by decide) 57 (by decide)
  · exact marked_lam_var1_const 56 (by decide) 37 (by decide)
  · exact marked_lam_var1_const 39 (by decide) 38 (by decide)

theorem marked_delta_37 : Marked (Present rDivRows) Γ combDelta 37 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row37_cases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApN (.ref rfl) (by decide)
  · exact mkApS (.ref rfl) (.ref rfl) (by decide)
  · exact mkApN (.ref rfl) (by decide)
  · exact mkApS (.ref rfl) (.ref rfl) (by decide)
  · exact mkApN (.ref rfl) (by decide)
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl
    all_goals first | exact mkApN (.ref rfl) (by decide) | exact mkApS (.ref rfl) (.ref rfl) (by decide)

def m38Left : Term := lam (app (app (var 0) (lam (var 1))) (var 0))
def m38Right : Term := lam (app (var 0) (app (var 0) (lam (var 1))))

private theorem marked_v0_lamv1 {v : Nat} (hv : v = 37 ∨ v = 38 ∨ v = 57) :
    Marked (Present rDivRows) (push Γ (some v)) (app (var 0) (lam (var 1))) v := by
  rcases hv with rfl | rfl | rfl
  · exact mkApS (.ref rfl) (marked_lam_var1_const 56 (by decide) 37 (by decide)) (by decide)
  · exact mkApS (.ref rfl) (marked_lam_var1_const 39 (by decide) 38 (by decide)) (by decide)
  · exact mkApS (.ref rfl) (marked_lam_var1_const 58 (by decide) 57 (by decide)) (by decide)

theorem marked_m38_left : Marked (Present rDivRows) Γ m38Left 38 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row38_cases r with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApS (mkApN (.ref rfl) (b := 38) (by decide)) (.ref rfl) (by decide)
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact mkApS (marked_v0_lamv1 (.inl rfl)) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_lamv1 (.inl rfl)) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_lamv1 (.inr (.inl rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_lamv1 (.inr (.inl rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_lamv1 (.inr (.inr rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_lamv1 (.inr (.inr rfl))) (.ref rfl) (by decide)

theorem marked_m38_right : Marked (Present rDivRows) Γ m38Right 38 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row38_cases r with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApN (.ref rfl) (by decide)
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inl rfl)) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inl rfl)) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inr (.inl rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inr (.inl rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inr (.inr rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_lamv1 (.inr (.inr rfl))) (by decide)

theorem hasMark_m40_r {y : Term} {m : Nat}
    (hm : m = 2 ∨ m = 6 ∨ m = 37 ∨ m = 38 ∨ m = 57)
    (hy : HasMark (push Γ (some 37)) y m) :
    HasMark Γ (lam (app (app (var 0) (lam (var 1))) y)) 40 := by
  obtain ⟨u, su, mu⟩ := hy
  refine ⟨lam (app (app (var 0) (lam (var 1))) u), steps_lam (steps_app .refl su),
    .abs (by decide) fun a b r => ?_⟩
  have h := row_mem_abs (m := 40) (p := fun a b => a == some 37 && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, hb⟩
  have hr : Present rDivRows 37 (some m) b := by
    rcases hb with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hasRow (by decide)
  exact .ap (marked_v0_lamv1 (.inl rfl)) hr (fun _ e => Option.some.inj e ▸ mu)

theorem hasMark_m2_i {m : Term} (hm : HasMark EnvNone m 2) :
    HasMark Γ (lam (app (var 0) m)) 54 := by
  obtain ⟨u, su, mu⟩ := hm
  refine ⟨lam (app (var 0) u), steps_lam (steps_app .refl su), .abs (by decide) fun a b r => ?_⟩
  have mu' : Marked (Present rDivRows) (push Γ a) u 2 := marked_mono mu fun _ _ hf => False.elim hf
  rcases row54_cases r with ⟨rfl, rfl⟩ | ⟨(rfl | rfl | rfl), (rfl | rfl)⟩
  all_goals first | exact mkApN (.ref rfl) (by decide) | exact mkApS (.ref rfl) mu' (by decide)

theorem hasMark_f55_self {i : Term} (hi : HasMark EnvNone i 17) :
    HasMark Γ (lam (app (var 0) (app (var 0) i))) 55 := by
  obtain ⟨u, su, mu⟩ := hi
  refine ⟨lam (app (var 0) (app (var 0) u)), steps_lam (steps_app .refl (steps_app .refl su)),
    .abs (by decide) fun a b r => ?_⟩
  have h := row_mem_abs (m := 55) (p := fun a b => a == some 54 && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl | rfl⟩
  all_goals
    have mu' : Marked (Present rDivRows) (push Γ (some 54)) u 17 := marked_mono mu fun _ _ hf => False.elim hf
    exact mkApS (.ref rfl) (mkApS (.ref rfl) mu' (b := 2) (by decide)) (by decide)

def m2KSelfLeft : Term := lam (app (app (var 0) (app combK (var 0))) (var 0))
def m2KSelfRight : Term := lam (app (var 0) (app (var 0) (app combK (var 0))))

private theorem marked_v0_appKv0 {v : Nat} (hv : v = 57 ∨ v = 37 ∨ v = 38) :
    Marked (Present rDivRows) (push Γ (some v)) (app (var 0) (app combK (var 0))) v := by
  rcases hv with rfl | rfl | rfl
  · exact mkApS (.ref rfl) (mkApS marked_combK_59 (.ref rfl) (b := 58) (by decide)) (by decide)
  · exact mkApS (.ref rfl) (mkApS marked_combK_59 (.ref rfl) (b := 56) (by decide)) (by decide)
  · exact mkApS (.ref rfl) (mkApS marked_combK_59 (.ref rfl) (b := 39) (by decide)) (by decide)

theorem marked_m2_kself_left : Marked (Present rDivRows) Γ m2KSelfLeft 57 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row57_cases r with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApS (mkApN (.ref rfl) (b := 57) (by decide)) (.ref rfl) (by decide)
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact mkApS (marked_v0_appKv0 (.inl rfl)) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_appKv0 (.inl rfl)) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_appKv0 (.inr (.inl rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_appKv0 (.inr (.inl rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_appKv0 (.inr (.inr rfl))) (.ref rfl) (by decide)
    · exact mkApS (marked_v0_appKv0 (.inr (.inr rfl))) (.ref rfl) (by decide)

theorem marked_m2_kself_right : Marked (Present rDivRows) Γ m2KSelfRight 57 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row57_cases r with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApN (.ref rfl) (by decide)
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inl rfl)) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inl rfl)) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inr (.inl rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inr (.inl rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inr (.inr rfl))) (by decide)
    · exact mkApS (.ref rfl) (marked_v0_appKv0 (.inr (.inr rfl))) (by decide)

/-! ### Part 3b: `R_v7` Families (`I_17` Closure, `f_62 × g_60`/`g_61`, `m3d`, `m63`, `InB2_2v`/`M44`) -/

theorem hasMark_i17_app {f a : Term} (hf : HasMark Γ f 17) (ha : HasMark Γ a 17) :
    HasMark Γ (app f a) 17 := hf.apS ha (by decide)

theorem hasMark_delta_i17 {a : Term} (ha : HasMark Γ a 17) :
    HasMark Γ (app combDelta a) 17 := (HasMark.ofMarked marked_delta_37).apS ha (by decide)

def f62Term : Term := lam (app (var 0) (lam (var 1)))

theorem marked_f62 : Marked (Present rDivRows) Γ f62Term 62 := by
  refine .abs (by decide) fun a b r => ?_
  have h := row_mem_abs (m := 62) (p := fun a b => a == some 60 && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl | rfl⟩
  all_goals exact mkApS (.ref rfl) (marked_lam_var1_const 61 (by decide) 60 (by decide)) (by decide)

theorem marked_g60 (y : Term) : Marked (Present rDivRows) Γ (lam (app (app (var 0) y) (var 0))) 60 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row60_cases r with ⟨rfl, rfl | rfl⟩
  all_goals exact mkApS (mkApN (.ref rfl) (b := 60) (by decide)) (.ref rfl) (by decide)

theorem hasMark_g61_lam {g : Term} (hg : HasMark (push Γ none) g 60) : HasMark Γ (lam g) 61 := by
  obtain ⟨u, su, mu⟩ := hg
  refine ⟨lam u, steps_lam su, .abs (by decide) fun a b r => ?_⟩
  have h := row_mem_abs (m := 61) (p := fun a b => a == none && b == 60) (by decide) a b r
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩; exact mu

theorem hasMark_g61_k {g : Term} (hg : HasMark Γ g 60) : HasMark Γ (app combK g) 61 := by
  obtain ⟨u, su, mu⟩ := hg
  have s1 : Steps (app combK g) (lam (lift 0 u)) := (steps_app .refl su).trans (.next .root .refl)
  refine ⟨lam (lift 0 u), s1, .abs (by decide) fun a b r => ?_⟩
  have h := row_mem_abs (m := 61) (p := fun a b => a == none && b == 60) (by decide) a b r
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩; exact mu.weaken fun _ _ hi => hi

theorem hasMark_m3d_lam {d : Term} (h6 : HasMark (push Γ none) d 6) :
    HasMark Γ (lam (app (var 0) d)) 42 := by
  obtain ⟨u, su, mu⟩ := h6
  refine ⟨lam (app (var 0) u), steps_lam (steps_app .refl su), .abs (by decide) fun a b r => ?_⟩
  have h := row_mem_abs (m := 42) (p := fun a b => a == some 3 && (b == 6 || b == 1)) (by decide) a b r
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have mu' : Marked (Present rDivRows) (push Γ (some 3)) u 6 :=
    marked_mono mu fun i _ hi => match i with | 0 => False.elim (by cases hi) | _ + 1 => hi
  rcases h with ⟨rfl, rfl | rfl⟩
  all_goals exact mkApS (.ref rfl) mu' (by decide)

def m63T1 : Term := lam (app (app (app (var 0) combI) (var 0)) (var 0))
def m63T2 : Term := lam (app (var 0) (app (app (var 0) combI) (var 0)))
def m63T3 : Term := lam (app (app (var 0) combI) (app (var 0) (var 0)))

private theorem marked_v0_I {v : Nat} (hv : v = 63 ∨ v = 37 ∨ v = 17) :
    Marked (Present rDivRows) (push Γ (some v)) (app (var 0) combI) 17 := by
  rcases hv with rfl | rfl | rfl
  all_goals exact mkApS (.ref rfl) marked_combI_17 (by decide)

private theorem marked_v0_I_v0 {v : Nat} (hv : v = 63 ∨ v = 37 ∨ v = 17) :
    Marked (Present rDivRows) (push Γ (some v)) (app (app (var 0) combI) (var 0)) v := by
  rcases hv with rfl | rfl | rfl
  all_goals exact mkApS (marked_v0_I (by simp)) (.ref rfl) (by decide)

theorem marked_m63_t1 : Marked (Present rDivRows) Γ m63T1 63 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row63_cases r with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals exact mkApS (marked_v0_I_v0 (by simp)) (.ref rfl) (by decide)

theorem marked_m63_t2 : Marked (Present rDivRows) Γ m63T2 63 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row63_cases r with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals exact mkApS (.ref rfl) (marked_v0_I_v0 (by simp)) (by decide)

theorem marked_m63_t3 : Marked (Present rDivRows) Γ m63T3 63 := by
  refine .abs (by decide) fun a b r => ?_
  rcases row63_cases r with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · exact mkApS (marked_v0_I (by simp)) (mkApS (.ref rfl) (.ref rfl) (b := 17) (by decide)) (by decide)
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact mkApS (marked_v0_I (by simp)) (mkApS (.ref rfl) (.ref rfl) (b := 6) (by decide)) (by decide)
    · exact mkApS (marked_v0_I (by simp)) (mkApS (.ref rfl) (.ref rfl) (b := 1) (by decide)) (by decide)
    · exact mkApS (marked_v0_I (by simp)) (mkApS (.ref rfl) (.ref rfl) (b := 6) (by decide)) (by decide)
    · exact mkApS (marked_v0_I (by simp)) (mkApS (.ref rfl) (.ref rfl) (b := 1) (by decide)) (by decide)

private theorem hasMark_lam6_of_61 {b : Term}
    (h6 : HasMark (push Γ none) b 6) (h1 : HasMark (push Γ none) b 1) :
    HasMark Γ (lam b) 6 ∧ HasMark Γ (lam b) 1 := by
  obtain ⟨u6, s6, m6⟩ := h6; obtain ⟨u1, s1, m1⟩ := h1
  obtain ⟨w, sw6, sw1⟩ := confluence s6 s1
  have mw6 := m6.closed sw6; have mw1 := m1.closed sw1
  refine ⟨⟨lam w, steps_lam (s6.trans sw6), .abs (by decide) fun a r_b r => ?_⟩,
          ⟨lam w, steps_lam (s6.trans sw6), .abs (by decide) fun a r_b r => ?_⟩⟩
  · rcases row6_cases r with ⟨rfl, rfl | rfl⟩; exact mw6; exact mw1
  · rcases row1_cases r with ⟨rfl, rfl⟩
    exact marked_mono mw1 fun i k hi => match i with | 0 => False.elim (by cases hi) | _ + 1 => hi

/-- `D5` 3D two-variable `B2_2v[d][a][b]`: marks `6` & `1` whenever both `var a` and `var b` carry `2` or `6`. -/
inductive InB2_2v : Nat → Nat → Term → Prop where
  | app_ab (a b : Nat) : InB2_2v a b (app (var a) (var b))
  | app_ba (a b : Nat) : InB2_2v a b (app (var b) (var a))
  | lam : InB2_2v (a + 1) (b + 1) body → InB2_2v a b (lam body)
  | app_t : InB2_2v a b f → InB2_2v a b (app f x)
  | app_i : InB2_2v a b x → InB2_2v a b (app combI x)

private theorem hasMark_v26_v26 {a b va vb : Nat}
    (hva : va = 2 ∨ va = 6) (hvb : vb = 2 ∨ vb = 6) (ha : Γ a va) (hb : Γ b vb) :
    HasMark Γ (app (var a) (var b)) 6 ∧ HasMark Γ (app (var a) (var b)) 1 := by
  rcases hva with rfl | rfl
  · rcases hvb with rfl | rfl <;> exact (HasMark.ofMarked (.ref ha)).ap61 (.ofMarked (.ref hb)) (by decide) (by decide)
  · exact (HasMark.ofMarked (.ref ha)).apN61

theorem b2_2v_mark6 {a b : Nat} {t : Term} (ht : InB2_2v a b t) :
    ∀ Γ va vb, (va = 2 ∨ va = 6) → (vb = 2 ∨ vb = 6) → Γ a va → Γ b vb →
      HasMark Γ t 6 ∧ HasMark Γ t 1 := by
  induction ht with
  | app_ab a b => intro Γ va vb hva hvb ha hb; exact hasMark_v26_v26 hva hvb ha hb
  | app_ba a b => intro Γ va vb hva hvb ha hb; exact hasMark_v26_v26 hvb hva hb ha
  | lam _ ih => intro Γ va vb hva hvb ha hb; have ⟨h6, h1⟩ := ih (push Γ none) va vb hva hvb ha hb; exact hasMark_lam6_of_61 h6 h1
  | app_t _ ih => intro Γ va vb hva hvb ha hb; exact (ih Γ va vb hva hvb ha hb).1.apN61
  | app_i _ ih =>
    intro Γ va vb hva hvb ha hb; have ⟨h6, h1⟩ := ih Γ va vb hva hvb ha hb
    exact ⟨(HasMark.ofMarked marked_combI_12).apS h6 (by decide), (HasMark.ofMarked marked_combI_12).apS h1 (by decide)⟩

theorem hasMark_m2open_of_b2_2v {k v : Nat} {t : Term} (ht : InB2_2v 0 (k + 1) t)
    (hv : v = 2 ∨ v = 6) (hk : Γ k v) : HasMark Γ (lam t) 2 := by
  have ⟨⟨u26, s26, m26⟩, ⟨u21, s21, m21⟩⟩ := b2_2v_mark6 ht (push Γ (some 2)) 2 v (.inl rfl) hv rfl hk
  have ⟨⟨u66, s66, m66⟩, ⟨u61, s61, m61⟩⟩ := b2_2v_mark6 ht (push Γ (some 6)) 6 v (.inr rfl) hv rfl hk
  obtain ⟨w1, sw26, sw21⟩ := confluence s26 s21
  obtain ⟨w2, sw66, sw61⟩ := confluence s66 s61
  obtain ⟨w, sw1, sw2⟩ := confluence (s26.trans sw26) (s66.trans sw66)
  refine ⟨lam w, steps_lam (s26.trans (sw26.trans sw1)), .abs (by decide) fun a r_b r => ?_⟩
  rcases row2_cases r with ⟨rfl | rfl, rfl | rfl⟩
  · exact m26.closed (sw26.trans sw1)
  · exact m21.closed (sw21.trans sw1)
  · exact m66.closed (sw66.trans sw2)
  · exact m61.closed (sw61.trans sw2)

/-- `D7` `M44 = Lam(m2_open[d+1][0])` carries mark `44` (`(44, 2, 2)` & `(44, 6, 2)`). -/
theorem hasMark_m44_of_b2_2v {t : Term} (ht : InB2_2v 0 1 t) : HasMark Γ (lam (lam t)) 44 := by
  obtain ⟨u2, s2, m2⟩ := hasMark_m2open_of_b2_2v (Γ := push Γ (some 2)) ht (.inl rfl) rfl
  obtain ⟨u6, s6, m6⟩ := hasMark_m2open_of_b2_2v (Γ := push Γ (some 6)) ht (.inr rfl) rfl
  obtain ⟨w, sw2, sw6⟩ := confluence s2 s6
  refine ⟨lam w, steps_lam (s2.trans sw2), .abs (by decide) fun a r_b r => ?_⟩
  rcases row44_cases r with ⟨rfl | rfl, rfl⟩
  · exact m2.closed sw2
  · exact m6.closed sw6

/-! ### Part 4: 2D `InB2U0`/`InB2Top`, `InM2`, 3-Tier `InDiv`, and `dtop_divergent` -/

inductive InM2 : Term → Prop where
  | delta : InM2 combDelta
  | lam_xxt (t : Term) : InM2 (lam (app (app (var 0) (var 0)) t))
  | lam_lxx : InM2 (lam (lam (app (var 1) (var 1))))
  | app_i : InM2 x → InM2 (app combI x)
  | app_k : InM2 x → InM2 (app (app combK x) y)
  | app_ki : InM2 x → InM2 (app (app combKI y) x)
  | app_lam : InM2 x → InM2 (app (lam (lift 0 x)) y)
  | app_m2i_i : InM2 m → InM2 (app (lam (app (var 0) m)) combI)
  | app_m44_m2 : InB2_2v 0 1 b → InM2 x → InM2 (app (lam (lam b)) x)

theorem m2_mark2 (h : InM2 t) : ∀ Γ, HasMark Γ t 2 := by
  induction h with
  | delta =>
    intro Γ; refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨rfl | rfl, rfl | rfl⟩
    all_goals first | exact mkApS (.ref rfl) (.ref rfl) (by decide) | exact mkApN (.ref rfl) (by decide)
  | lam_xxt t =>
    intro Γ; refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨rfl | rfl, rfl | rfl⟩
    all_goals first
      | exact mkApN (mkApS (.ref rfl) (.ref rfl) (b := 6) (by decide)) (by decide)
      | exact mkApN (mkApN (.ref rfl) (b := 6) (by decide)) (by decide)
  | lam_lxx =>
    intro Γ; refine .ofMarked (.abs (by decide) fun a b r => ?_)
    rcases row2_cases r with ⟨rfl | rfl, rfl | rfl⟩
    · refine .abs (by decide) fun _ _ r' => ?_
      rcases (row6_cases r').2 with rfl | rfl <;> exact mkApS (.ref rfl) (.ref rfl) (by decide)
    · exact .abs (by decide) fun _ _ r' => by rw [(row1_cases r').2]; exact mkApS (.ref rfl) (.ref rfl) (by decide)
    · refine .abs (by decide) fun _ _ r' => ?_
      rcases (row6_cases r').2 with rfl | rfl <;> exact mkApN (.ref rfl) (by decide)
    · exact .abs (by decide) fun _ _ r' => by rw [(row1_cases r').2]; exact mkApN (.ref rfl) (by decide)
  | app_i _ ih => intro Γ; exact (HasMark.ofMarked marked_combI_17).apS (ih Γ) (by decide)
  | app_k _ ih => intro Γ; exact (ih Γ).steps (step_k _ _)
  | app_ki _ ih => intro Γ; exact (ih Γ).steps (step_ki _ _)
  | @app_lam x y _ ih =>
    intro Γ; have s1 : Beta (app (lam (lift 0 x)) y) (subst 0 y (lift 0 x)) := .root
    rw [sub_lift] at s1; exact (ih Γ).steps (.next s1 .refl)
  | app_m2i_i _ ih =>
    intro Γ; exact (hasMark_m2_i (ih EnvNone)).apS (.ofMarked marked_combI_17) (by decide)
  | app_m44_m2 hb _ ih =>
    intro Γ; exact (hasMark_m44_of_b2_2v hb).apS (ih Γ) (by decide)

private theorem hasMark_vt_self {t v : Nat} (hv : v = 2 ∨ v = 9 ∨ v = 6) (ht : Γ t v) :
    HasMark Γ (app (var t) (var t)) 1 := by
  rcases hv with rfl | rfl | rfl
  · exact .ofMarked (mkApS (.ref ht) (.ref ht) (by decide))
  · exact .ofMarked (mkApS (.ref ht) (.ref ht) (by decide))
  · exact .ofMarked (mkApN (.ref ht) (by decide))

private theorem hasMark_vt_m2 {t v : Nat} {m : Term}
    (hv : v = 2 ∨ v = 9 ∨ v = 6) (ht : Γ t v) (hm : InM2 m) :
    HasMark Γ (app (var t) m) 1 := by
  rcases hv with rfl | rfl | rfl
  · exact (HasMark.ofMarked (.ref ht)).apS (m2_mark2 hm Γ) (by decide)
  · exact (HasMark.ofMarked (.ref ht)).apS (m2_mark2 hm Γ) (by decide)
  · exact (HasMark.ofMarked (.ref ht)).apN (by decide)

inductive InB2U0 : Nat → Term → Prop where
  | lam : InB2U0 (t + 1) b → InB2U0 t (lam b)
  | app_gt_vv (i t : Nat) (h : t < i) : InB2U0 t (app (var i) (app (var t) (var t)))
  | app_gt_vm (i t : Nat) (h : t < i) : InM2 m → InB2U0 t (app (var i) (app (var t) m))
  | app_gt_bu (i t : Nat) (h : t < i) : InB2U0 t b → InB2U0 t (app (var i) b)
  | app_t : InB2U0 t b → InB2U0 t (app b a)
  | app_i : InB2U0 t b → InB2U0 t (app combI b)

theorem b2U0_mark6 {t : Nat} {b : Term} (hb : InB2U0 t b) :
    ∀ Γ v, (v = 2 ∨ v = 6) → Γ t v → (∀ i, t < i → Γ i 0) →
      HasMark Γ b 6 ∧ HasMark Γ b 1 := by
  induction hb with
  | lam _ ih =>
    intro Γ v hv ht h0
    have ⟨h6, h1⟩ := ih (push Γ none) v hv ht fun i hi => match i with
      | 0 => False.elim (Nat.not_lt_zero _ hi) | j + 1 => h0 j (Nat.lt_of_succ_lt_succ hi)
    exact hasMark_lam6_of_61 h6 h1
  | app_gt_vv i t hti =>
    intro Γ v hv ht h0
    have hv' : v = 2 ∨ v = 9 ∨ v = 6 := hv.elim .inl (fun h => .inr (.inr h))
    exact (HasMark.ofMarked (.ref (h0 i hti))).ap61 (hasMark_vt_self hv' ht) (by decide) (by decide)
  | @app_gt_vm m i t hti hm =>
    intro Γ v hv ht h0
    have hv' : v = 2 ∨ v = 9 ∨ v = 6 := hv.elim .inl (fun h => .inr (.inr h))
    exact (HasMark.ofMarked (.ref (h0 i hti))).ap61 (hasMark_vt_m2 hv' ht hm) (by decide) (by decide)
  | app_gt_bu i t hti _ ih =>
    intro Γ v hv ht h0
    exact (HasMark.ofMarked (.ref (h0 i hti))).ap61 (ih Γ v hv ht h0).2 (by decide) (by decide)
  | app_t _ ih => intro Γ v hv ht h0; exact (ih Γ v hv ht h0).1.apN61
  | app_i _ ih =>
    intro Γ v hv ht h0; have ⟨h6, h1⟩ := ih Γ v hv ht h0
    exact ⟨(HasMark.ofMarked marked_combI_12).apS h6 (by decide),
           (HasMark.ofMarked marked_combI_12).apS h1 (by decide)⟩

theorem hasMark_m2u0_of_b2U0 {b : Term} (hb : InB2U0 0 b) (hΓ : AllZero Γ) :
    HasMark Γ (lam b) 2 := by
  have ⟨⟨u26, s26, m26⟩, ⟨u21, s21, m21⟩⟩ := b2U0_mark6 hb (push Γ (some 2)) 2 (.inl rfl) rfl
    (fun i hi => match i with | 0 => False.elim (Nat.lt_irrefl 0 hi) | j + 1 => hΓ.2 j)
  have ⟨⟨u66, s66, m66⟩, ⟨u61, s61, m61⟩⟩ := b2U0_mark6 hb (push Γ (some 6)) 6 (.inr rfl) rfl
    (fun i hi => match i with | 0 => False.elim (Nat.lt_irrefl 0 hi) | j + 1 => hΓ.2 j)
  obtain ⟨w1, sw26, sw21⟩ := confluence s26 s21
  obtain ⟨w2, sw66, sw61⟩ := confluence s66 s61
  obtain ⟨w, sw1, sw2⟩ := confluence (s26.trans sw26) (s66.trans sw66)
  refine ⟨lam w, steps_lam (s26.trans (sw26.trans sw1)), .abs (by decide) fun a r_b r => ?_⟩
  rcases row2_cases r with ⟨rfl | rfl, rfl | rfl⟩
  · exact m26.closed (sw26.trans sw1)
  · exact m21.closed (sw21.trans sw1)
  · exact m66.closed (sw66.trans sw2)
  · exact m61.closed (sw61.trans sw2)

inductive InB2Top : Nat → Term → Prop where
  | lam : InB2Top (t + 1) b → InB2Top t (lam b)
  | app_lt_vv (i t : Nat) (h : i < t) : InB2Top t (app (var i) (app (var t) (var t)))
  | app_lt_vm (i t : Nat) (h : i < t) : InM2 m → InB2Top t (app (var i) (app (var t) m))
  | app_k_vv (t : Nat) : InB2Top t (app combK (app (var t) (var t)))
  | app_k_vm (t : Nat) : InM2 m → InB2Top t (app combK (app (var t) m))
  | app_i : InB2Top t b → InB2Top t (app combI b)

theorem b2Top_mark1 {t : Nat} {b : Term} (hb : InB2Top t b) :
    ∀ Γ v, (v = 2 ∨ v = 9 ∨ v = 6) → Γ t v → (∀ i, i ≠ t → Γ i 0) → HasMark Γ b 1 := by
  induction hb with
  | lam _ ih =>
    intro Γ v hv ht h0
    obtain ⟨u, su, mu⟩ := ih (push Γ (some 0)) v hv ht fun i hi => match i with
      | 0 => rfl | j + 1 => h0 j fun e => hi (congrArg Nat.succ e)
    exact ⟨lam u, steps_lam su, .abs (by decide) fun _ _ r => by rcases row1_cases r with ⟨rfl, rfl⟩; exact mu⟩
  | app_lt_vv i t hit =>
    intro Γ v hv ht h0; exact (HasMark.ofMarked (.ref (h0 i (Nat.ne_of_lt hit)))).apS (hasMark_vt_self hv ht) (by decide)
  | @app_lt_vm m i t hit hm =>
    intro Γ v hv ht h0; exact (HasMark.ofMarked (.ref (h0 i (Nat.ne_of_lt hit)))).apS (hasMark_vt_m2 hv ht hm) (by decide)
  | app_k_vv t => intro Γ v hv ht _; exact (HasMark.ofMarked marked_combK_7).apS (hasMark_vt_self hv ht) (by decide)
  | @app_k_vm m t hm => intro Γ v hv ht _; exact (HasMark.ofMarked marked_combK_7).apS (hasMark_vt_m2 hv ht hm) (by decide)
  | app_i _ ih => intro Γ v hv ht h0; exact (HasMark.ofMarked marked_combI_7).apS (ih Γ v hv ht h0) (by decide)

theorem hasMark_m2t_of_b2Top {b : Term} (hb : InB2Top 0 b) (hΓ : AllZero Γ) :
    HasMark Γ (lam b) 9 := by
  have h0 : ∀ v i, i ≠ 0 → push Γ (some v) i 0 := fun _ i hi => match i with | 0 => False.elim (hi rfl) | j + 1 => hΓ.2 j
  obtain ⟨u2, s2, m2⟩ := b2Top_mark1 hb (push Γ (some 2)) 2 (.inl rfl) rfl (h0 2)
  obtain ⟨u9, s9, m9⟩ := b2Top_mark1 hb (push Γ (some 9)) 9 (.inr (.inl rfl)) rfl (h0 9)
  obtain ⟨u6, s6, m6⟩ := b2Top_mark1 hb (push Γ (some 6)) 6 (.inr (.inr rfl)) rfl (h0 6)
  obtain ⟨w1, sw2, sw9⟩ := confluence s2 s9
  obtain ⟨w, sw1, sw6⟩ := confluence (s2.trans sw2) s6
  refine ⟨lam w, steps_lam (s2.trans (sw2.trans sw1)), .abs (by decide) fun a r_b r => ?_⟩
  rcases row9_cases r with ⟨rfl | rfl | rfl, rfl⟩
  · exact m2.closed (sw2.trans sw1)
  · exact m9.closed (sw9.trans sw1)
  · exact m6.closed sw6

/-- 3-tier divergent classes matching `R_v6` in `omega_div.rs`. -/
inductive DivCls where
  | dh_nf | dh_sh | dh_u0 | dtr | dto

inductive InDiv : DivCls → Nat → Term → Prop where
  | lam_nf : InDiv .dh_nf (d + 1) b → InDiv .dh_nf d (lam b)
  | app_nf_t : InDiv .dh_nf d f → InDiv .dh_nf d (app f a)
  | app_m2_m2 : InM2 f → InM2 a → InDiv .dh_nf d (app f a)
  | app_m2_nf : InM2 f → InDiv .dh_nf d a → InDiv .dh_nf d (app f a)
  | app_m38_delta : InDiv .dh_nf d (app m38Left combDelta)
  | app_m38_r_delta : InDiv .dh_nf d (app m38Right combDelta)
  | app_delta_m38 : InDiv .dh_nf d (app combDelta m38Left)
  | app_kself_self : InDiv .dh_nf d (app m2KSelfLeft m2KSelfLeft)
  | app_kself_delta : InDiv .dh_nf d (app m2KSelfRight combDelta)
  | app_f55_m2i : InM2 m → InDiv .dh_nf d (app (lam (app (var 0) (app (var 0) combI))) (lam (app (var 0) m)))
  | app_f62_g60 (y : Term) : InDiv .dh_nf d (app f62Term (lam (app (app (var 0) y) (var 0))))
  | app_g60_g61 (y z : Term) : InDiv .dh_nf d (app (lam (app (app (var 0) y) (var 0))) (lam (lam (app (app (var 0) z) (var 0)))))
  | app_m63_delta : InDiv .dh_nf d (app m63T1 combDelta)
  | app_delta_m63 : InDiv .dh_nf d (app combDelta m63T2)
  | app_m63_m63 : InDiv .dh_nf d (app m63T3 m63T3)
  | app_sh_t : InDiv .dh_sh d f → InDiv .dh_sh d (app f a)
  | app_ano_nf : InA f → ¬ FreeIn 0 f → InDiv .dh_nf d a → InDiv .dh_sh d (app f a)
  | app_ano_sh : InA f → ¬ FreeIn 0 f → InDiv .dh_sh d a → InDiv .dh_sh d (app f a)
  | lam_sh : InDiv .dh_sh (d + 1) b → InDiv .dh_u0 d (lam b)
  | app_u0_t : InDiv .dh_u0 d f → InDiv .dh_u0 d (app f a)
  | app_ad : InA f → InDiv .dto d a → InDiv .dh_u0 d (app f a)
  | app_m2_u0 : InM2 f → InDiv .dh_u0 d a → InDiv .dh_u0 d (app f a)
  | of_nf_u0 : InDiv .dh_nf d t → InDiv .dh_u0 d t
  | app_i {c : DivCls} : InDiv c d a → InDiv c d (app combI a)
  | app_k {c : DivCls} : InDiv c d x → InDiv c d (app (app combK x) y)
  | app_ki {c : DivCls} : InDiv c d x → InDiv c d (app (app combKI y) x)
  | of_u0 : InDiv .dh_u0 d t → InDiv .dto d t
  | of_dtr : InDiv .dtr d t → InDiv .dto d t
  | lam_top : InDiv .dto (d + 1) b → InDiv .dtr d (lam b)
  | app_da : InDiv .dtr d f → InA a → InDiv .dtr d (app f a)
  | app_m2t_m2 : InB2Top 0 b → InM2 a → InDiv .dtr d (app (lam b) a)
  | app_delta_m2t : InB2Top 0 b → InDiv .dtr d (app combDelta (lam b))
  | app_k_top : InDiv .dto d x → InDiv .dto d (app combK x)

abbrev InDHer := InDiv .dh_u0
abbrev InDTop := InDiv .dto

def DivSpec : DivCls → Env → Term → Prop
  | .dh_nf, Γ, t => HasMark Γ t 6 ∧ HasMark Γ t 1
  | .dh_sh, Γ, t => Var0None Γ → HasMark Γ t 6 ∧ HasMark Γ t 1
  | .dh_u0, Γ, t => AllZero Γ → HasMark Γ t 6 ∧ HasMark Γ t 1
  | .dtr, Γ, t => AllZero Γ → HasMark Γ t 1
  | .dto, Γ, t => AllZero Γ → HasMark Γ t 1

theorem div_mark_sound {c : DivCls} {d : Nat} {t : Term} (h : InDiv c d t) :
    ∀ Γ, DivSpec c Γ t := by
  induction h with
  | lam_nf _ ih => intro Γ; have ⟨h6, h1⟩ := ih (push Γ none); exact hasMark_lam6_of_61 h6 h1
  | app_nf_t _ ih => intro Γ; exact (ih Γ).1.apN61
  | app_m2_m2 hf ha => intro Γ; exact (m2_mark2 hf Γ).ap61 (m2_mark2 ha Γ) (by decide) (by decide)
  | app_m2_nf hf _ iha => intro Γ; exact (m2_mark2 hf Γ).ap61 (iha Γ).1 (by decide) (by decide)
  | app_m38_delta => intro Γ; exact (HasMark.ofMarked marked_m38_left).ap61 (.ofMarked marked_delta_37) (by decide) (by decide)
  | app_m38_r_delta => intro Γ; exact (HasMark.ofMarked marked_m38_right).ap61 (.ofMarked marked_delta_37) (by decide) (by decide)
  | app_delta_m38 => intro Γ; exact (HasMark.ofMarked marked_delta_37).ap61 (.ofMarked marked_m38_left) (by decide) (by decide)
  | app_kself_self => intro Γ; exact (HasMark.ofMarked marked_m2_kself_left).ap61 (.ofMarked marked_m2_kself_left) (by decide) (by decide)
  | app_kself_delta => intro Γ; exact (HasMark.ofMarked marked_m2_kself_right).ap61 (.ofMarked marked_delta_37) (by decide) (by decide)
  | app_f55_m2i hm =>
    intro Γ; exact (hasMark_f55_self (.ofMarked marked_combI_17)).ap61 (hasMark_m2_i (m2_mark2 hm EnvNone)) (by decide) (by decide)
  | app_f62_g60 y =>
    intro Γ; exact (HasMark.ofMarked marked_f62).ap61 (.ofMarked (marked_g60 y)) (by decide) (by decide)
  | app_g60_g61 y z =>
    intro Γ; exact (HasMark.ofMarked (marked_g60 y)).ap61 (hasMark_g61_lam (.ofMarked (marked_g60 z))) (by decide) (by decide)
  | app_m63_delta =>
    intro Γ; exact (HasMark.ofMarked marked_m63_t1).ap61 (.ofMarked marked_delta_37) (by decide) (by decide)
  | app_delta_m63 =>
    intro Γ; exact (HasMark.ofMarked marked_delta_37).ap61 (.ofMarked marked_m63_t2) (by decide) (by decide)
  | app_m63_m63 =>
    intro Γ; exact (HasMark.ofMarked marked_m63_t3).ap61 (.ofMarked marked_m63_t3) (by decide) (by decide)
  | app_sh_t _ ih => intro Γ hΓ; exact (ih Γ hΓ).1.apN61
  | app_ano_nf hf hn0 _ iha =>
    intro Γ hΓ; exact ((norm_sound_cls hf).hasMark0_no0 hn0 hΓ).ap61 (iha Γ).2 (by decide) (by decide)
  | app_ano_sh hf hn0 _ iha =>
    intro Γ hΓ; exact ((norm_sound_cls hf).hasMark0_no0 hn0 hΓ).ap61 (iha Γ hΓ).2 (by decide) (by decide)
  | lam_sh _ ih => intro Γ hΓ; have ⟨h6, h1⟩ := ih (push Γ none) hΓ.push_none; exact hasMark_lam6_of_61 h6 h1
  | app_u0_t _ ih => intro Γ hΓ; exact (ih Γ hΓ).1.apN61
  | app_ad hf _ iha =>
    intro Γ hΓ; exact ((norm_sound_cls hf).hasMark0 hΓ.2).ap61 (iha Γ hΓ) (by decide) (by decide)
  | app_m2_u0 hf _ iha => intro Γ hΓ; exact (m2_mark2 hf Γ).ap61 (iha Γ hΓ).1 (by decide) (by decide)
  | of_nf_u0 _ ih => intro Γ _; exact ih Γ
  | @app_i _ _ c _ iha =>
    intro Γ; cases c with
    | dh_nf => have ⟨h6, h1⟩ := iha Γ; exact ⟨(HasMark.ofMarked marked_combI_12).apS h6 (by decide), (HasMark.ofMarked marked_combI_12).apS h1 (by decide)⟩
    | dh_sh => intro hΓ; have ⟨h6, h1⟩ := iha Γ hΓ; exact ⟨(HasMark.ofMarked marked_combI_12).apS h6 (by decide), (HasMark.ofMarked marked_combI_12).apS h1 (by decide)⟩
    | dh_u0 => intro hΓ; have ⟨h6, h1⟩ := iha Γ hΓ; exact ⟨(HasMark.ofMarked marked_combI_12).apS h6 (by decide), (HasMark.ofMarked marked_combI_12).apS h1 (by decide)⟩
    | dtr => intro hΓ; exact (HasMark.ofMarked marked_combI_7).apS (iha Γ hΓ) (by decide)
    | dto => intro hΓ; exact (HasMark.ofMarked marked_combI_7).apS (iha Γ hΓ) (by decide)
  | @app_k _ _ _ c _ ihx =>
    intro Γ; cases c with
    | dh_nf => have ⟨h6, h1⟩ := ihx Γ; exact ⟨h6.steps (step_k _ _), h1.steps (step_k _ _)⟩
    | dh_sh => intro hΓ; have ⟨h6, h1⟩ := ihx Γ hΓ; exact ⟨h6.steps (step_k _ _), h1.steps (step_k _ _)⟩
    | dh_u0 => intro hΓ; have ⟨h6, h1⟩ := ihx Γ hΓ; exact ⟨h6.steps (step_k _ _), h1.steps (step_k _ _)⟩
    | dtr => intro hΓ; exact (ihx Γ hΓ).steps (step_k _ _)
    | dto => intro hΓ; exact (ihx Γ hΓ).steps (step_k _ _)
  | @app_ki _ _ _ c _ ihx =>
    intro Γ; cases c with
    | dh_nf => have ⟨h6, h1⟩ := ihx Γ; exact ⟨h6.steps (step_ki _ _), h1.steps (step_ki _ _)⟩
    | dh_sh => intro hΓ; have ⟨h6, h1⟩ := ihx Γ hΓ; exact ⟨h6.steps (step_ki _ _), h1.steps (step_ki _ _)⟩
    | dh_u0 => intro hΓ; have ⟨h6, h1⟩ := ihx Γ hΓ; exact ⟨h6.steps (step_ki _ _), h1.steps (step_ki _ _)⟩
    | dtr => intro hΓ; exact (ihx Γ hΓ).steps (step_ki _ _)
    | dto => intro hΓ; exact (ihx Γ hΓ).steps (step_ki _ _)
  | of_u0 _ ih => intro Γ hΓ; exact (ih Γ hΓ).2
  | of_dtr _ ih => intro Γ hΓ; exact ih Γ hΓ
  | lam_top _ ihb =>
    intro Γ hΓ; obtain ⟨u, s, mu⟩ := ihb (push Γ (some 0)) hΓ.under
    exact ⟨lam u, steps_lam s, .abs (by decide) fun _ _ r => by rcases row1_cases r with ⟨rfl, rfl⟩; exact mu⟩
  | app_da _ ha ihf => intro Γ hΓ; exact (ihf Γ hΓ).apS ((norm_sound_cls ha).hasMark0 hΓ.2) (by decide)
  | app_m2t_m2 hb ha => intro Γ hΓ; exact (hasMark_m2t_of_b2Top hb hΓ).apS (m2_mark2 ha Γ) (by decide)
  | app_delta_m2t hb => intro Γ hΓ; exact (HasMark.ofMarked marked_delta_37).apS (hasMark_m2t_of_b2Top hb hΓ) (by decide)
  | app_k_top _ ihx => intro Γ hΓ; exact (HasMark.ofMarked marked_combK_7).apS (ihx Γ hΓ) (by decide)

theorem dtop_divergent (h : InDTop 0 t) : ¬ HasNormalForm t :=
  (div_mark_sound h initial AllZero.initial).divergent

end Limb.OmegaVerify
