import Theory.Schemes
/-!
Infinite affine-rate marking table (`Trap.Safe`) and decidable symbolic verifier.
Mark `C r k` represents a function consuming `r` wrappers after `k` outer lambdas are
peeled (`C 0 0 = 1`). For `F = λx. x^(p+1) (λy. z)`, if `evalSym 0 z` proves `z`
evaluates to `takes (a*r + b + 1) s k` for all `r s k : Nat`, then `F` has mark `C 1 0`
and `F F` (under outer lambdas and extra spine arguments) has no normal form.
-/
namespace Limb.Theory.Rates
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
def C : Nat → Nat → Nat | 0, k => 2 * k + 1 | r + 1, k => 2 * C r k
theorem C_pos (r k : Nat) : 0 < C r k := by induction r with | zero => rw [C]; omega | succ _ ih => rw [C]; omega
theorem C_inj (h : C r k = C s l) : r = s ∧ k = l := by
  induction r generalizing s with
  | zero => cases s <;> simp only [C] at h <;> omega
  | succ r ih => cases s with | zero => simp only [C] at h; omega | succ s => simp only [C] at h; have := ih (s := s) (by omega); omega
def drop (n s k : Nat) : Nat := if n ≤ k then C s (k - n) else 1
inductive R : Rule where
  | base : R 1 (some 0) 1 | absorb : R 1 none 1
  | call : R (C (r + 1) 0) (some (C s k)) (drop (r + 1) s k) | unwrap : R (C r (k + 1)) none (C r k)
theorem safe : Safe R where
  one := R.base
  zero := by
    intro a b h; generalize he : (0 : Nat) = z at h
    cases h with | base | absorb => contradiction | @call r _ _ => have := C_pos (r + 1) 0; omega | @unwrap r k => have := C_pos r (k + 1); omega
abbrev V := Nat × Nat
abbrev holds (Γ : Env) (t : Term) (p : V) := Marked R Γ t (C p.1 p.2)
def act (x y : V) : V := if x.2 > 0 then (x.1, x.2 - 1) else if x.1 = 0 ∨ y.2 < x.1 then (0, 0) else (y.1, y.2 - x.1)
def box (x : V) : V := (x.1, x.2 + 1)
def takes (n s k : Nat) : V := if n ≤ k then (s, k - n) else (0, 0)
theorem wrapper (h : holds (push Γ none) t (r, k)) : holds Γ (lam t) (r, k + 1) := by
  apply Marked.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C r (k + 1) = z at rel
  cases rel with | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | call => have := C_inj he; omega | unwrap => obtain ⟨rfl, e⟩ := C_inj he; cases Nat.succ.inj e; exact h
theorem function (h : ∀ s k, holds (push Γ (some (C s k))) t (takes (r + 1) s k)) : holds Γ (lam t) (r + 1, 0) := by
  apply Marked.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C (r + 1) 0 = z at rel
  cases rel with
  | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | unwrap => have := C_inj he; omega
  | @call _ s k => cases Nat.succ.inj (C_inj he).1; have hh := h s k; simp only [holds, takes, drop] at hh ⊢; split at hh <;> split <;> first | exact hh | omega
theorem use (f : holds Γ x (r + 1, 0)) (a : holds Γ y (s, k)) : holds Γ (app x y) (takes (r + 1) s k) := by
  have h : Marked R Γ (app x y) (drop (r + 1) s k) := .ap f R.call (by intro j e; cases e; exact a)
  simp only [holds, takes, drop] at h ⊢; split at h <;> split <;> first | exact h | omega
theorem ap (h : holds Γ t p) (e : holds Γ u q) : holds Γ (app t u) (act p q) := by
  obtain ⟨r, k⟩ := p; cases k with
  | succ _ => exact .ap h R.unwrap (by intro j e; contradiction)
  | zero => cases r with | zero => exact .ap h R.absorb (by intro j e; contradiction) | succ _ => have hh := use h e; simp only [act, takes] at *; split at hh <;> repeat' first | exact hh | omega | split
def iter : Nat → Term → Term → Term | 0, _, y => y | n + 1, x, y => app x (iter n x y)
theorem repeatUse (n : Nat) (f : holds Γ x (r + 1, 0)) (a : holds Γ y (s, 0)) : holds Γ (iter (n + 1) x y) (0, 0) := by
  induction n with
  | zero => have h := use f a; simp only [iter, takes, Nat.not_le_of_lt (Nat.succ_pos r), ↓reduceIte] at h ⊢; exact h
  | succ _ ih => have h := use f ih; simp only [iter, takes, Nat.not_le_of_lt (Nat.succ_pos r), ↓reduceIte] at h ⊢; exact h
theorem finish (p : Nat) (f : Nat → Nat) (h : ∀ r, holds (push Γ (some (C (r + 1) 0))) t (f r, 0)) :
    holds Γ (lam (iter (p + 1) (var 0) t)) (1, 0) := by
  apply function; intro s k; cases k with
  | succ _ => simp only [takes, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]; exact .ap (.ref rfl) R.unwrap (by intro j e; contradiction)
  | zero => cases s with | zero => exact .ap (.ref rfl) R.absorb (by intro j e; contradiction) | succ r => exact repeatUse p (.ref rfl) (h r)
def evalV (d r s k : Nat) : Term → Option V
  | var i => if i == d then some (s, k) else if i == d + 1 then some (r + 1, 0) else none
  | lam b => match evalV (d + 1) r s k b with | some v => some (box v) | none => none
  | app f a => match evalV d r s k f, evalV d r s k a with | some vf, some va => some (act vf va) | _, _ => none
theorem evalV_holds (h : evalV d r s k t = some v) (hx : Γ (d + 1) (C (r + 1) 0)) (hy : Γ d (C s k)) : holds Γ t v := by
  induction t generalizing d Γ v with
  | var i =>
    simp only [evalV] at h; split at h
    · rename_i e; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp e ▸ hy)
    · split at h
      · rename_i e; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp e ▸ hx)
      · contradiction
  | lam b ih => simp only [evalV] at h; cases hb : evalV (d + 1) r s k b with | none => simp [hb] at h | some _ => simp [hb] at h; subst h; exact wrapper (ih hb hx hy)
  | app f a il ir =>
    simp only [evalV] at h; cases hf : evalV d r s k f with
    | none => simp [hf] at h
    | some _ => cases ha : evalV d r s k a with | none => simp [hf, ha] at h | some _ => simp [hf, ha] at h; subst h; exact ap (il hf hx hy) (ir ha hx hy)
inductive Cap where | zcap (c : Nat) | cap (ba bb : Nat) deriving DecidableEq
def Cap.Holds (r : Nat) (v : V) : Cap → Prop | .zcap c => v.1 = 0 ∧ v.2 ≤ c | .cap ba bb => v.2 ≤ ba * r + bb
def Cap.box : Cap → Cap | .zcap c => .zcap (c + 1) | .cap a b => .cap a (b + 1)
def Cap.sub1 : Cap → Cap | .zcap c => .zcap (c - 1) | .cap 0 0 => .zcap 0 | .cap a b => .cap a (b - 1)
def Cap.subR1 : Cap → Cap | .zcap c => .zcap (c - 1) | .cap a b => if a ≤ 1 && b == 0 then .zcap 0 else .cap (a - 1) (b - 1)
def Cap.merge : Cap → Cap → Cap
  | .zcap c1, .zcap c2 => .zcap (max c1 c2) | .zcap c1, .cap a2 b2 => .cap a2 (max c1 b2)
  | .cap a1 b1, .zcap c2 => .cap a1 (max b1 c2) | .cap a1 b1, .cap a2 b2 => .cap (max a1 a2) (max b1 b2)
theorem Cap.box_sound {c : Cap} (h : c.Holds r v) : c.box.Holds r (Rates.box v) := by
  cases c <;> simp only [Cap.Holds, Cap.box, Rates.box] at h ⊢
  · exact ⟨h.1, by omega⟩
  · omega
theorem Cap.merge_l {c1 c2 : Cap} (h : c1.Holds r v) : (c1.merge c2).Holds r v := by
  cases c1 <;> cases c2 <;> simp only [Cap.Holds, Cap.merge] at h ⊢
  · exact ⟨h.1, Nat.le_trans h.2 (Nat.le_max_left _ _)⟩
  · exact Nat.le_trans h.2 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
  · exact Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  · exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_left _ _)) (Nat.le_max_left _ _))
theorem Cap.merge_r {c1 c2 : Cap} (h : c2.Holds r v) : (c1.merge c2).Holds r v := by
  cases c1 <;> cases c2 <;> simp only [Cap.Holds, Cap.merge] at h ⊢
  · exact ⟨h.1, Nat.le_trans h.2 (Nat.le_max_right _ _)⟩
  · exact Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  · exact Nat.le_trans h.2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
  · exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
theorem Cap.sub1_sound {c : Cap} (h : c.Holds r y) (s : Nat) : c.sub1.Holds r (act (s, 0) y) := by
  by_cases h0 : s = 0 ∨ y.2 < s
  · rw [show act (s, 0) y = (0, 0) by simp [act, h0]]; cases c.sub1 <;> simp [Cap.Holds]
  · rw [show act (s, 0) y = (y.1, y.2 - s) by simp [act, h0]]
    cases c with | zcap _ => exact ⟨h.1, by have := h.2; omega⟩ | cap ba bb => cases ba <;> cases bb <;> simp only [Cap.Holds, Cap.sub1] at h ⊢ <;> omega
theorem Cap.subR1_sound {c : Cap} (h : c.Holds r y) : c.subR1.Holds r (act (r + 1, 0) y) := by
  by_cases h0 : y.2 < r + 1
  · rw [show act (r + 1, 0) y = (0, 0) by simp [act, h0]]; cases c.subR1 <;> simp [Cap.Holds]
  · rw [show act (r + 1, 0) y = (y.1, y.2 - (r + 1)) by simp [act, h0]]
    cases c with
    | zcap _ => exact ⟨h.1, by have := h.2; omega⟩
    | cap ba bb =>
      simp only [Cap.Holds, Cap.subR1] at h ⊢
      by_cases hc : ba ≤ 1 ∧ bb = 0
      · exfalso; rcases hc with ⟨_, rfl⟩; cases ba with | zero => simp at h; omega | succ b => rw [show b = 0 by omega] at h; simp at h; omega
      · have hf : (decide (ba ≤ 1) && (bb == 0)) = false := by cases h1 : decide (ba ≤ 1) <;> cases h2 : (bb == 0) <;> simp_all
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases ba with | zero => simp at h ⊢; omega | succ b => simp only [Nat.add_sub_cancel, Nat.succ_mul] at h ⊢; omega
def Cap.actLow (c yb : Cap) : Cap := match c with
  | .zcap 0 => .zcap 0 | .zcap k => .zcap (k - 1) | .cap 0 0 => yb.sub1
  | .cap ba bb => (if ba == 0 then Cap.cap 0 (bb - 1) else Cap.cap ba bb).merge yb.sub1
theorem Cap.actLow_sound {c yb : Cap} (hx : c.Holds r vx) (hy : yb.Holds r vy) : (c.actLow yb).Holds r (act vx vy) := by
  cases c with
  | zcap k =>
    cases k with
    | zero => rw [show vx = (0, 0) from Prod.ext hx.1 (Nat.eq_zero_of_le_zero hx.2)]; simp [act, actLow, Cap.Holds]
    | succ _ =>
      simp only [Cap.Holds, actLow, act] at hx ⊢; split
      · exact ⟨hx.1, by omega⟩
      · split
        · exact ⟨rfl, Nat.zero_le _⟩
        · omega
  | cap ba bb =>
    by_cases h0 : vx.2 = 0
    · have ha := Cap.sub1_sound hy vx.1; rw [show vx = (vx.1, 0) from Prod.ext rfl h0]
      cases ba <;> cases bb <;> simp only [actLow] <;> first | exact ha | exact Cap.merge_r ha
    · have hpos : vx.2 > 0 := by omega
      cases ba with
      | zero => cases bb with | zero => simp [Cap.Holds] at hx; omega | succ _ => apply Cap.merge_l; simp [Cap.Holds, act, hpos] at hx ⊢; omega
      | succ _ => apply Cap.merge_l; simp [Cap.Holds, act, hpos] at hx ⊢; omega
inductive Sym where | cap (c : Cap) | x (c : Nat) | y (a b add ta tb : Nat) (below : Cap) deriving DecidableEq
def Sym.Holds (r s k : Nat) (v : V) : Sym → Prop
  | .cap c => c.Holds r v | .x c => v = (r + 1, c)
  | .y a b add ta tb below => (ta * r + tb ≤ k → a * r + b ≤ k + add ∧ v = (s, k + add - (a * r + b))) ∧ (k < ta * r + tb → below.Holds r v)
def symBox : Sym → Sym | .cap c => .cap c.box | .x c => .x (c + 1) | .y a b add ta tb below => .y a b (add + 1) ta tb below.box
theorem symBox_sound (h : sv.Holds r s k v) : (symBox sv).Holds r s k (box v) := by
  cases sv with
  | cap _ => exact Cap.box_sound h | x _ => rw [Sym.Holds] at h; subst h; rfl
  | y _ _ _ _ _ _ => refine ⟨fun hk => ?_, fun hk => Cap.box_sound (h.2 hk)⟩; obtain ⟨le, eq⟩ := h.1 hk; subst eq; exact ⟨by omega, by simp [box]; omega⟩
theorem mul_sub_bound (r ka a : Nat) : ka * r ≤ (ka - a) * r + a * r := by
  by_cases h : a ≤ ka
  · rw [← Nat.add_mul, Nat.sub_add_cancel h]; exact Nat.le_refl _
  · have := Nat.mul_le_mul_right r (Nat.le_of_not_ge h); omega
def belowCap (sv : Sym) (ka kb : Nat) : Cap := match sv with
  | .cap c => c | .x c => .cap 0 c
  | .y a b add ta tb below => if ka ≤ ta && kb ≤ tb then below else below.merge (.cap (ka - a) (if kb > 0 then kb - 1 + add - b else add - b))
theorem belowCap_sound (h : sv.Holds r s k v) (hk : k < ka * r + kb) : (belowCap sv ka kb).Holds r v := by
  cases sv with
  | cap _ => exact h | x _ => rw [Sym.Holds] at h; subst h; simp [belowCap, Cap.Holds]
  | y a b add ta tb below =>
    simp only [belowCap]; split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      have := Nat.add_le_add (Nat.mul_le_mul_right r c.1) c.2; exact h.2 (by omega)
    · by_cases hlt : k < ta * r + tb
      · exact Cap.merge_l (h.2 hlt)
      · apply Cap.merge_r; obtain ⟨le, eq⟩ := h.1 (Nat.le_of_not_lt hlt); subst eq
        have hm := mul_sub_bound r ka a; split <;> simp only [Cap.Holds] <;> omega
def symAct (sx sy : Sym) : Option Sym := match sx with
  | .cap (.zcap c) => some (.cap (.zcap (c - 1)))
  | .cap c => match sy with | .cap c2 => some (.cap (c.actLow c2)) | .x k => some (.cap (c.actLow (.cap 0 k))) | .y .. => none
  | .x (c + 1) => some (.x c)
  | .x 0 => match sy with
    | .cap c => some (.cap c.subR1) | .x c => some (.cap (Cap.cap 0 c).subR1)
    | .y a b add ta tb below =>
      let na := a + 1; let d := min (b + 1) add; let nb := b + 1 - d; let nadd := add - d
      let bOk := below.subR1; let nta := max ta na; let ntb := max tb nb
      let nbelow := if ta ≤ na && tb ≤ nb && nadd == 0 then bOk else bOk.merge (.cap (nta - na) (if ntb > 0 then ntb - 1 + nadd - nb else nadd - nb - 1))
      some (.y na nb nadd nta ntb nbelow)
  | .y a b add ta tb below =>
    let d := min (b + 1) add; let nb := b + 1 - d; let nadd := add - d
    let nta := max ta a; let ntb := max tb nb; let yb := belowCap sy nta ntb; let cLow := below.actLow yb
    let nbelow := if nta ≤ ta && ntb ≤ tb then cLow
      else if nadd == 0 && nta == a && ntb == nb && a ≤ ta && b ≤ tb + add then cLow.merge yb.sub1
      else (cLow.merge yb.sub1).merge (belowCap sx nta ntb)
    some (.y a nb nadd nta ntb nbelow)
theorem symAct_sound (hx : sx.Holds r s k vx) (hy : sy.Holds r s k vy) (heq : symAct sx sy = some sv) :
    sv.Holds r s k (act vx vy) := by
  cases sx with
  | cap c =>
    cases c with
    | zcap k =>
      cases Option.some.inj heq; cases k with
      | zero => rw [show vx = (0, 0) from Prod.ext hx.1 (Nat.eq_zero_of_le_zero hx.2)]; simp [act, Sym.Holds, Cap.Holds]
      | succ _ =>
        simp only [Sym.Holds, Cap.Holds, act] at hx ⊢; split
        · exact ⟨hx.1, by omega⟩
        · split
          · exact ⟨rfl, Nat.zero_le _⟩
          · omega
    | cap _ _ =>
      cases sy with
      | cap _ => cases Option.some.inj heq; exact Cap.actLow_sound hx hy
      | x k => cases Option.some.inj heq; rw [Sym.Holds] at hy; subst hy; exact Cap.actLow_sound hx (by simp [Cap.Holds] : (Cap.cap 0 k).Holds r (r + 1, k))
      | y _ _ _ _ _ _ => simp [symAct] at heq
  | x c =>
    cases c with
    | succ _ => cases Option.some.inj heq; rw [Sym.Holds] at hx; subst hx; simp [act, Sym.Holds]
    | zero =>
      rw [Sym.Holds] at hx; subst hx; cases sy with
      | cap _ => cases Option.some.inj heq; exact Cap.subR1_sound hy
      | x c => cases Option.some.inj heq; rw [Sym.Holds] at hy; subst hy; exact Cap.subR1_sound (c := .cap 0 c) (by simp [Cap.Holds])
      | y a b add ta tb below =>
        cases Option.some.inj heq; dsimp only [Sym.Holds]
        have hm1 : ta * r + tb ≤ max ta (a + 1) * r + max tb (b + 1 - min (b + 1) add) := Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
        have hm2 : (a + 1) * r + (b + 1 - min (b + 1) add) ≤ max ta (a + 1) * r + max tb (b + 1 - min (b + 1) add) := Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · obtain ⟨le, eq⟩ := hy.1 (Nat.le_trans hm1 hk); subst eq; have h1 : (a + 1) * r = a * r + r := Nat.succ_mul a r
          simp only [act, Nat.not_lt_zero, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_or]
          have hge : r + 1 ≤ k + add - (a * r + b) := by omega
          simp only [Nat.not_lt_of_ge hge, ↓reduceIte]; exact ⟨by omega, by simp; omega⟩
        · by_cases hlt : k < ta * r + tb
          · have hb := Cap.subR1_sound (hy.2 hlt); split
            · exact hb
            · exact Cap.merge_l hb
          · obtain ⟨le, eq⟩ := hy.1 (Nat.le_of_not_lt hlt); subst eq; have h1 : (a + 1) * r = a * r + r := Nat.succ_mul a r
            split
            · rename_i cond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
              rw [Nat.max_eq_right cond.1.1, Nat.max_eq_right cond.1.2] at hk
              rw [show act (r + 1, 0) (s, k + add - (a * r + b)) = (0, 0) by simp [act, show k + add - (a * r + b) < r + 1 by omega]]
              cases below.subR1 <;> simp [Cap.Holds]
            · apply Cap.merge_r; have hm := mul_sub_bound r (max ta (a + 1)) (a + 1)
              simp only [act, Nat.not_lt_zero, ↓reduceIte]; split
              · split <;> simp [Cap.Holds]
              · split <;> simp only [Cap.Holds] <;> omega
  | y a b add ta tb below =>
    cases Option.some.inj heq; dsimp only [Sym.Holds]
    have hm1 : ta * r + tb ≤ max ta a * r + max tb (b + 1 - min (b + 1) add) := Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
    have hm2 : a * r + (b + 1 - min (b + 1) add) ≤ max ta a * r + max tb (b + 1 - min (b + 1) add) := Nat.add_le_add (Nat.mul_le_mul_right r (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨le, eq⟩ := hx.1 (Nat.le_trans hm1 hk); subst eq
      simp only [act, show k + add - (a * r + b) > 0 by omega, ↓reduceIte]; exact ⟨by omega, by simp; omega⟩
    · have hyb := belowCap_sound hy hk; split
      · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        have := Nat.add_le_add (Nat.mul_le_mul_right r c.1) c.2; exact Cap.actLow_sound (hx.2 (by omega)) hyb
      · by_cases hlt : k < ta * r + tb
        · have hl := Cap.actLow_sound (hx.2 hlt) hyb; split
          · exact Cap.merge_l hl
          · exact Cap.merge_l (Cap.merge_l hl)
        · obtain ⟨le, eq⟩ := hx.1 (Nat.le_of_not_lt hlt); subst eq; split
          · rename_i cond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
            rw [show k + add - (a * r + b) = 0 by rw [cond.1.1.1.2, cond.1.1.2] at hk; omega]; exact Cap.merge_r (Cap.sub1_sound hyb s)
          · by_cases hz : k + add - (a * r + b) = 0
            · rw [hz]; exact Cap.merge_l (Cap.merge_r (Cap.sub1_sound hyb s))
            · apply Cap.merge_r; have hcx := belowCap_sound hx hk; have hpos : k + add - (a * r + b) > 0 := by omega
              cases hcap : belowCap (.y a b add ta tb below) (max ta a) (max tb (b + 1 - min (b + 1) add)) with
              | zcap _ => rw [hcap] at hcx; simp only [Cap.Holds, act, hpos, ↓reduceIte] at hcx ⊢; exact ⟨hcx.1, by omega⟩
              | cap _ _ => rw [hcap] at hcx; simp only [Cap.Holds, act, hpos, ↓reduceIte] at hcx ⊢; omega
def evalSym (d : Nat) : Term → Option Sym
  | var i => if i == d then some (.y 0 0 0 0 0 (.zcap 0)) else if i == d + 1 then some (.x 0) else none
  | lam b => match evalSym (d + 1) b with | some v => some (symBox v) | none => none
  | app f a => match evalSym d f, evalSym d a with | some sf, some sa => symAct sf sa | _, _ => none
theorem evalSym_sound (h : evalSym d t = some sv) (r s k : Nat) : ∃ v, evalV d r s k t = some v ∧ sv.Holds r s k v := by
  induction t generalizing d sv with
  | var i =>
    simp only [evalSym, evalV] at h ⊢; split at h
    · rename_i e; simp only [e, ↓reduceIte]; cases Option.some.inj h; exact ⟨(s, k), rfl, ⟨fun _ => ⟨by omega, by simp⟩, fun hk => by omega⟩⟩
    · rename_i e1; simp only [e1]; split at h
      · rename_i e2; simp only [e2, ↓reduceIte]; cases Option.some.inj h; exact ⟨(r + 1, 0), rfl, rfl⟩
      · contradiction
  | lam b ih => simp only [evalSym, evalV] at h ⊢; cases hb : evalSym (d + 1) b with | none => simp [hb] at h | some _ => simp [hb] at h; subst h; obtain ⟨v, hv, hh⟩ := ih hb; exact ⟨box v, by simp [hv], symBox_sound hh⟩
  | app f a il ir =>
    simp only [evalSym, evalV] at h ⊢; cases hf : evalSym d f with
    | none => simp [hf] at h
    | some _ => cases ha : evalSym d a with | none => simp [hf, ha] at h | some _ => simp [hf, ha] at h; obtain ⟨vf, hvf, hhf⟩ := il hf; obtain ⟨va, hva, hha⟩ := ir ha; exact ⟨act vf va, by simp [hvf, hva], symAct_sound hhf hha h⟩
theorem evalSym_takes (h : evalSym 0 z = some (.y a (b + 1) 0 a (b + 1) (.zcap 0))) (r s k : Nat) :
    holds (push (push Γ (some (C (r + 1) 0))) (some (C s k))) z (takes (a * r + b + 1) s k) := by
  obtain ⟨v, hv, hh⟩ := evalSym_sound h r s k
  have hm := evalV_holds hv (Γ := push (push Γ (some (C (r + 1) 0))) (some (C s k))) rfl rfl
  have eq : v = takes (a * r + b + 1) s k := by
    by_cases hk : a * r + (b + 1) ≤ k
    · obtain ⟨_, e⟩ := hh.1 hk; rw [e, takes, ite_eq_left (by omega)]; simp [Nat.add_assoc]
    · have hb := hh.2 (by omega); rw [takes, ite_eq_right (by omega)]; exact Prod.ext hb.1 (Nat.eq_zero_of_le_zero hb.2)
  exact eq ▸ hm
def stripLams : Nat → Term → Option Term | 0, t => some t | n + 1, lam b => stripLams n b | _, _ => none
theorem stripLams_bad (h : stripLams n t = some u) (bad : ¬ HasNormalForm u) : ¬ HasNormalForm t := by
  induction n generalizing t with
  | zero => cases Option.some.inj h; exact bad
  | succ _ ih => cases t with | lam b => rintro ⟨v, s, nf⟩; obtain ⟨w, p, a, _⟩ := Limb.Recurrence.project (.under (.here (t := b))) s nf; exact ih h ⟨w, p, a⟩ | _ => contradiction
def stripExtra : Nat → Term → Option Term | 0, t => some t | n + 1, app f _ => stripExtra n f | _, _ => none
theorem stripExtra_holds (h : stripExtra n t = some u) (hu : holds Γ u (0, 0)) : holds Γ t (0, 0) := by
  induction n generalizing t with | zero => cases Option.some.inj h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) R.absorb (by intro j e; contradiction) | _ => contradiction
def stripIter : Nat → Term → Option Term | 0, t => some t | n + 1, app (var 0) b => stripIter n b | _, _ => none
theorem stripIter_eq (h : stripIter n t = some u) : t = iter n (var 0) u := by
  induction n generalizing t with
  | zero => cases Option.some.inj h; rfl
  | succ _ ih =>
    cases t with
    | app f _ =>
      cases f with
      | var i => cases i with | zero => rw [iter, ih h] | succ _ => contradiction
      | _ => contradiction
    | _ => contradiction
def verified (n : Nat) (pre : List Path) (lams extra p a b : Nat) : Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : stripLams lams v with
    | none => none
    | some u =>
      match he : stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then
          match hf : f with
          | lam body =>
            match hi : stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : evalSym 0 z = some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, dec, backwards hw (stripLams_bad hl (noNormalForm safe (stripExtra_holds he (by
                  have hF : ∀ Γ, holds Γ (lam (iter (p + 1) (var 0) (lam z))) (1, 0) := fun Γ =>
                    finish p (fun r => a * r + b + 1) (fun r => function (evalSym_takes hsym r))
                  rw [← hfg, hf, stripIter_eq hi]; exact use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  let ["A", ns, pre, ls, es, ps, as, bs] := line.trimAscii.toString.splitOn " " | none
  let n ← ns.toNat?; let z ← verified n (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← ps.toNat?) (← as.toNat?) (← bs.toNat?)
  return ⟨n, z.down⟩
#guard (checkLine "A 5877801 r 0 0 0 3 1").isSome
#guard (checkLine "A 17448489 r 0 0 0 2 1").isSome
#guard (checkLine "A 18770409 r 0 0 0 1 0").isSome
#guard (checkLine "A 50289129 r 0 0 0 1 0").isSome
#guard (checkLine "A 52900161 r 0 1 0 3 1").isSome
#guard (checkLine "A 31374377 r 1 0 1 2 0").isSome
#guard (checkLine "A 0 - 0 0 0 1 0").isNone
#guard (checkLine "A 21185 r 0 0 0 1 0").isNone
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Rate rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate rate LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Rate count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do throw (IO.userError s!"Expected {expected} rates, read {count}")
  IO.println s!"Verified {count} affine-rate divergences"
end Limb.Theory.Rates
