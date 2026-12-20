import Verify
import Height
import Recurrence
import Theory.DecoratedChurch
import Theory.WordMachinesCore

/-!
`KrivineParam.lean` — Parametric Stack-Polymorphic Inductive Krivine Return (`BKP`).

100% pure-beta, sound for BOTH `λK` and `λI` via `KMove` (`kmove_acc`) and
polymorphic stack tails (`head_applyArgs`).
Wire format: `BKP <bits> <payload...>` decoded by total parser `parseParamCert`.
Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`,
standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Limb.Theory.KrivineParam
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Recurrence Limb.Verify
open Limb.Theory.WordMachines Limb.Theory.DecoratedChurch

-- Section 1: `RClose`, `KMove`, `kmove_acc`, and Polymorphic Stack Tail
inductive RClose (R : Term → Term → Prop) : Bool → Term → Term → Prop where
  | refl : RClose R false t t | step : R t u → RClose R s u v → RClose R true t v | relax : RClose R true t u → RClose R false t u

theorem RClose.single {R} (h : R t u) : RClose R true t u := .step h .refl
theorem RClose.trans {R} : ∀ {s1 s2 t u v}, RClose R s1 t u → RClose R s2 u v → RClose R (s1 || s2) t v
  | _, _, _, _, _, .refl, q => q | _, _, _, _, _, .step h p, q => .step h (p.trans q)
  | _, false, _, _, _, .relax p, q => .relax (p.trans q) | _, true, _, _, _, .relax p, q => by simpa using p.trans q
theorem RClose.weaken {R} : ∀ {s1 s2 t u}, (s2 = true → s1 = true) → RClose R s1 t u → RClose R s2 t u
  | true, true, _, _, _, p | false, false, _, _, _, p => p | true, false, _, _, _, p => .relax p | false, true, _, _, h, _ => by cases h rfl
theorem RClose.map {R S} (f : ∀ {a b}, R a b → S a b) : ∀ {s t u}, RClose R s t u → RClose S s t u
  | _, _, _, .refl => .refl | _, _, _, .step h p => .step (f h) (p.map f) | _, _, _, .relax p => .relax (p.map f)

inductive KMove : Term → Term → Prop where
  | head : Head t u → KMove t u | lam : KMove (lam b) b
  | rig : Recurrence.Neutral f → KMove (app f a) a | rigL : Recurrence.Neutral f → KMove (app f a) f

theorem kmove_hasNF {t u : Term} (m : KMove t u) (h : HasNormalForm t) : HasNormalForm u := by
  obtain ⟨v, s, nf⟩ := h; cases m with
  | head hp => obtain ⟨_, r, z⟩ := confluence (.next hp.beta .refl) s; rw [← Recurrence.same z nf] at r; exact ⟨v, r, nf⟩
  | lam => obtain ⟨b', rfl, sb⟩ := splitLam s rfl; exact ⟨b', sb, fun ⟨_, q⟩ => nf ⟨_, .body q⟩⟩
  | rig hn => obtain ⟨_, a', rfl, _, sa⟩ := splitApp s rfl hn; exact ⟨a', sa, fun ⟨_, q⟩ => nf ⟨_, .right q⟩⟩
  | rigL hn => obtain ⟨f', _, rfl, sf, _⟩ := splitApp s rfl hn; exact ⟨f', sf, fun ⟨_, q⟩ => nf ⟨_, .left q⟩⟩

theorem rclose_kmove_hasNF {s t u} (m : RClose KMove s t u) (h : HasNormalForm t) : HasNormalForm u := by
  induction m with | refl => exact h | step k _ ih => exact ih (kmove_hasNF k h) | relax _ ih => exact ih h

/-- Core soundness theorem: `KMove` is well-founded on all normalizing terms (sound for λK & λI). -/
theorem kmove_acc {t : Term} (h : HasNormalForm t) : Acc (fun y x => KMove x y) t := by
  suffices ∀ m1 m2 t v, Steps t v → Normal v → Recurrence.size v ≤ m1 → Stops t m2 → Acc (fun y x => KMove x y) t by
    obtain ⟨v, s, nf⟩ := h; obtain ⟨k, hs⟩ := Height.standard ⟨v, s, nf⟩; exact this (Recurrence.size v) k t v s nf (Nat.le_refl _) hs
  intro m1; induction m1 using Nat.strongRecOn with | ind m1 ih1 =>
  intro m2; induction m2 using Nat.strongRecOn with | ind m2 ih2 =>
  intro t v s nf le hs; refine Acc.intro t (fun u hu => ?_)
  have sub {u' v'} (su : Steps u' v') (nfu : Normal v') (lt : Recurrence.size v' < m1) :=
    let ⟨k, hk⟩ := Height.standard ⟨v', su, nfu⟩; ih1 (Recurrence.size v') lt k u' v' su nfu (Nat.le_refl _) hk
  cases hu with
  | head hp => obtain ⟨_, r, z⟩ := confluence (.next hp.beta .refl) s; rw [← Recurrence.same z nf] at r; obtain ⟨k, lt, hk⟩ := hs.tail hp; exact ih2 k lt u v r nf le hk
  | lam => obtain ⟨_, rfl, sb⟩ := splitLam s rfl; exact sub sb (fun ⟨_, q⟩ => nf ⟨_, .body q⟩) (by rw [Recurrence.size] at le; omega)
  | rig hn => obtain ⟨_, _, rfl, _, sa⟩ := splitApp s rfl hn; exact sub sa (fun ⟨_, q⟩ => nf ⟨_, .right q⟩) (by rw [Recurrence.size] at le; omega)
  | rigL hn => obtain ⟨_, _, rfl, sf, _⟩ := splitApp s rfl hn; exact sub sf (fun ⟨_, q⟩ => nf ⟨_, .left q⟩) (by rw [Recurrence.size] at le; omega)

theorem kmove_chain {α : Type} (P : α → Term) (step : ∀ a, ∃ b, RClose KMove true (P a) (P b)) (a : α) : ¬ HasNormalForm (P a) := by
  intro hnf
  have walk : ∀ t, Acc (fun y x => KMove x y) t → ∀ s c, RClose KMove s t (P c) → False := by
    intro t ha; induction ha with | intro x _ ih => intro s c hc; cases hc with
    | refl => obtain ⟨d, hd⟩ := step c; cases hd with | step k q => exact ih _ k _ d q
    | step k q => exact ih _ k _ c q | relax q => cases q with | step k q' => exact ih _ k _ c q'
  exact walk _ (kmove_acc hnf) false a .refl

theorem head_app_left {s f g} (a : Term) (h : RClose Head s f g) : RClose Head s (app f a) (app g a) := by
  induction h with | refl => exact .refl | step k _ ih => exact .step (.left k) ih | relax _ ih => exact .relax ih

/-- Polymorphic stack tail lemma: pure `Head` reduction is invariant under arbitrary trailing `rest`. -/
theorem head_applyArgs {s f g} (h : RClose Head s f g) (rest : List Term) : RClose Head s (applyArgs f rest) (applyArgs g rest) := by
  induction rest generalizing f g with | nil => exact h | cons a _ ih => exact ih (head_app_left a h)

theorem neutral_applyArgs {f : Term} (hf : Recurrence.Neutral f) (xs : List Term) : Recurrence.Neutral (applyArgs f xs) := by
  induction xs generalizing f with | nil => exact hf | cons _ _ ih => exact ih (.ap hf)

theorem kmove_pick_arg {f a : Term} (hf : Recurrence.Neutral f) (pre suf : List Term) : RClose KMove true (applyArgs f (pre ++ a :: suf)) a := by
  have drop : ∀ {g}, Recurrence.Neutral g → ∀ xs, RClose KMove false (applyArgs g xs) g := by
    intro g hg xs; induction xs generalizing g with | nil => exact .refl | cons _ _ ih => exact (ih (.ap hg)).trans (.relax (.single (.rigL hg)))
  rw [applyArgs_append]; show RClose KMove true (applyArgs (app (applyArgs f pre) a) suf) a
  have hnf := neutral_applyArgs hf pre; simpa using (drop (.ap hnf) suf).trans (.single (.rig hnf))

-- Section 2: Wrappers, `PTerm`, `PStkItem`, Semantics & Substitution Lemmas
def wrapN (w : Term) : Nat → Term → Term | 0, x => x | n + 1, x => subst 0 (wrapN w n x) w
def repList : Nat → List Term → List Term | 0, _ => [] | n + 1, blk => blk ++ repList n blk

theorem wrapN_add (w a b x) : wrapN w (a + b) x = wrapN w a (wrapN w b x) := by
  induction a with | zero => simp [wrapN] | succ _ ih => simp only [Nat.succ_add, wrapN, ih]
theorem repList_add (a b blk) : repList (a + b) blk = repList a blk ++ repList b blk := by
  induction a with | zero => simp [repList] | succ _ ih => simp [Nat.succ_add, repList, ih, List.append_assoc]
theorem closed_lift_eq {d k : Nat} {t : Term} (hle : d ≤ k) (h : closed d t = true) : lift k t = t := by
  induction t generalizing d k with
  | var i => simp only [closed, decide_eq_true_eq] at h; simp [lift, show i < k by omega]
  | lam _ ih => exact congrArg lam (ih (Nat.succ_le_succ hle) h) | app _ _ f a => simp only [closed, Bool.and_eq_true] at h; rw [lift, f hle h.1, a hle h.2]
theorem wrapN_lift {w} (hw : closed 1 w = true) (k n x) : lift k (wrapN w n x) = wrapN w n (lift k x) := by
  induction n with | zero => rfl | succ _ ih => simp only [wrapN]; rw [lift_sub_hi _ _ (Nat.zero_le k), ih, closed_lift_eq (Nat.succ_le_succ (Nat.zero_le k)) hw]
theorem wrapN_subst {w} (hw : closed 1 w = true) (k u n x) : subst k u (wrapN w n x) = wrapN w n (subst k u x) := by
  induction n with | zero => rfl | succ _ ih => simp only [wrapN]; rw [sub_sub _ _ _ (Nat.zero_le k), ih, closed_subst (Nat.succ_le_succ (Nat.zero_le k)) hw]
theorem lift_lift0 {k d} (hle : k ≤ d) (x : Term) : lift k (lift0 d x) = lift0 (d + 1) x := by
  induction d generalizing k with
  | zero => cases k with | zero => rfl | succ _ => omega
  | succ d ih => cases k with | zero => rfl | succ k => show lift (k + 1) (lift 0 (lift0 d x)) = lift 0 (lift0 (d + 1) x); rw [← lift_lift (lift0 d x) (Nat.zero_le k), ih (Nat.le_of_succ_le_succ hle)]

inductive PTerm where | bvar (i : Nat) | tvar (i : Nat) | lam (b : PTerm) | app (f a : PTerm) | wrap (wid a b : Nat) (base : PTerm) deriving DecidableEq
inductive PStkItem where | single (t : PTerm) | rep (a b : Nat) (blk : List PTerm) deriving DecidableEq

def PTerm.fromTerm : Term → PTerm | .var i => .bvar i | .lam b => .lam (fromTerm b) | .app f a => .app (fromTerm f) (fromTerm a)
def PTerm.plift (cut : Nat) : PTerm → PTerm
  | .bvar i => .bvar (if i < cut then i else i + 1) | .tvar i => .tvar i | .lam b => .lam (b.plift (cut + 1))
  | .app f a => .app (f.plift cut) (a.plift cut) | .wrap wid a b base => .wrap wid a b (base.plift cut)
def PTerm.plift0 : Nat → PTerm → PTerm | 0, t => t | k + 1, t => (plift0 k t).plift 0
def PTerm.psubst : PTerm → Nat → PTerm → PTerm
  | .bvar i, k, u => if i < k then .bvar i else if i == k then u else .bvar (i - 1) | .tvar i, _, _ => .tvar i
  | .lam b, k, u => .lam (b.psubst (k + 1) (u.plift 0)) | .app f a, k, u => .app (f.psubst k u) (a.psubst k u) | .wrap wid a b base, k, u => .wrap wid a b (base.psubst k u)
def PTerm.inst (c d : Nat) (env : List PTerm) (bd : Nat) : PTerm → PTerm
  | .bvar i => .bvar i | .tvar i => (env.getD i (.bvar 0)).plift0 bd | .lam b => .lam (b.inst c d env (bd + 1))
  | .app f a => .app (f.inst c d env bd) (a.inst c d env bd) | .wrap wid a b base => .wrap wid (a * c) (a * d + b) (base.inst c d env bd)
def instStk (c d : Nat) (env : List PTerm) : List PStkItem → List PStkItem
  | [] => [] | .single t :: ss => .single (t.inst c d env 0) :: instStk c d env ss
  | .rep a b blk :: ss => .rep (a * c) (a * d + b) (blk.map (PTerm.inst c d env 0)) :: instStk c d env ss
def PTerm.shiftN (c d : Nat) : PTerm → PTerm
  | .lam b => .lam (b.shiftN c d) | .app f a => .app (f.shiftN c d) (a.shiftN c d) | .wrap wid a b base => .wrap wid (a * c) (a * d + b) (base.shiftN c d) | p => p
def shiftNStk (c d : Nat) : List PStkItem → List PStkItem
  | [] => [] | .single t :: ss => .single (t.shiftN c d) :: shiftNStk c d ss | .rep a b blk :: ss => .rep (a * c) (a * d + b) (blk.map (PTerm.shiftN c d)) :: shiftNStk c d ss
def PTerm.eval (ws : List Term) (d n : Nat) (xs : Nat → Term) : PTerm → Term
  | .bvar i => .var i | .tvar i => lift0 d (xs i) | .lam b => .lam (b.eval ws (d + 1) n xs)
  | .app f a => .app (f.eval ws d n xs) (a.eval ws d n xs) | .wrap wid a b base => wrapN (ws.getD wid (.var 0)) (a * n + b) (base.eval ws d n xs)
def evalStk (ws : List Term) (d n : Nat) (xs : Nat → Term) : List PStkItem → List Term
  | [] => [] | .single t :: ss => t.eval ws d n xs :: evalStk ws d n xs ss | .rep a b blk :: ss => repList (a * n + b) (blk.map (PTerm.eval ws d n xs)) ++ evalStk ws d n xs ss
def WOk (ws : List Term) : Prop := ∀ i, closed 1 (ws.getD i (.var 0)) = true

theorem lin_eq (a c dv n b : Nat) : a * c * n + (a * dv + b) = a * (c * n + dv) + b := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
theorem evalStk_append (ws d n xs s1 s2) : evalStk ws d n xs (s1 ++ s2) = evalStk ws d n xs s1 ++ evalStk ws d n xs s2 := by
  induction s1 with | nil => rfl | cons it _ ih => cases it <;> simp [evalStk, ih, List.append_assoc]
theorem eval_fromTerm (ws d n xs) (t : Term) : (PTerm.fromTerm t).eval ws d n xs = t := by
  induction t generalizing d with | var _ => rfl | lam _ ih => exact congrArg lam (ih _) | app _ _ f a => simp [PTerm.fromTerm, PTerm.eval, f, a]
theorem eval_plift {ws} (hw : WOk ws) (e : PTerm) : ∀ {d cut} (_ : cut ≤ d) n xs, (e.plift cut).eval ws (d + 1) n xs = lift cut (e.eval ws d n xs) := by
  induction e with
  | bvar _ => intros; simp [PTerm.plift, PTerm.eval, lift] | tvar _ => intro _ _ hle _ _; simp [PTerm.plift, PTerm.eval, lift_lift0 hle]
  | lam _ ih => intro _ _ hle _ _; exact congrArg lam (ih (Nat.succ_le_succ hle) _ _)
  | app _ _ f a => intro _ _ hle _ _; simp only [PTerm.plift, PTerm.eval, lift, f hle, a hle]
  | wrap wid _ _ _ ih => intro _ _ hle _ _; simp only [PTerm.plift, PTerm.eval, ih hle, wrapN_lift (hw wid)]
theorem eval_plift0 {ws} (hw : WOk ws) (e : PTerm) (d bd n xs) : (e.plift0 bd).eval ws (d + bd) n xs = lift0 bd (e.eval ws d n xs) := by
  induction bd with | zero => rfl | succ bd ih => rw [PTerm.plift0, ← Nat.add_assoc, eval_plift hw _ (Nat.zero_le _), ih]; rfl
theorem eval_psubst {ws} (hw : WOk ws) (e : PTerm) :
    ∀ (u : PTerm) {d k} (_ : k ≤ d) n xs, (e.psubst k u).eval ws d n xs = subst k (u.eval ws d n xs) (e.eval ws (d + 1) n xs) := by
  induction e with
  | bvar i =>
    intro u d k _ n xs; simp only [PTerm.psubst, PTerm.eval, subst]
    by_cases h1 : i < k; · simp [h1, PTerm.eval]
    by_cases h2 : i = k; · subst h2; simp [h1]
    simp [h1, h2, beq_false_of_ne h2, PTerm.eval]
  | tvar _ => intro _ _ _ hle _ _; simp [PTerm.psubst, PTerm.eval, ← lift_lift0 hle, sub_lift]
  | lam _ ih => intro u d _ hle _ _; simp only [PTerm.psubst, PTerm.eval, subst]; rw [ih _ (Nat.succ_le_succ hle), eval_plift hw u (Nat.zero_le d)]
  | app _ _ f a => intro u _ _ hle _ _; simp only [PTerm.psubst, PTerm.eval, subst, f u hle, a u hle]
  | wrap wid _ _ _ ih => intro u _ _ hle _ _; simp only [PTerm.psubst, PTerm.eval, ih u hle, wrapN_subst (hw wid)]
theorem eval_inst {ws} (hw : WOk ws) (c dv d n xs) (env : List PTerm) : ∀ (bd : Nat) (p : PTerm),
    (p.inst c dv env bd).eval ws (d + bd) n xs = p.eval ws bd (c * n + dv) (fun i => (env.getD i (.bvar 0)).eval ws d n xs) := by
  intro bd p; induction p generalizing bd with
  | bvar _ => rfl | tvar _ => exact eval_plift0 hw _ d bd n xs | lam _ ih => exact congrArg lam (ih (bd + 1))
  | app _ _ f a => simp only [PTerm.inst, PTerm.eval, f, a] | wrap _ _ _ _ ih => simp only [PTerm.inst, PTerm.eval, ih, lin_eq]
theorem eval_inst0 {ws} (hw : WOk ws) (c dv d n xs env) (p : PTerm) :
    (p.inst c dv env 0).eval ws d n xs = p.eval ws 0 (c * n + dv) (fun i => (env.getD i (.bvar 0)).eval ws d n xs) := eval_inst hw c dv d n xs env 0 p
theorem evalStk_inst {ws} (hw : WOk ws) (c dv d n xs env) (s : List PStkItem) :
    evalStk ws d n xs (instStk c dv env s) = evalStk ws 0 (c * n + dv) (fun i => (env.getD i (.bvar 0)).eval ws d n xs) s := by
  induction s with | nil => rfl | cons it _ ih => cases it with
  | single t => simp only [instStk, evalStk, ih]; exact congrArg (· :: _) (eval_inst0 hw c dv d n xs env t)
  | rep _ _ blk =>
    have hm : blk.map (PTerm.eval ws d n xs ∘ PTerm.inst c dv env 0) = blk.map (PTerm.eval ws 0 (c * n + dv) (fun i => (env.getD i (.bvar 0)).eval ws d n xs)) :=
      List.map_congr_left (fun t _ => eval_inst0 hw c dv d n xs env t)
    simp only [instStk, evalStk, ih, List.map_map, hm, lin_eq]
theorem eval_shiftN (ws c dv d n xs) (p : PTerm) : (p.shiftN c dv).eval ws d n xs = p.eval ws d (c * n + dv) xs := by
  induction p generalizing d with | bvar _ | tvar _ => rfl | lam _ ih => exact congrArg lam (ih _) | app _ _ f a => simp only [PTerm.shiftN, PTerm.eval, f, a] | wrap _ _ _ _ ih => simp only [PTerm.shiftN, PTerm.eval, ih, lin_eq]
theorem evalStk_shiftN (ws c dv d n xs) (s : List PStkItem) : evalStk ws d n xs (shiftNStk c dv s) = evalStk ws d (c * n + dv) xs s := by
  induction s with | nil => rfl | cons it _ ih => cases it with | single _ => simp only [shiftNStk, evalStk, ih, eval_shiftN] | rep _ _ blk =>
    have hm : blk.map (PTerm.eval ws d n xs ∘ PTerm.shiftN c dv) = blk.map (PTerm.eval ws d (c * n + dv) xs) := List.map_congr_left (fun t _ => eval_shiftN ws c dv d n xs t)
    simp only [shiftNStk, evalStk, ih, List.map_map, hm, lin_eq]

-- Section 3: Decidable Equivalence (`pEquiv`, `stkPrefixEquiv`) & Soundness
def flattenWrap : PTerm → PTerm
  | .wrap wid a b base => match flattenWrap base with
    | .wrap wid2 a2 b2 base2 => if wid == wid2 then .wrap wid (a + a2) (b + b2) base2 else .wrap wid a b (.wrap wid2 a2 b2 base2)
    | inner => .wrap wid a b inner
  | other => other
theorem eval_flattenWrap (ws d n xs) (p : PTerm) : (flattenWrap p).eval ws d n xs = p.eval ws d n xs := by
  induction p with
  | wrap wid a b base ih =>
    simp only [flattenWrap]; generalize flattenWrap base = inner at ih ⊢; cases inner with
    | wrap wid2 a2 b2 base2 =>
      by_cases hw : wid == wid2
      · simp only [hw, ↓reduceIte, PTerm.eval] at ih ⊢; rw [← ih, beq_iff_eq.mp hw, ← wrapN_add]; congr 1; rw [Nat.add_mul]; omega
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, PTerm.eval]; rw [← ih]; rfl
    | _ => simp only [PTerm.eval]; rw [← ih]; rfl
  | _ => rfl

def unfoldOneWrap (ws : List Term) (wid a b : Nat) (base : PTerm) : PTerm := (PTerm.fromTerm (ws.getD wid (.var 0))).psubst 0 (.wrap wid a b base)
theorem eval_unfoldOneWrap {ws} (hw : WOk ws) (wid a b base d n xs) : (unfoldOneWrap ws wid a b base).eval ws d n xs = (PTerm.wrap wid a (b + 1) base).eval ws d n xs := by
  rw [unfoldOneWrap, eval_psubst hw _ _ (Nat.zero_le d), eval_fromTerm]; simp [PTerm.eval, wrapN]

def pEquiv (ws : List Term) : Nat → PTerm → PTerm → Bool
  | 0, p, q => p == q
  | fuel + 1, p0, q0 =>
    if p0 == q0 then true else let p := flattenWrap p0; let q := flattenWrap q0; if p == q then true else match p, q with
    | .wrap _ 0 0 base, _ => pEquiv ws fuel base q | _, .wrap _ 0 0 base => pEquiv ws fuel p base
    | .wrap w1 a1 b1 base1, .wrap w2 a2 b2 base2 =>
      if w1 == w2 && a1 == a2 then
        if b1 == b2 then pEquiv ws fuel base1 base2
        else if b1 > b2 then pEquiv ws fuel (.wrap w1 0 (b1 - b2) base1) base2 else pEquiv ws fuel base1 (.wrap w2 0 (b2 - b1) base2)
      else if b1 > 0 then pEquiv ws fuel (unfoldOneWrap ws w1 a1 (b1 - 1) base1) q
      else if b2 > 0 then pEquiv ws fuel p (unfoldOneWrap ws w2 a2 (b2 - 1) base2) else false
    | .wrap w1 a1 (b1 + 1) base1, _ => pEquiv ws fuel (unfoldOneWrap ws w1 a1 b1 base1) q
    | _, .wrap w2 a2 (b2 + 1) base2 => pEquiv ws fuel p (unfoldOneWrap ws w2 a2 b2 base2)
    | .lam b1, .lam b2 => pEquiv ws fuel b1 b2 | .app f1 a1, .app f2 a2 => pEquiv ws fuel f1 f2 && pEquiv ws fuel a1 a2 | _, _ => false

theorem pEquiv_sound {ws} (hw : WOk ws) : ∀ fuel {p q : PTerm}, pEquiv ws fuel p q = true → ∀ d n xs, p.eval ws d n xs = q.eval ws d n xs := by
  intro fuel; induction fuel with
  | zero => intro _ _ h _ _ _; rw [beq_iff_eq.mp h]
  | succ fuel ih =>
    intro p0 q0 h d n xs; unfold pEquiv at h; by_cases heq0 : p0 == q0; · rw [beq_iff_eq.mp heq0]
    simp only [heq0, Bool.false_eq_true, ↓reduceIte] at h
    rw [← eval_flattenWrap ws d n xs p0, ← eval_flattenWrap ws d n xs q0]
    generalize flattenWrap p0 = p at h ⊢; generalize flattenWrap q0 = q at h ⊢
    by_cases heq : p == q; · rw [beq_iff_eq.mp heq]
    simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; split at h
    · simpa [PTerm.eval, wrapN] using ih h d n xs
    · simpa [PTerm.eval, wrapN] using ih h d n xs
    · next w1 a1 b1 base1 w2 a2 b2 base2 _ _ =>
      split at h
      · rename_i hwa; simp only [Bool.and_eq_true, beq_iff_eq] at hwa; obtain ⟨rfl, rfl⟩ := hwa; split at h
        · rename_i hbe; rw [beq_iff_eq.mp hbe]; exact congrArg (wrapN _ _) (ih h d n xs)
        · split at h
          · have he := ih h d n xs; simp only [PTerm.eval, Nat.zero_mul, Nat.zero_add] at he ⊢; rw [← he, ← wrapN_add]; congr 1; omega
          · have he := ih h d n xs; simp only [PTerm.eval, Nat.zero_mul, Nat.zero_add] at he ⊢; rw [he, ← wrapN_add]; congr 1; omega
      · split at h
        · have hu := eval_unfoldOneWrap hw w1 a1 (b1 - 1) base1 d n xs; rw [show b1 - 1 + 1 = b1 by omega] at hu; rw [← hu, ih h d n xs]
        · split at h
          · have hu := eval_unfoldOneWrap hw w2 a2 (b2 - 1) base2 d n xs; rw [show b2 - 1 + 1 = b2 by omega] at hu; rw [← hu, ← ih h d n xs]
          · cases h
    · rw [← eval_unfoldOneWrap hw, ih h d n xs]
    · rw [← eval_unfoldOneWrap hw, ← ih h d n xs]
    · exact congrArg lam (ih h (d + 1) n xs)
    · simp only [Bool.and_eq_true] at h; simp only [PTerm.eval, ih h.1 d n xs, ih h.2 d n xs]
    · cases h

def blkEquiv (ws : List Term) : List PTerm → List PTerm → Bool
  | [], [] => true | x :: xs, y :: ys => pEquiv ws 40 x y && blkEquiv ws xs ys | _, _ => false
theorem blkEquiv_sound {ws} (hw : WOk ws) {b1 b2} (heq : blkEquiv ws b1 b2 = true) (d n xs) : b1.map (PTerm.eval ws d n xs) = b2.map (PTerm.eval ws d n xs) := by
  induction b1 generalizing b2 with
  | nil => cases b2 with | nil => rfl | cons _ _ => cases heq
  | cons _ _ ih => cases b2 with | nil => cases heq | cons _ _ => simp only [blkEquiv, Bool.and_eq_true] at heq; simp only [List.map_cons, pEquiv_sound hw 40 heq.1 d n xs, ih heq.2]

def stkPrefixEquiv (ws : List Term) : Nat → List PStkItem → List PStkItem → Option (List PStkItem)
  | 0, _, _ => none
  | fuel + 1, cur, pat => match cur, pat with
    | cur, [] => some cur | cur, .rep 0 0 _ :: pat => stkPrefixEquiv ws fuel cur pat | .rep 0 0 _ :: cur, pat => stkPrefixEquiv ws fuel cur pat
    | .single t1 :: cur, .single t2 :: pat => if pEquiv ws 40 t1 t2 then stkPrefixEquiv ws fuel cur pat else none
    | .rep a1 b1 blk1 :: cur, .rep a2 b2 blk2 :: pat =>
      if blkEquiv ws blk1 blk2 && a1 == a2 then
        if b1 == b2 then stkPrefixEquiv ws fuel cur pat
        else if b1 > b2 then stkPrefixEquiv ws fuel (.rep 0 (b1 - b2) blk1 :: cur) pat else stkPrefixEquiv ws fuel cur (.rep 0 (b2 - b1) blk2 :: pat)
      else none
    | .rep a (b + 1) blk :: cur, p :: pat => stkPrefixEquiv ws fuel (blk.map PStkItem.single ++ .rep a b blk :: cur) (p :: pat)
    | c :: cur, .rep a (b + 1) blk :: pat => stkPrefixEquiv ws fuel (c :: cur) (blk.map PStkItem.single ++ .rep a b blk :: pat)
    | _, _ => none

theorem evalStk_map_single (ws d n xs) (blk : List PTerm) : evalStk ws d n xs (blk.map PStkItem.single) = blk.map (PTerm.eval ws d n xs) := by
  induction blk with | nil => rfl | cons _ _ ih => simp [evalStk, ih]

theorem stkPrefixEquiv_sound {ws} (hw : WOk ws) : ∀ fuel {cur pat tail},
    stkPrefixEquiv ws fuel cur pat = some tail → ∀ d n xs, evalStk ws d n xs cur = evalStk ws d n xs pat ++ evalStk ws d n xs tail := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro cur pat tail h d n xs; simp only [stkPrefixEquiv] at h; split at h
    · cases h; rfl
    · simpa [evalStk, repList] using ih h d n xs
    · simpa [evalStk, repList] using ih h d n xs
    · split at h
      · rename_i hpe; simp [evalStk, pEquiv_sound hw 40 hpe d n xs, ih h d n xs]
      · cases h
    · split at h
      · rename_i hba; simp only [Bool.and_eq_true, beq_iff_eq] at hba; obtain ⟨hb, rfl⟩ := hba; split at h
        · rename_i hbe; simp only [evalStk, List.append_assoc, blkEquiv_sound hw hb d n xs, beq_iff_eq.mp hbe, ih h d n xs]
        · split at h
          · have h1 := ih h d n xs; simp only [evalStk, Nat.zero_mul, Nat.zero_add] at h1 ⊢
            rw [← blkEquiv_sound hw hb d n xs, List.append_assoc, ← h1, ← List.append_assoc, ← repList_add]
            exact congrArg (fun k => repList k _ ++ _) (by omega)
          · rename_i hne hngt; have : _ ≠ _ := fun he => hne (beq_iff_eq.mpr he)
            have h1 := ih h d n xs; simp only [evalStk, Nat.zero_mul, Nat.zero_add] at h1 ⊢
            rw [blkEquiv_sound hw hb d n xs, h1, ← List.append_assoc, ← List.append_assoc, ← repList_add]
            exact congrArg (fun k => repList k _ ++ _ ++ _) (by omega)
      · cases h
    · simpa [evalStk, evalStk_append, evalStk_map_single, repList, List.append_assoc] using ih h d n xs
    · simpa [evalStk, evalStk_append, evalStk_map_single, repList, List.append_assoc] using ih h d n xs
    · cases h

def stkEmpty : List PStkItem → Bool | [] => true | .rep 0 0 _ :: ss => stkEmpty ss | _ => false
theorem stkEmpty_sound {ws d n xs} : ∀ {s}, stkEmpty s = true → evalStk ws d n xs s = []
  | [], _ => rfl | .rep 0 0 _ :: _, h => by simp [evalStk, repList]; exact stkEmpty_sound h
  | .rep 0 (_ + 1) _ :: _, h | .rep (_ + 1) _ _ :: _, h | .single _ :: _, h => by cases h

-- Section 4: Symbolic VM, Inductive Lemmas, `checkParamCert`, & Soundness
inductive POp where
  | beta | unfoldWrap | unfoldRep | applyIH (env : List PTerm) | applyLemma (lid c d : Nat) (env : List PTerm) | enterLam | pickRig (idx : Nat)
inductive LoopMode where | kMode | wMode deriving DecidableEq

structure LemmaCert where
  lhsHead : PTerm
  lhsStk  : List PStkItem
  rhsHead : PTerm
  rhsStk  : List PStkItem
  strict  : Bool
  baseOps : List POp
  stepOps : List POp

structure ParamCert where
  wrappers : List Term
  lemmas   : List LemmaCert
  mode     : LoopMode
  preOps   : List POp
  n0       : Nat
  initXs   : List PTerm
  invHead  : PTerm
  invStk   : List PStkItem
  loopOps  : List POp
  stepC    : Nat
  stepD    : Nat
  nextXs   : List PTerm

def pushApps : PTerm → List PStkItem → PTerm × List PStkItem | .app f a, s => pushApps f (.single a :: s) | h, s => (h, s)
theorem pushApps_sound (ws d n xs) (h : PTerm) (s : List PStkItem) :
    applyArgs ((pushApps h s).1.eval ws d n xs) (evalStk ws d n xs (pushApps h s).2) = applyArgs (h.eval ws d n xs) (evalStk ws d n xs s) := by
  induction h generalizing s with | app _ a ihf _ => exact ihf (.single a :: s) | _ => rfl

def splitSingles : Nat → List PStkItem → Option (List PTerm × PTerm × List PStkItem)
  | 0, .single a :: suf => some ([], a, suf) | k + 1, .single x :: ss => do let (pre, a, suf) ← splitSingles k ss; some (x :: pre, a, suf) | _, _ => none
theorem splitSingles_sound {ws d n xs} : ∀ {k s pre a suf}, splitSingles k s = some (pre, a, suf) →
    evalStk ws d n xs s = pre.map (PTerm.eval ws d n xs) ++ a.eval ws d n xs :: evalStk ws d n xs suf
  | 0, .single _ :: _, _, _, _, h => by cases h; rfl
  | k + 1, .single _ :: ss, _, _, _, h => by
    simp only [splitSingles, Option.bind_eq_bind] at h; cases h1 : splitSingles k ss with
    | none => rw [h1] at h; cases h | some r => obtain ⟨_, _, _⟩ := r; rw [h1] at h; cases h; simp [evalStk, splitSingles_sound h1]
  | 0, [], _, _, _, h | 0, .rep _ _ _ :: _, _, _, _, h | _ + 1, [], _, _, _, h | _ + 1, .rep _ _ _ :: _, _, _, _, h => by cases h

def LemmaValid (ws : List Term) (lem : LemmaCert) (n : Nat) : Prop :=
  ∀ xs rest, RClose Head lem.strict (applyArgs (lem.lhsHead.eval ws 0 n xs) (evalStk ws 0 n xs lem.lhsStk ++ rest))
                                    (applyArgs (lem.rhsHead.eval ws 0 n xs) (evalStk ws 0 n xs lem.rhsStk ++ rest))

def StepRel (allowK : Bool) (ws : List Term) (n d0 d1 : Nat) (s : Bool) (h0 : PTerm) (s0 : List PStkItem) (h1 : PTerm) (s1 : List PStkItem) : Prop :=
  if allowK then ∀ xs, RClose KMove s (applyArgs (h0.eval ws d0 n xs) (evalStk ws d0 n xs s0)) (applyArgs (h1.eval ws d1 n xs) (evalStk ws d1 n xs s1))
  else d1 = d0 ∧ ∀ xs rest, RClose Head s (applyArgs (h0.eval ws d0 n xs) (evalStk ws d0 n xs s0 ++ rest)) (applyArgs (h1.eval ws d0 n xs) (evalStk ws d0 n xs s1 ++ rest))
theorem StepRel.ofHead {allowK ws n d s h0 s0 h1 s1}
    (h : ∀ xs rest, RClose Head s (applyArgs (h0.eval ws d n xs) (evalStk ws d n xs s0 ++ rest)) (applyArgs (h1.eval ws d n xs) (evalStk ws d n xs s1 ++ rest))) : StepRel allowK ws n d d s h0 s0 h1 s1 := by
  cases allowK; · exact ⟨rfl, h⟩
  · intro xs; simpa [StepRel] using (h xs []).map KMove.head
theorem StepRel.trans {allowK ws n d0 d1 d2 sa sb h0 s0 h1 s1 h2 s2}
    (p : StepRel allowK ws n d0 d1 sa h0 s0 h1 s1) (q : StepRel allowK ws n d1 d2 sb h1 s1 h2 s2) : StepRel allowK ws n d0 d2 (sa || sb) h0 s0 h2 s2 := by
  cases allowK; · obtain ⟨rfl, hp⟩ := p; obtain ⟨rfl, hq⟩ := q; exact ⟨rfl, fun xs rest => (hp xs rest).trans (hq xs rest)⟩
  · intro xs; exact (p xs).trans (q xs)

def applyLemOp (ws : List Term) (lem : LemmaCert) (c dv : Nat) (env : List PTerm) (h : PTerm) (s : List PStkItem) (str : Bool) (d : Nat) :=
  if pEquiv ws 60 h (lem.lhsHead.inst c dv env 0) then
    match stkPrefixEquiv ws 80 s (instStk c dv env lem.lhsStk) with
    | some tail => some (lem.rhsHead.inst c dv env 0, instStk c dv env lem.rhsStk ++ tail, str || lem.strict, d) | none => none
  else none

theorem applyLemOp_sound {ws} (hw : WOk ws) {lem c dv env h s str d h1 s1 str1 d1 n}
    (hval : LemmaValid ws lem (c * n + dv)) (hstep : applyLemOp ws lem c dv env h s str d = some (h1, s1, str1, d1)) :
    str1 = (str || lem.strict) ∧ d1 = d ∧ ∀ xs rest, RClose Head lem.strict
      (applyArgs (h.eval ws d n xs) (evalStk ws d n xs s ++ rest)) (applyArgs (h1.eval ws d n xs) (evalStk ws d n xs s1 ++ rest)) := by
  unfold applyLemOp at hstep; split at hstep <;> try cases hstep
  rename_i hpeq; cases hst : stkPrefixEquiv ws 80 s (instStk c dv env lem.lhsStk) with
  | none => rw [hst] at hstep; cases hstep
  | some tail =>
    rw [hst] at hstep; cases hstep; refine ⟨rfl, rfl, fun xs rest => ?_⟩
    rw [pEquiv_sound hw 60 hpeq d n xs, stkPrefixEquiv_sound hw 80 hst d n xs, evalStk_append,
      eval_inst0 hw c dv d n xs env, evalStk_inst hw c dv d n xs env, eval_inst0 hw c dv d n xs env, evalStk_inst hw c dv d n xs env]
    simp only [List.append_assoc]; exact hval _ _

def execOp (ws : List Term) (lems : List LemmaCert) (ihLem : Option LemmaCert) (allowK : Bool)
    (st : PTerm × List PStkItem × Bool × Nat) (op : POp) : Option (PTerm × List PStkItem × Bool × Nat) :=
  let (h, s) := pushApps st.1 st.2.1; let str := st.2.2.1; let d := st.2.2.2
  match op with
  | .beta => match h, s with | .lam b, .single a :: ss => some (b.psubst 0 a, ss, true, d) | _, _ => none
  | .unfoldWrap => match flattenWrap h with
    | .wrap _ 0 0 base => some (base, s, str, d) | .wrap wid a (b + 1) base => some (unfoldOneWrap ws wid a b base, s, str, d) | _ => none
  | .unfoldRep => match s with
    | .rep 0 0 _ :: ss => some (h, ss, str, d) | .rep a (b + 1) blk :: ss => some (h, blk.map PStkItem.single ++ .rep a b blk :: ss, str, d) | _ => none
  | .applyIH env => do let lem ← ihLem; applyLemOp ws lem 1 0 env h s str d
  | .applyLemma lid c dv env => do let lem ← lems[lid]?; applyLemOp ws lem c dv env h s str d
  | .enterLam => if allowK && stkEmpty s then match h with | .lam b => some (b, [], true, d + 1) | _ => none else none
  | .pickRig idx => if allowK then match h with | .bvar _ => do let (_, a, _) ← splitSingles idx s; some (a, [], true, d) | _ => none else none

def execOps (ws : List Term) (lems : List LemmaCert) (ihLem : Option LemmaCert) (allowK : Bool) :
    PTerm × List PStkItem × Bool × Nat → List POp → Option (PTerm × List PStkItem × Bool × Nat)
  | st, [] => let (h, s) := pushApps st.1 st.2.1; some (h, s, st.2.2.1, st.2.2.2)
  | st, op :: ops => do let st' ← execOp ws lems ihLem allowK st op; execOps ws lems ihLem allowK st' ops

theorem execOp_sound {ws} (hw : WOk ws) {lems ihLem allowK n h0 s0 str0 d0 h1 s1 str1 d1 op}
    (hLems : ∀ l ∈ lems, ∀ m, LemmaValid ws l m) (hIH : ∀ l, ihLem = some l → LemmaValid ws l n)
    (hstep : execOp ws lems ihLem allowK (h0, s0, str0, d0) op = some (h1, s1, str1, d1)) :
    ∃ s', str1 = (str0 || s') ∧ StepRel allowK ws n d0 d1 s' h0 s0 h1 s1 := by
  have hpa : ∀ xs rest, applyArgs (h0.eval ws d0 n xs) (evalStk ws d0 n xs s0 ++ rest) =
      applyArgs ((pushApps h0 s0).1.eval ws d0 n xs) (evalStk ws d0 n xs (pushApps h0 s0).2 ++ rest) := fun xs rest => by rw [applyArgs_append, applyArgs_append, pushApps_sound]
  rcases hps : pushApps h0 s0 with ⟨h, s⟩
  have hpa' : ∀ xs rest, applyArgs (h0.eval ws d0 n xs) (evalStk ws d0 n xs s0 ++ rest) = applyArgs (h.eval ws d0 n xs) (evalStk ws d0 n xs s ++ rest) := fun xs rest => by rw [hpa, hps]
  cases op with
  | beta =>
    simp only [execOp, hps] at hstep; split at hstep <;> cases hstep; rename_i b a
    refine ⟨true, by simp, .ofHead fun xs rest => ?_⟩; rw [hpa', evalStk, List.cons_append, applyArgs]; apply head_applyArgs; rw [eval_psubst hw b a (Nat.zero_le d0)]; exact .single .root
  | unfoldWrap =>
    simp only [execOp, hps] at hstep; have he := eval_flattenWrap ws d0 n; generalize hfl : flattenWrap h = fh at he hstep; split at hstep <;> cases hstep
    · refine ⟨false, by simp, .ofHead fun xs rest => ?_⟩; rw [hpa', ← he xs h, hfl]; simp [PTerm.eval, wrapN]; exact .refl
    · refine ⟨false, by simp, .ofHead fun xs rest => ?_⟩; rw [hpa', ← he xs h, hfl, eval_unfoldOneWrap hw]; exact .refl
  | unfoldRep =>
    simp only [execOp, hps] at hstep; split at hstep <;> cases hstep
    · refine ⟨false, by simp, .ofHead fun xs rest => ?_⟩; rw [hpa']; simp [evalStk, repList]; exact .refl
    · refine ⟨false, by simp, .ofHead fun xs rest => ?_⟩; rw [hpa', evalStk_append, evalStk_map_single]; simp [evalStk, repList, List.append_assoc]; exact .refl
  | applyIH env =>
    simp only [execOp, hps, Option.bind_eq_bind] at hstep; cases hih : ihLem with | none => rw [hih] at hstep; cases hstep | some lem =>
      rw [hih] at hstep; obtain ⟨hs, rfl, hr⟩ := applyLemOp_sound hw (by simpa using hIH lem hih) hstep
      exact ⟨lem.strict, hs, .ofHead fun xs rest => by rw [hpa']; exact hr xs rest⟩
  | applyLemma lid c dv env =>
    simp only [execOp, hps, Option.bind_eq_bind] at hstep; cases hl : lems[lid]? with | none => rw [hl] at hstep; cases hstep | some lem =>
      rw [hl] at hstep; obtain ⟨hs, rfl, hr⟩ := applyLemOp_sound hw (hLems lem (List.mem_of_getElem? hl) _) hstep
      exact ⟨lem.strict, hs, .ofHead fun xs rest => by rw [hpa']; exact hr xs rest⟩
  | enterLam =>
    simp only [execOp, hps] at hstep; split at hstep
    · rename_i hke; simp only [Bool.and_eq_true] at hke; obtain ⟨rfl, he⟩ := hke; split at hstep <;> cases hstep
      refine ⟨true, by simp, ?_⟩; intro xs; have h1 := hpa' xs []; simp only [List.append_nil] at h1; rw [h1, stkEmpty_sound he]; exact .single .lam
    · cases hstep
  | pickRig idx =>
    simp only [execOp, hps] at hstep; split at hstep
    · rename_i hak; subst hak; split at hstep
      · rename_i v; simp only [Option.bind_eq_bind] at hstep; cases hsp : splitSingles idx s with | none => rw [hsp] at hstep; cases hstep | some r =>
          obtain ⟨_, _, _⟩ := r; rw [hsp] at hstep; cases hstep; refine ⟨true, by simp, ?_⟩
          intro xs; have h1 := hpa' xs []; simp only [List.append_nil] at h1; rw [h1, splitSingles_sound hsp]; exact kmove_pick_arg .var _ _
      · cases hstep
    · cases hstep

theorem execOps_sound {ws} (hw : WOk ws) {lems ihLem allowK n}
    (hLems : ∀ l ∈ lems, ∀ m, LemmaValid ws l m) (hIH : ∀ l, ihLem = some l → LemmaValid ws l n) :
    ∀ {ops h0 s0 str0 d0 h1 s1 str1 d1}, execOps ws lems ihLem allowK (h0, s0, str0, d0) ops = some (h1, s1, str1, d1) →
      ∃ s', str1 = (str0 || s') ∧ StepRel allowK ws n d0 d1 s' h0 s0 h1 s1
  | [], _, _, _, _, _, _, _, _, h => by simp only [execOps] at h; cases h; refine ⟨false, by simp, .ofHead fun xs rest => ?_⟩; rw [applyArgs_append, applyArgs_append, pushApps_sound]; exact .refl
  | op :: ops, _, _, _, _, _, _, _, _, h => by
    simp only [execOps, Option.bind_eq_bind] at h; cases h1 : execOp ws lems ihLem allowK _ op with | none => rw [h1] at h; cases h | some mid =>
      obtain ⟨_, _, _, _⟩ := mid; rw [h1] at h
      obtain ⟨s1', hs1', r1⟩ := execOp_sound hw hLems hIH h1; obtain ⟨s2', hs2', r2⟩ := execOps_sound hw hLems hIH h
      exact ⟨s1' || s2', by rw [hs2', hs1', Bool.or_assoc], r1.trans r2⟩

def checkMatch (ws : List Term) (allowTail : Bool) (eh : PTerm) (es : List PStkItem) (th : PTerm) (ts : List PStkItem) : Bool :=
  pEquiv ws 60 eh th && match stkPrefixEquiv ws 80 es ts with | some tail => allowTail || stkEmpty tail | none => false

theorem checkMatch_sound {ws} (hw : WOk ws) {allowTail eh es th ts} (hm : checkMatch ws allowTail eh es th ts = true) :
    ∃ tail, (allowTail = true ∨ stkEmpty tail = true) ∧ ∀ d n xs, eh.eval ws d n xs = th.eval ws d n xs ∧ evalStk ws d n xs es = evalStk ws d n xs ts ++ evalStk ws d n xs tail := by
  unfold checkMatch at hm; simp only [Bool.and_eq_true] at hm
  cases hst : stkPrefixEquiv ws 80 es ts with | none => rw [hst] at hm; cases hm.2 | some tail =>
    rw [hst] at hm; exact ⟨tail, Bool.or_eq_true_iff.mp hm.2, fun d n xs => ⟨pEquiv_sound hw 60 hm.1 d n xs, stkPrefixEquiv_sound hw 80 hst d n xs⟩⟩

def checkLemCase (ws : List Term) (proved : List LemmaCert) (ih : Option LemmaCert) (c dv : Nat) (lem : LemmaCert) (ops : List POp) : Bool :=
  match execOps ws proved ih false (lem.lhsHead.shiftN c dv, shiftNStk c dv lem.lhsStk, false, 0) ops with
  | some (eh, es, estr, _) => (!lem.strict || estr) && checkMatch ws false eh es (lem.rhsHead.shiftN c dv) (shiftNStk c dv lem.rhsStk) | none => false

theorem checkLemCase_sound {ws} (hw : WOk ws) {proved ih c dv n lem ops}
    (hP : ∀ l ∈ proved, ∀ m, LemmaValid ws l m) (hIH : ∀ l, ih = some l → LemmaValid ws l n)
    (hc : checkLemCase ws proved ih c dv lem ops = true) : LemmaValid ws lem (c * n + dv) := by
  unfold checkLemCase at hc; cases hrun : execOps ws proved ih false (lem.lhsHead.shiftN c dv, shiftNStk c dv lem.lhsStk, false, 0) ops with
  | none => rw [hrun] at hc; cases hc
  | some r =>
    obtain ⟨eh, es, estr, ed⟩ := r; rw [hrun] at hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨tail, htail, hm⟩ := checkMatch_sound hw hc.2; simp only [Bool.false_eq_true, false_or] at htail
    obtain ⟨s', hs', rfl, hrel⟩ := execOps_sound hw hP hIH hrun
    intro xs rest; have h1 := hrel xs rest; obtain ⟨hm1, hm2⟩ := hm 0 n xs
    rw [hm1, hm2, stkEmpty_sound htail, List.append_nil, eval_shiftN, eval_shiftN, evalStk_shiftN, evalStk_shiftN] at h1
    exact h1.weaken (fun h => by simp [h] at hc; simp [hc.1] at hs'; exact hs')

def checkLemmas (ws : List Term) (proved : List LemmaCert) : List LemmaCert → Bool
  | [] => true | l :: ls => checkLemCase ws proved none 0 0 l l.baseOps && checkLemCase ws proved (some l) 1 1 l l.stepOps && checkLemmas ws (proved ++ [l]) ls

theorem checkLemmas_sound {ws} (hw : WOk ws) : ∀ {ls proved}, (∀ l ∈ proved, ∀ m, LemmaValid ws l m) → checkLemmas ws proved ls = true → ∀ l ∈ proved ++ ls, ∀ m, LemmaValid ws l m
  | [], _, hP, _ => by simpa using hP
  | l :: ls, proved, hP, hc => by
    simp only [checkLemmas, Bool.and_eq_true] at hc; obtain ⟨⟨hb, hs⟩, hrest⟩ := hc
    have hl : ∀ m, LemmaValid ws l m := fun m => by induction m with
      | zero => simpa using checkLemCase_sound hw hP (fun _ h => by cases h) hb (n := 0)
      | succ m ih => simpa using checkLemCase_sound hw hP (fun _ h => by cases h; exact ih) hs (n := m)
    have hP' : ∀ x ∈ proved ++ [l], ∀ m, LemmaValid ws x m := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hP x h
      · simp at h; rw [h]; exact hl
    simpa [List.append_assoc] using checkLemmas_sound hw hP' hrest

def checkParamCert (c : ParamCert) (init : Term) : Bool :=
  if !(c.wrappers.all (closed 1) && checkLemmas c.wrappers [] c.lemmas) then false else
  let preOk := match execOps c.wrappers c.lemmas none true (.fromTerm init, [], false, 0) c.preOps with
    | some (eh, es, _, _) => checkMatch c.wrappers (c.mode == .wMode) eh es (c.invHead.inst 0 c.n0 c.initXs 0) (instStk 0 c.n0 c.initXs c.invStk) | none => false
  let loopOk := match execOps c.wrappers c.lemmas none (c.mode == .kMode) (c.invHead, c.invStk, false, 0) c.loopOps with
    | some (eh, es, estr, _) => estr && checkMatch c.wrappers (c.mode == .wMode) eh es (c.invHead.inst c.stepC c.stepD c.nextXs 0) (instStk c.stepC c.stepD c.nextXs c.invStk) | none => false
  preOk && loopOk

/-- Master Soundness Theorem: any verified `ParamCert` proves `¬ HasNormalForm init` (λK & λI!). -/
theorem checkParamCert_sound {c : ParamCert} {init : Term} (hc : checkParamCert c init = true) : ¬ HasNormalForm init := by
  unfold checkParamCert at hc; cases hW : c.wrappers.all (closed 1) <;> cases hL : checkLemmas c.wrappers [] c.lemmas <;> simp [hW, hL] at hc
  have hw : WOk c.wrappers := fun i => by simp only [List.getD]; cases hg : c.wrappers[i]? with | none => rfl | some w => exact (List.all_eq_true.mp hW) w (List.mem_of_getElem? hg)
  have hLems : ∀ l ∈ c.lemmas, ∀ m, LemmaValid c.wrappers l m := by simpa using checkLemmas_sound hw (fun _ h => by cases h) hL
  obtain ⟨hPre, hLoop⟩ := hc
  cases hpr : execOps c.wrappers c.lemmas none true (.fromTerm init, [], false, 0) c.preOps with | none => rw [hpr] at hPre; cases hPre | some rp =>
    obtain ⟨peh, pes, _, pd⟩ := rp; rw [hpr] at hPre; obtain ⟨ptail, hptail, hpm⟩ := checkMatch_sound hw hPre
    obtain ⟨_, _, hpreRel⟩ := execOps_sound hw hLems (fun _ h => by cases h) hpr
    have rPre := hpreRel (fun _ => .var 0); obtain ⟨hp1, hp2⟩ := hpm pd 0 (fun _ => .var 0)
    rw [eval_fromTerm, hp1, hp2, eval_inst0 hw, evalStk_inst hw] at rPre; simp only [evalStk, applyArgs, Nat.zero_mul, Nat.zero_add] at rPre
    let xs0 : Nat → Term := fun i => (c.initXs.getD i (.bvar 0)).eval c.wrappers pd 0 (fun _ => .var 0)
    intro hnf; have hnf0 := rclose_kmove_hasNF rPre hnf
    cases hm : c.mode with
    | kMode =>
      rw [hm] at hptail hLoop; simp at hptail hLoop; rw [stkEmpty_sound hptail, List.append_nil] at hnf0
      cases hlr : execOps c.wrappers c.lemmas none true (c.invHead, c.invStk, false, 0) c.loopOps with | none => rw [hlr] at hLoop; cases hLoop | some rl =>
        obtain ⟨leh, les, lstr, ld⟩ := rl; rw [hlr] at hLoop; simp only [Bool.and_eq_true] at hLoop
        obtain ⟨ltail, hltail, hlm⟩ := checkMatch_sound hw hLoop.2; simp at hltail
        refine kmove_chain (fun (st : Nat × (Nat → Term)) => applyArgs (c.invHead.eval c.wrappers 0 st.1 st.2) (evalStk c.wrappers 0 st.1 st.2 c.invStk)) (fun ⟨n, xs⟩ => ?_) (c.n0, xs0) hnf0
        obtain ⟨s', hs', hloopRel⟩ := execOps_sound hw hLems (fun _ h => by cases h) hlr (n := n)
        simp only [hLoop.1, Bool.false_or] at hs'; subst hs'; have rL := hloopRel xs; obtain ⟨hl1, hl2⟩ := hlm ld n xs
        rw [hl1, hl2, stkEmpty_sound hltail, List.append_nil, eval_inst0 hw, evalStk_inst hw] at rL
        exact ⟨(c.stepC * n + c.stepD, fun i => (c.nextXs.getD i (.bvar 0)).eval c.wrappers ld n xs), rL⟩
    | wMode =>
      rw [hm, show (LoopMode.wMode == LoopMode.kMode) = false from rfl] at hLoop
      cases hlr : execOps c.wrappers c.lemmas none false (c.invHead, c.invStk, false, 0) c.loopOps with | none => rw [hlr] at hLoop; cases hLoop | some rl =>
        obtain ⟨leh, les, lstr, ld⟩ := rl; rw [hlr] at hLoop; simp only [Bool.and_eq_true] at hLoop; obtain ⟨ltail, _, hlm⟩ := checkMatch_sound hw hLoop.2
        refine kmove_chain (fun (st : Nat × (Nat → Term) × List Term) => applyArgs (c.invHead.eval c.wrappers 0 st.1 st.2.1) (evalStk c.wrappers 0 st.1 st.2.1 c.invStk ++ st.2.2))
          (fun ⟨n, xs, rest⟩ => ?_) (c.n0, xs0, evalStk c.wrappers pd 0 (fun _ => .var 0) ptail) hnf0
        obtain ⟨s', hs', rfl, hloopRel⟩ := execOps_sound hw hLems (fun _ h => by cases h) hlr (n := n)
        simp only [hLoop.1, Bool.false_or] at hs'; subst hs'; have rL := hloopRel xs rest; obtain ⟨hl1, hl2⟩ := hlm 0 n xs
        rw [hl1, hl2, List.append_assoc, eval_inst0 hw, evalStk_inst hw] at rL
        exact ⟨(c.stepC * n + c.stepD, fun i => (c.nextXs.getD i (.bvar 0)).eval c.wrappers 0 n xs, evalStk c.wrappers 0 n xs ltail ++ rest), rL.map KMove.head⟩

-- Section 5: Total ASCII Wire Parser (`BKP <bits> <payload...>`) & Soundness
private def parseOpenBlc (d : Nat) (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs d
  guard rest.isEmpty
  return t

private def parsePTerm : Nat → List String → Option (PTerm × List String)
  | 0, _ => none
  | _ + 1, "b" :: iS :: r => do return (.bvar (← iS.toNat?), r)
  | _ + 1, "t" :: iS :: r => do return (.tvar (← iS.toNat?), r)
  | _ + 1, "c" :: bits :: r => do return (.fromTerm (← parseBlc bits), r)
  | f + 1, "l" :: r => do let (b, r1) ← parsePTerm f r; return (.lam b, r1)
  | f + 1, "a" :: r => do let (fn, r1) ← parsePTerm f r; let (a, r2) ← parsePTerm f r1; return (.app fn a, r2)
  | f + 1, "w" :: wS :: aS :: bS :: r => do
      let wid ← wS.toNat?; let a ← aS.toNat?; let b ← bS.toNat?
      let (base, r1) ← parsePTerm f r
      return (.wrap wid a b base, r1)
  | _, _ => none

private def parsePTermList (f : Nat) : Nat → List String → Option (List PTerm × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parsePTerm f r; let (xs, r2) ← parsePTermList f k r1; return (x :: xs, r2)

private def parsePTermVec (f : Nat) : List String → Option (List PTerm × List String)
  | kS :: r => do parsePTermList f (← kS.toNat?) r
  | [] => none

private def parsePStkItem (f : Nat) : List String → Option (PStkItem × List String)
  | "s" :: r => do let (t, r1) ← parsePTerm f r; return (.single t, r1)
  | "r" :: aS :: bS :: r => do
      let a ← aS.toNat?; let b ← bS.toNat?
      let (blk, r1) ← parsePTermVec f r
      return (.rep a b blk, r1)
  | _ => none

private def parsePStkList (f : Nat) : Nat → List String → Option (List PStkItem × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parsePStkItem f r; let (xs, r2) ← parsePStkList f k r1; return (x :: xs, r2)

private def parsePStkVec (f : Nat) : List String → Option (List PStkItem × List String)
  | kS :: r => do parsePStkList f (← kS.toNat?) r
  | [] => none

private def parsePOp (f : Nat) : List String → Option (POp × List String)
  | "B" :: r => some (.beta, r)
  | "UW" :: r => some (.unfoldWrap, r)
  | "UR" :: r => some (.unfoldRep, r)
  | "IH" :: r => do let (env, r1) ← parsePTermVec f r; return (.applyIH env, r1)
  | "AL" :: lidS :: cS :: dS :: r => do
      let lid ← lidS.toNat?; let c ← cS.toNat?; let dv ← dS.toNat?
      let (env, r1) ← parsePTermVec f r
      return (.applyLemma lid c dv env, r1)
  | "EL" :: r => some (.enterLam, r)
  | "PR" :: idxS :: r => do return (.pickRig (← idxS.toNat?), r)
  | _ => none

private def parsePOpList (f : Nat) : Nat → List String → Option (List POp × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parsePOp f r; let (xs, r2) ← parsePOpList f k r1; return (x :: xs, r2)

private def parsePOpVec (f : Nat) : List String → Option (List POp × List String)
  | kS :: r => do parsePOpList f (← kS.toNat?) r
  | [] => none

private def parseLemmaCert (f : Nat) (r : List String) : Option (LemmaCert × List String) := do
  let (lhsHead, r1) ← parsePTerm f r
  let (lhsStk, r2) ← parsePStkVec f r1
  let (rhsHead, r3) ← parsePTerm f r2
  let (rhsStk, r4) ← parsePStkVec f r3
  let (strict, r5) ← match r4 with
    | "0" :: tl => some (false, tl)
    | "1" :: tl => some (true, tl)
    | _ => none
  let (baseOps, r6) ← parsePOpVec f r5
  let (stepOps, r7) ← parsePOpVec f r6
  return ({ lhsHead, lhsStk, rhsHead, rhsStk, strict, baseOps, stepOps }, r7)

private def parseLemmaList (f : Nat) : Nat → List String → Option (List LemmaCert × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parseLemmaCert f r; let (xs, r2) ← parseLemmaList f k r1; return (x :: xs, r2)

private def parseWrapperList : Nat → List String → Option (List Term × List String)
  | 0, r => some ([], r)
  | k + 1, wS :: r => do let w ← parseOpenBlc 1 wS; let (ws, r1) ← parseWrapperList k r; return (w :: ws, r1)
  | _ + 1, [] => none

def parseParamCert (rest : List String) : Option ParamCert := do
  let f := rest.length + 1
  let (wrappers, r1) ← match rest with
    | kS :: tl => do parseWrapperList (← kS.toNat?) tl
    | [] => none
  let (lemmas, r2) ← match r1 with
    | kS :: tl => do parseLemmaList f (← kS.toNat?) tl
    | [] => none
  let (mode, r3) ← match r2 with
    | "K" :: tl => some (LoopMode.kMode, tl)
    | "W" :: tl => some (LoopMode.wMode, tl)
    | _ => none
  let (preOps, r4) ← parsePOpVec f r3
  let (n0, r5) ← match r4 with | s :: tl => (s.toNat?.map (·, tl)) | [] => none
  let (initXs, r6) ← parsePTermVec f r5
  let (invHead, r7) ← parsePTerm f r6
  let (invStk, r8) ← parsePStkVec f r7
  let (loopOps, r9) ← parsePOpVec f r8
  let (stepC, stepD, r10) ← match r9 with
    | cS :: dS :: tl => do let c ← cS.toNat?; let dv ← dS.toNat?; pure (c, dv, tl)
    | _ => none
  let (nextXs, rem) ← parsePTermVec f r10
  guard rem.isEmpty
  return { wrappers, lemmas, mode, preOps, n0, initXs, invHead, invStk, loopOps, stepC, stepD, nextXs }

def verifyKrivineParamTerm (t : Term) (rest : List String) : Bool :=
  match parseParamCert rest with
  | none => false
  | some c => checkParamCert c t

theorem verifyKrivineParamTerm_sound {t : Term} {rest : List String}
    (h : verifyKrivineParamTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyKrivineParamTerm at h
  cases hp : parseParamCert rest with
  | none => simp [hp] at h
  | some c => simp [hp] at h; exact checkParamCert_sound h

def verifyBlcKrivineParamLine (args : List String) : Bool :=
  match args with
  | "BKP" :: bits :: rest =>
    match parseBlc bits with
    | none => false
    | some t => verifyKrivineParamTerm t rest
  | _ => false

theorem verifyBlcKrivineParamLine_sound {args : List String}
    (h : verifyBlcKrivineParamLine args = true) :
    ∃ bits rest t, args = "BKP" :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcKrivineParamLine at h
  split at h
  · rename_i bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t => simp [hp] at h; exact ⟨bits, rest, t, rfl, hp, verifyKrivineParamTerm_sound h⟩
  · cases h

-- Section 6: Live `#guard` Verifications (Frontier Hits + Negative Controls)
-- 1. LID 527171373 (Binary Ruler v_2(n), WMode)
#guard verifyBlcKrivineParamLine
  ("BKP 010001100011000010110100001011011000000111011110 1 0001011011000000111011110 1 w 0 1 0 c 0000010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 c 0000010110100001011011000000111011110 1 s c 0000010110100001011011000000111011110 0 0 12 UW B UW B IH 0 B B B B B B IH 0 W 1 B 0 0 c 00010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 3 B AL 0 1 0 0 B 1 1 0".splitOn " ") == true

-- 2. B45_11 / LID 1293943689 (Growing-Lam Relational Counter, KMode + EnterLam + Rep)
#guard verifyBlcKrivineParamLine
  ("BKP 010001101000011000000101011100011100011110110 1 00000101011100011100011110110 1 w 0 1 0 c 00011000000101011100011100011110110 2 s l w 0 1 0 c 00011000000101011100011100011110110 s l w 0 1 0 c 00011000000101011100011100011110110 c 00011000000101011100011100011110110 1 r 0 2 1 c 0000011000000101011100011100011110110 0 0 9 UW B B B UW B B B IH 0 K 48 B B B B EL B B B B B B B B B B B B B B B B B B EL B B B B B B B B B B B B B B B B B B B B B B B B 0 0 l a a a w 0 1 4 c 00011000000101011100011100011110110 l w 0 1 4 c 00011000000101011100011100011110110 l w 0 1 2 c 00011000000101011100011100011110110 w 0 1 4 c 00011000000101011100011100011110110 0 44 EL UW B B B UW B B B UW B B B UW B B B UW B B B UW B B B UW B B B UW B B B AL 0 1 0 0 UR B B UR B B UR B UW B 1 1 0".splitOn " ") == true

-- 3. Negative `#guard`s on `I` and `Omega` with mismatched certificates
#guard verifyBlcKrivineParamLine
  ("BKP 0010 1 0001011011000000111011110 1 w 0 1 0 c 0000010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 c 0000010110100001011011000000111011110 1 s c 0000010110100001011011000000111011110 0 0 12 UW B UW B IH 0 B B B B B B IH 0 W 1 B 0 0 c 00010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 3 B AL 0 1 0 0 B 1 1 0".splitOn " ") == false
#guard verifyBlcKrivineParamLine
  ("BKP 010001101000011010 0 0 K 0 0 0 c 0010 0 0 1 0 0".splitOn " ") == false

end Limb.Theory.KrivineParam
