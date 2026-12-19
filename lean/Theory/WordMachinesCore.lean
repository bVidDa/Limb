import Verify
import Height
import Recurrence
import Theory.LambdaI
import Theory.DecoratedChurch

/-!
Core weak-head forcing combinators and first two WordMachines sub-verifiers:
- Shared `HeadForce` / `HeadStrict` / `NoStops` / `HeadPlus` infrastructure built on
  `Limb.Height.Stops`, plus computable `walkHead`, `closed`, `KTerm`, and substitution lemmas.
- Mode `RB` (RigidBranch; bounded single-target scheme slated for future generalization;
  closes BLC 44 Row 1).
- Mode `FC` (ForcingChain, Note 48; closes BLC 44 Rows 3 & 8 = LIDs 358566945 & 358566993).
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

-- ============================================================================
-- Section 1: Weak-Head Forcing (`HeadForce`, `HeadStrict`, `NoStops`, `HeadPlus`)
-- ============================================================================
def NoStops (t : Term) : Prop := ∀ n, ¬ Stops t n
theorem NoStops.noNormalForm (h : NoStops t) : ¬ HasNormalForm t := by
  intro hnf; obtain ⟨n, hs⟩ := Height.standard hnf; exact h n hs
def HeadForce (t u : Term) : Prop := ∀ n, Stops t n → ∃ k, k ≤ n ∧ Stops u k
def HeadStrict (t u : Term) : Prop := ∀ n, Stops t n → ∃ k, k < n ∧ Stops u k
theorem HeadForce.refl (t : Term) : HeadForce t t := fun n h => ⟨n, Nat.le_refl _, h⟩
theorem HeadForce.trans (h1 : HeadForce t u) (h2 : HeadForce u v) : HeadForce t v := by
  intro n hs; obtain ⟨k, le1, hk⟩ := h1 n hs; obtain ⟨m, le2, hm⟩ := h2 k hk
  exact ⟨m, Nat.le_trans le2 le1, hm⟩
theorem HeadForce.of_steps (p : Steps t u) : HeadForce t u := fun _ hs => hs.mono p
theorem HeadForce.appL (f a : Term) : HeadForce (app f a) f := fun _ hs => Height.project hs rfl
theorem HeadStrict.toForce (h : HeadStrict t u) : HeadForce t u := by
  intro n hs; obtain ⟨k, lt, hk⟩ := h n hs; exact ⟨k, Nat.le_of_lt lt, hk⟩
theorem HeadStrict.trans_force (h1 : HeadStrict t u) (h2 : HeadForce u v) : HeadStrict t v := by
  intro n hs; obtain ⟨k, lt, hk⟩ := h1 n hs; obtain ⟨m, le, hm⟩ := h2 k hk
  exact ⟨m, Nat.lt_of_le_of_lt le lt, hm⟩
theorem HeadForce.trans_strict (h1 : HeadForce t u) (h2 : HeadStrict u v) : HeadStrict t v := by
  intro n hs; obtain ⟨k, le, hk⟩ := h1 n hs; obtain ⟨m, lt, hm⟩ := h2 k hk
  exact ⟨m, Nat.lt_of_lt_of_le lt le, hm⟩
theorem HeadForce.noStops (h : HeadForce t u) (hu : NoStops u) : NoStops t := by
  intro n hs; obtain ⟨k, _, hk⟩ := h n hs; exact hu k hk
theorem HeadStrict.noStops_chain {α : Type} (P : α → Term)
    (step : ∀ a, ∃ b, HeadStrict (P a) (P b)) (a : α) : NoStops (P a) := by
  intro n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    intro hs; obtain ⟨b, hb⟩ := step a; obtain ⟨k, lt, hk⟩ := hb n hs; exact ih k lt b hk
theorem HeadStrict.noStops_cycle (h : HeadStrict t t) : NoStops t :=
  HeadStrict.noStops_chain (fun _ : Unit => t) (fun _ => ⟨(), h⟩) ()
def HeadPlus (t u : Term) : Prop := ∃ v, Head t v ∧ Steps v u
theorem HeadPlus.headStrict (h : HeadPlus t u) : HeadStrict t u := by
  obtain ⟨v, hv, sv⟩ := h; intro n hs
  obtain ⟨k, lt, hk⟩ := hs.tail hv; obtain ⟨m, le, hm⟩ := hk.mono sv
  exact ⟨m, Nat.lt_of_le_of_lt le lt, hm⟩
theorem HeadPlus.steps (h : HeadPlus t u) : Steps t u := by
  obtain ⟨v, hv, sv⟩ := h; exact .next hv.beta sv
theorem HeadPlus.headForce (h : HeadPlus t u) : HeadForce t u := h.headStrict.toForce
theorem HeadPlus.appL (h : HeadPlus f g) (a : Term) : HeadPlus (app f a) (app g a) := by
  obtain ⟨v, hv, sv⟩ := h
  exact ⟨app v a, .left hv, sv.context (fun x => app x a) Beta.left⟩

-- ============================================================================
-- Section 2: Computable Head Reduction, Closedness, and Substitution
-- ============================================================================
def applyArgs (f : Term) : List Term → Term
  | [] => f
  | a :: xs => applyArgs (app f a) xs
theorem applyArgs_append (f : Term) (xs ys : List Term) :
    applyArgs f (xs ++ ys) = applyArgs (applyArgs f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (app f a)
theorem HeadForce.applyArgs (f : Term) (xs : List Term) : HeadForce (applyArgs f xs) f := by
  induction xs generalizing f with
  | nil => exact .refl f
  | cons a xs ih => exact (ih (app f a)).trans (.appL f a)
theorem steps_applyArgs (s : Steps f g) (xs : List Term) :
    Steps (applyArgs f xs) (applyArgs g xs) := by
  induction xs generalizing f g with
  | nil => exact s
  | cons a xs ih => exact ih (s.context (fun x => app x a) Beta.left)
theorem HeadPlus.applyArgs (h : HeadPlus f g) (xs : List Term) :
    HeadPlus (applyArgs f xs) (applyArgs g xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons a xs ih => exact ih (h.appL a)
def splitAppsAux : Term → List Term → Term × List Term
  | app f a, acc => splitAppsAux f (a :: acc)
  | t, acc => (t, acc)
def splitApps (t : Term) : Term × List Term := splitAppsAux t []
theorem splitAppsAux_eq (t : Term) (acc : List Term) :
    applyArgs (splitAppsAux t acc).1 (splitAppsAux t acc).2 = applyArgs t acc := by
  induction t generalizing acc with
  | var _ => rfl
  | lam _ => rfl
  | app f a ihf _ => exact ihf (a :: acc)
theorem splitApps_eq (t : Term) : applyArgs (splitApps t).1 (splitApps t).2 = t :=
  splitAppsAux_eq t []
def headStep? : Term → Option Term
  | app (lam b) a => some (subst 0 a b)
  | app f a => match headStep? f with | some f' => some (app f' a) | none => none
  | _ => none
theorem headStep?_sound {t u : Term} (h : headStep? t = some u) : Head t u := by
  induction t generalizing u with
  | var _ => cases h
  | lam _ => cases h
  | app f a ihf _ =>
    cases f with
    | lam b => simp [headStep?] at h; subst h; exact .root
    | var _ => simp [headStep?] at h
    | app f1 f2 =>
      simp only [headStep?] at h
      cases hf : headStep? (app f1 f2) with
      | none => rw [hf] at h; cases h
      | some f' => rw [hf] at h; cases h; exact .left (ihf hf)
def walkHead : Nat → Term → Option Term
  | 0, t => some t
  | k + 1, t => match headStep? t with | none => none | some u => walkHead k u
theorem walkHead_steps {k : Nat} {t u : Term} (h : walkHead k t = some u) : Steps t u := by
  induction k generalizing t with
  | zero => simp [walkHead] at h; subst h; exact .refl
  | succ k ih =>
    simp only [walkHead] at h
    cases hv : headStep? t with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact .next (headStep?_sound hv).beta (ih h)
theorem walkHead_plus {k : Nat} {t u : Term} (hk : 0 < k) (h : walkHead k t = some u) :
    HeadPlus t u := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [walkHead] at h
    cases hv : headStep? t with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact ⟨v, headStep?_sound hv, walkHead_steps h⟩
def closed (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | lam b => closed (d + 1) b
  | app f a => closed d f && closed d a
theorem closed_mono {d d' : Nat} {t : Term} (hle : d ≤ d') (h : closed d t = true) :
    closed d' t = true := by
  induction t generalizing d d' with
  | var i => simp only [closed, decide_eq_true_eq] at h ⊢; omega
  | lam b ih => exact ih (Nat.succ_le_succ hle) h
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at h ⊢
    exact ⟨ihf hle h.1, iha hle h.2⟩
theorem closed_subst {d k : Nat} {t u : Term} (hle : d ≤ k) (h : closed d t = true) :
    subst k u t = t := by
  induction t generalizing d k u with
  | var i => simp only [closed, decide_eq_true_eq] at h; simp [subst, show i < k by omega]
  | lam b ih => exact congrArg lam (ih (Nat.succ_le_succ hle) h)
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at h
    exact app_eq (ihf hle h.1) (iha hle h.2)
theorem closed_lift_succ {d k : Nat} {t : Term} (h : closed d t = true) :
    closed (d + 1) (lift k t) = true := by
  induction t generalizing d k with
  | var i =>
    simp only [closed, decide_eq_true_eq] at h
    simp only [lift, closed, decide_eq_true_eq]; split <;> omega
  | lam b ih => exact ih h
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at h
    simp only [lift, closed, ihf h.1, iha h.2, Bool.and_self]
theorem closed_subst_drop {d : Nat} {t u : Term}
    (ht : closed (d + 1) t = true) (hu : closed d u = true) :
    closed d (subst d u t) = true := by
  induction t generalizing d u with
  | var i =>
    simp only [closed, decide_eq_true_eq] at ht
    simp only [subst]
    split
    · simp only [closed, decide_eq_true_eq]; omega
    · split
      · exact hu
      · simp only [closed, decide_eq_true_eq]; omega
  | lam b ih => exact ih ht (closed_lift_succ hu)
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at ht
    simp only [subst, closed, ihf ht.1 hu, iha ht.2 hu, Bool.and_self]
theorem beta_lift (p : Beta t u) (k : Nat) : Beta (lift k t) (lift k u) := by
  induction p generalizing k with
  | root => rw [lift_sub_hi _ _ (Nat.zero_le k)]; exact .root
  | body _ ih => exact .body (ih (k + 1))
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
theorem beta_subst (p : Beta t u) (k : Nat) (a : Term) : Beta (subst k a t) (subst k a u) := by
  induction p generalizing k a with
  | root => rw [sub_sub _ _ _ (Nat.zero_le k)]; exact .root
  | body _ ih => exact .body (ih (k + 1) (lift 0 a))
  | left _ ih => exact .left (ih k a)
  | right _ ih => exact .right (ih k a)
theorem steps_subst (p : Steps t u) (k : Nat) (a : Term) : Steps (subst k a t) (subst k a u) := by
  induction p with
  | refl => exact .refl
  | next h _ ih => exact .next (beta_subst h k a) ih
theorem head_subst (p : Head t u) (k : Nat) (a : Term) : Head (subst k a t) (subst k a u) := by
  induction p generalizing k a with
  | root => rw [sub_sub _ _ _ (Nat.zero_le k)]; exact .root
  | left _ ih => exact .left (ih k a)
theorem headPlus_subst (p : HeadPlus t u) (k : Nat) (a : Term) :
    HeadPlus (subst k a t) (subst k a u) := by
  obtain ⟨v, hv, sv⟩ := p; exact ⟨subst k a v, head_subst hv k a, steps_subst sv k a⟩
theorem steps_app (p : Steps f f') (q : Steps a a') : Steps (app f a) (app f' a') :=
  (p.context (fun x => app x a) Beta.left).trans (q.context (fun x => app f' x) Beta.right)
def lift0 : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lift 0 (lift0 k t)
theorem lift0_eq_lift (k : Nat) (t : Term) : lift0 (k + 1) t = lift k (lift0 k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show lift 0 (lift0 (k + 1) t) = lift (k + 1) (lift 0 (lift0 k t))
    rw [ih]; exact lift_lift (lift0 k t) (Nat.zero_le k)
theorem subst_lift0 (k : Nat) (a t : Term) : subst k a (lift0 (k + 1) t) = lift0 k t := by
  rw [lift0_eq_lift, sub_lift]
def KTerm (x : Term) : Term := lam (lift 0 x)
theorem KTerm_step (x y : Term) : HeadPlus (app (KTerm x) y) x :=
  ⟨subst 0 y (lift 0 x), .root, by rw [sub_lift]; exact .refl⟩
def stripLams : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, lam b => stripLams n b
  | _ + 1, _ => none
theorem stripLams_noNormalForm {n : Nat} {t b : Term}
    (hs : stripLams n t = some b) (hb : ¬ HasNormalForm b) : ¬ HasNormalForm t := by
  induction n generalizing t with
  | zero => simp [stripLams] at hs; subst hs; exact hb
  | succ n ih =>
    cases t with
    | lam t' =>
      intro ⟨v, p, nf⟩
      obtain ⟨w, rfl, sw⟩ := Limb.Recurrence.splitLam p rfl
      exact ih hs ⟨w, sw, fun ⟨u, hu⟩ => nf ⟨lam u, .body hu⟩⟩
    | _ => simp [stripLams] at hs
def isRigidHead (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | app f _ => isRigidHead d f
  | lam _ => false
theorem isRigidHead_neutral {d k : Nat} {t a : Term} (hle : d ≤ k) (h : isRigidHead d t = true) :
    Limb.Recurrence.Neutral (subst k a t) := by
  induction t with
  | var i =>
    simp only [isRigidHead, decide_eq_true_eq] at h
    simp only [subst, show i < k by omega, ite_true]; exact .var
  | app f _ ihf _ => exact .ap (ihf h)
  | lam _ => cases h

-- ============================================================================
-- Section 3: Mode `RB` — RigidBranch (BLC 44 Row 1)
-- Bounded single-target scheme slated for future generalization.
-- ============================================================================
namespace RB

structure Laws where
  nl : Nat
  f : Term
  h0 : Term
  a0 : Term
  p01 : Term
  hf : closed nl f = true
  hh0 : closed (nl + 1) h0 = true
  ha0 : closed (nl + 1) a0 = true
  hp01 : closed (nl + 2) p01 = true
  lawF : ∀ x, Steps (app f x) (app (app x (subst nl x h0)) (subst nl x a0))
  lawA : ∀ x, ∃ u, Steps (subst nl x a0) u ∧ Limb.Recurrence.Neutral u
  lawH : ∀ x y, closed nl x = true → closed nl y = true →
    Steps (app (subst nl x h0) y)
      (app (app x (subst nl x (subst (nl + 1) y p01))) (app x y))
  lawP : ∀ x y z, closed nl x = true → closed nl y = true →
    Steps (app (subst nl x (subst (nl + 1) y p01)) z) y
def H (L : Laws) (x : Term) : Term := subst L.nl x L.h0
def A (L : Laws) (x : Term) : Term := subst L.nl x L.a0
def P (L : Laws) (x y : Term) : Term := subst L.nl x (subst (L.nl + 1) y L.p01)
def Hn (L : Laws) : Nat → Term | 0 => L.f | n + 1 => H L (Hn L n)
theorem Hn_closed (L : Laws) (n : Nat) : closed L.nl (Hn L n) = true := by
  induction n with | zero => exact L.hf | succ _ ih => exact closed_subst_drop L.hh0 ih
theorem P_closed (L : Laws) {x y : Term} (hx : closed L.nl x = true) (hy : closed L.nl y = true) :
    closed L.nl (P L x y) = true :=
  closed_subst_drop (closed_subst_drop L.hp01 (closed_mono (Nat.le_succ _) hy)) hx
def PopsTo (y : Term) : Nat → Term → Prop
  | 0, q => Steps q y
  | k + 1, q => ∀ a, PopsTo y k (app q a)
theorem PopsTo_applyArgs {y q : Term} {xs : List Term} (h : PopsTo y xs.length q) :
    Steps (applyArgs q xs) y := by
  induction xs generalizing q with | nil => exact h | cons a _ ih => exact ih (h a)
theorem PopsTo_of_steps {y q1 q2 : Term} {k : Nat} (s : Steps q1 q2) (h : PopsTo y k q2) :
    PopsTo y k q1 := by
  induction k generalizing q1 q2 with
  | zero => exact s.trans h
  | succ k ih => intro b; exact ih (s.context (fun t => app t b) Beta.left) (h b)
theorem PopsTo_P (L : Laws) {y x q : Term} {k : Nat}
    (hx : closed L.nl x = true) (hq : closed L.nl q = true)
    (hp : PopsTo y k q) : PopsTo y (k + 1) (P L x q) :=
  fun a => PopsTo_of_steps (L.lawP x q a hx hq) hp
def NeutralStep (t : Term) : Prop := ∃ u, Steps t u ∧ Limb.Recurrence.Neutral u
theorem NeutralStep.applyArgs {t : Term} (h : NeutralStep t) (xs : List Term) :
    NeutralStep (applyArgs t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons a _ ih =>
    obtain ⟨u, su, nu⟩ := h
    exact ih ⟨app u a, su.context (fun x => app x a) Beta.left, .ap nu⟩
theorem NeutralStep.of_steps {t u : Term} (s : Steps t u) (h : NeutralStep u) : NeutralStep t := by
  obtain ⟨v, sv, nv⟩ := h; exact ⟨v, s.trans sv, nv⟩
theorem hn_on_neutral_aux (L : Laws) :
    ∀ (m k : Nat) (q u : Term) (xs : List Term),
      closed L.nl q = true → PopsTo u k q → k ≤ xs.length + 2 → NeutralStep u →
      NeutralStep (applyArgs (app (Hn L m) q) xs)
  | 0, k, q, u, xs, _, hp, hle, hu => by
    let all := H L q :: A L q :: xs
    have s1 : Steps (applyArgs (app L.f q) xs) (applyArgs q all) := steps_applyArgs (L.lawF q) xs
    have hk : k ≤ all.length := by simp [all]; omega
    have hlen : (all.take k).length = k := List.length_take_of_le hk
    have hpop : Steps (applyArgs q (all.take k)) u := PopsTo_applyArgs (by rw [hlen]; exact hp)
    have s2 : Steps (applyArgs q all) (applyArgs u (all.drop k)) := by
      have hsp : applyArgs q all = applyArgs (applyArgs q (all.take k)) (all.drop k) := by
        rw [← applyArgs_append, List.take_append_drop]
      rw [hsp]; exact steps_applyArgs hpop (all.drop k)
    exact (hu.applyArgs (all.drop k)).of_steps (s1.trans s2)
  | m + 1, k, q, u, xs, hq, hp, hle, hu => by
    have s1 : Steps (applyArgs (app (H L (Hn L m)) q) xs)
        (applyArgs (app (Hn L m) (P L (Hn L m) q)) (app (Hn L m) q :: xs)) :=
      steps_applyArgs (L.lawH (Hn L m) q (Hn_closed L m) hq) xs
    exact (hn_on_neutral_aux L m (k + 1) (P L (Hn L m) q) u (app (Hn L m) q :: xs)
      (P_closed L (Hn_closed L m) hq) (PopsTo_P L (Hn_closed L m) hq hp) (by simp; omega) hu).of_steps s1
def SafeY (L : Laws) (y : Term) : Prop :=
  ∀ a, closed L.nl a = true → NeutralStep a → NeutralStep (app y a)
theorem safeY_hn (L : Laws) (k : Nat) : SafeY L (Hn L k) :=
  fun _ ha hna => hn_on_neutral_aux L k 0 _ _ [] ha .refl (by simp) hna
theorem rb_pop_app (L : Laws) {y : Term} (hy : SafeY L y) :
    ∀ (j : Nat) (q a : Term) (xs : List Term),
      closed L.nl q = true → closed L.nl a = true →
      PopsTo y (xs.length + 2) q → NeutralStep a →
      NeutralStep (applyArgs (app (Hn L j) q) (xs ++ [a]))
  | 0, q, a, xs, _, ha, hp, hna => by
    have s1 : Steps (applyArgs (app L.f q) (xs ++ [a]))
        (applyArgs q ((H L q :: A L q :: xs) ++ [a])) := steps_applyArgs (L.lawF q) (xs ++ [a])
    have hlen : (H L q :: A L q :: xs).length = xs.length + 2 := by simp
    have hpop : Steps (applyArgs q (H L q :: A L q :: xs)) y := PopsTo_applyArgs (by rw [hlen]; exact hp)
    have s2 : Steps (applyArgs q ((H L q :: A L q :: xs) ++ [a])) (app y a) := by
      rw [applyArgs_append]; exact steps_applyArgs hpop [a]
    exact (hy a ha hna).of_steps (s1.trans s2)
  | j + 1, q, a, xs, hq, ha, hp, hna => by
    have s1 : Steps (applyArgs (app (H L (Hn L j)) q) (xs ++ [a]))
        (applyArgs (app (Hn L j) (P L (Hn L j) q)) ((app (Hn L j) q :: xs) ++ [a])) :=
      steps_applyArgs (L.lawH (Hn L j) q (Hn_closed L j) hq) (xs ++ [a])
    have hpp : PopsTo y ((app (Hn L j) q :: xs).length + 2) (P L (Hn L j) q) := by
      rw [List.length_cons, Nat.succ_add]; exact PopsTo_P L (Hn_closed L j) hq hp
    exact (rb_pop_app L hy j (P L (Hn L j) q) a (app (Hn L j) q :: xs)
      (P_closed L (Hn_closed L j) hq) ha hpp hna).of_steps s1
theorem rb_left_neutral (L : Laws) {y : Term} (hy : SafeY L y) :
    ∀ (m : Nat) (q : Term), closed L.nl q = true → PopsTo y 1 q → NeutralStep (app (Hn L m) q)
  | 0, q, hq, hp =>
    (hy (A L q) (closed_subst_drop L.ha0 hq) (L.lawA q)).of_steps
      ((L.lawF q).trans ((hp (H L q)).context (fun t => app t (A L q)) Beta.left))
  | m + 1, q, hq, hp => by
    have s1 := L.lawH (Hn L m) q (Hn_closed L m) hq
    have hna := rb_left_neutral L hy m q hq hp
    have hac : closed L.nl (app (Hn L m) q) = true := by simp [closed, Hn_closed L m, hq]
    exact (rb_pop_app L hy m (P L (Hn L m) q) (app (Hn L m) q) []
      (P_closed L (Hn_closed L m) hq) hac (PopsTo_P L (Hn_closed L m) hq hp) hna).of_steps s1
def stateTerm (L : Laws) : Nat × Nat → Term | (k, m) => app (Hn L m) (Hn L (k + 1))
theorem state_step_pos (L : Laws) (k m : Nat) :
    ∃ u, Steps (stateTerm L (k, m + 1)) (app u (stateTerm L (k, m))) ∧ Limb.Recurrence.Neutral u := by
  have s1 := L.lawH (Hn L m) (Hn L (k + 1)) (Hn_closed L m) (Hn_closed L (k + 1))
  obtain ⟨u, su, nu⟩ := rb_left_neutral L (safeY_hn L (k + 1)) m _
    (P_closed L (Hn_closed L m) (Hn_closed L (k + 1)))
    (PopsTo_P L (Hn_closed L m) (Hn_closed L (k + 1)) .refl)
  exact ⟨u, s1.trans (su.context (fun t => app t _) Beta.left), nu⟩
theorem state_noNormalForm (L : Laws) (s0 : Nat × Nat) : ¬ HasNormalForm (stateTerm L s0) := by
  apply Limb.Recurrence.endless (stateTerm L)
  intro ⟨k, m⟩
  cases m with
  | zero =>
    have sf := L.lawF (Hn L (k + 1))
    obtain ⟨u, su, nu⟩ := state_step_pos L (k + 1) k
    exact ⟨(k + 1, k), app (app u (stateTerm L (k + 1, k))) (A L (Hn L (k + 1))), 1,
      sf.trans (su.context (fun t => app t _) Beta.left), .funPart (.ap nu) (.arg nu .here)⟩
  | succ m =>
    obtain ⟨u, su, nu⟩ := state_step_pos L k m
    exact ⟨(k, m), app u (stateTerm L (k, m)), 0, su, .arg nu .here⟩
theorem noNormalForm_ff (L : Laws) : ¬ HasNormalForm (app L.f L.f) := by
  obtain ⟨u, s2, nu⟩ := state_step_pos L 1 0
  have sAll : Steps (app L.f L.f)
      (app (app (app u (stateTerm L (1, 0))) (A L (Hn L 1))) (A L L.f)) :=
    (L.lawF L.f).trans
      (((L.lawF (Hn L 1)).trans (s2.context (fun t => app t _) Beta.left)).context
        (fun t => app t _) Beta.left)
  have hneeds : Limb.Recurrence.Needs (stateTerm L (1, 0)) 3
      (app (app (app u (stateTerm L (1, 0))) (A L (Hn L 1))) (A L L.f)) :=
    .funPart (.ap (.ap nu)) (.funPart (.ap nu) (.arg nu .here))
  intro ⟨v, sv, nf⟩
  obtain ⟨w, r1, r2⟩ := confluence sAll sv
  obtain rfl := Limb.Recurrence.same r2 nf
  obtain ⟨w', sw', nfw', _⟩ := Limb.Recurrence.project hneeds r1 nf
  exact state_noNormalForm L (1, 0) ⟨w', sw', nfw'⟩
def checkRBInner (nl rigid inner pop : Nat) (h0 a0 : Term) : Bool :=
  match walkHead rigid a0, walkHead inner (app h0 (var (nl + 1))) with
  | some ar, some (app (app (var x1) p01) pad) =>
    if isRigidHead nl ar && x1 == nl && pad == app (var nl) (var (nl + 1)) && closed (nl + 2) p01 then
      walkHead pop (app p01 (var (nl + 2))) == some (var (nl + 1))
    else false
  | _, _ => false
def verifyRB (t : Term) (nl cut outer rigid inner pop : Nat) : Bool :=
  if outer == 0 || inner == 0 || pop == 0 || cut > 32 || outer > 32 || rigid > 32 || inner > 32 || pop > 32 then false
  else match stripLams nl t with
  | none => false
  | some body => match walkHead cut body with
    | some (app f f') =>
      if f == f' && closed nl f then
        match walkHead outer (app f (var nl)) with
        | some (app (app (var x0) h0) a0) =>
          if x0 == nl && closed (nl + 1) h0 && closed (nl + 1) a0 then
            checkRBInner nl rigid inner pop h0 a0
          else false
        | _ => false
      else false
    | _ => false
theorem verifyRB_sound {t : Term} {nl cut outer rigid inner pop : Nat}
    (h : verifyRB t nl cut outer rigid inner pop = true) : ¬ HasNormalForm t := by
  unfold verifyRB at h
  split at h; · cases h
  cases hsl : stripLams nl t with
  | none => simp [hsl] at h
  | some body =>
    simp only [hsl] at h
    cases hcut : walkHead cut body with
    | none => simp [hcut] at h
    | some u =>
      simp only [hcut] at h
      cases u with
      | var _ => simp at h
      | lam _ => simp at h
      | app f f' =>
        simp only [] at h
        split at h
        · rename_i hfc
          simp only [Bool.and_eq_true, beq_iff_eq] at hfc
          obtain ⟨rfl, hfcl⟩ := hfc
          cases hout : walkHead outer (app f (var nl)) with
          | none => simp [hout] at h
          | some v =>
            simp only [hout] at h
            cases v with
            | var _ => simp at h
            | lam _ => simp at h
            | app v1 a0 =>
              cases v1 with
              | var _ => simp at h
              | lam _ => simp at h
              | app x0t h0 =>
                cases x0t with
                | lam _ => simp at h
                | app _ _ => simp at h
                | var x0 =>
                  simp only [] at h
                  split at h
                  · rename_i hhc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hhc
                    obtain ⟨⟨hx0, hh0⟩, ha0⟩ := hhc; subst hx0
                    unfold checkRBInner at h
                    cases hrig : walkHead rigid a0 with
                    | none => simp [hrig] at h
                    | some ar =>
                      cases hin : walkHead inner (app h0 (var (x0 + 1))) with
                      | none => simp [hrig, hin] at h
                      | some w =>
                        simp only [hrig, hin] at h
                        cases w with
                        | var _ => simp at h
                        | lam _ => simp at h
                        | app w1 pad =>
                          cases w1 with
                          | var _ => simp at h
                          | lam _ => simp at h
                          | app x1t p01 =>
                            cases x1t with
                            | lam _ => simp at h
                            | app _ _ => simp at h
                            | var x1 =>
                              simp only [] at h
                              split at h
                              · rename_i hpc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hpc
                                obtain ⟨⟨⟨har, hx1⟩, hpad⟩, hp01⟩ := hpc
                                rw [hx1] at hin
                                subst hpad
                                have hpop : walkHead pop (app p01 (var (x0 + 2))) = some (var (x0 + 1)) := by
                                  simpa [beq_iff_eq] using h
                                let L : Laws := {
                                  nl := x0, f := f, h0 := h0, a0 := a0, p01 := p01
                                  hf := hfcl, hh0 := hh0, ha0 := ha0, hp01 := hp01
                                  lawF := fun x => by
                                    have s := steps_subst (walkHead_steps hout) x0 x
                                    simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                      closed_subst (Nat.le_refl x0) hfcl] at s; exact s
                                  lawA := fun x =>
                                    ⟨subst x0 x ar, steps_subst (walkHead_steps hrig) x0 x,
                                      isRigidHead_neutral (Nat.le_refl x0) har⟩
                                  lawH := fun x y _ hy => by
                                    have s := steps_subst (steps_subst (walkHead_steps hin) (x0 + 1) y) x0 x
                                    simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                      show x0 < x0 + 1 by omega,
                                      closed_subst (Nat.le_refl (x0 + 1)) hh0,
                                      closed_subst (Nat.le_refl x0) hy] at s; exact s
                                  lawP := fun x y z _ hy => by
                                    have s := steps_subst (steps_subst (steps_subst (walkHead_steps hpop)
                                      (x0 + 2) (lift x0 (lift x0 z))) (x0 + 1) y) x0 x
                                    simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                      show x0 + 1 < x0 + 2 by omega,
                                      closed_subst (Nat.le_refl (x0 + 2)) hp01,
                                      closed_subst (Nat.le_refl x0) hy] at s
                                    rw [lift_lift z (Nat.le_refl x0), sub_lift, sub_lift] at s; exact s
                                }
                                exact stripLams_noNormalForm hsl (backwards (walkHead_steps hcut) (noNormalForm_ff L))
                              · cases h
                  · cases h
        · cases h

end RB

-- ============================================================================
-- Section 4: Mode `FC` — ForcingChain (Note 48; BLC 44 Rows 3 & 8)
-- ============================================================================
namespace FC

structure Laws where
  f : Term
  h0 : Term
  hf : closed 0 f = true
  hh0 : closed 1 h0 = true
  lawF : ∀ x, HeadPlus (app f x) (app x (subst 0 x h0))
  lawH : ∀ x y z, HeadPlus (app (app (subst 0 x h0) y) z) (app x (app z (app y (KTerm z))))
def H (L : Laws) (x : Term) : Term := subst 0 x L.h0
def b (y v : Term) : Term := app v (app y (KTerm v))
def Transparent (w : Term) : Prop := ∀ v, HeadForce (app w v) v
theorem transparent_F (L : Laws) : Transparent L.f :=
  fun v => (L.lawF v).headForce.trans (.appL v (H L v))
theorem transparent_H (L : Laws) {w : Term} (hw : Transparent w) (y : Term) :
    Transparent (app (H L w) y) := fun v =>
  ((L.lawH w y v).headForce.trans (hw (b y v))).trans (.appL v _)
theorem H_step_K (L : Laws) (w y v : Term) :
    Steps (app (app (H L w) y) (KTerm v)) (app w v) :=
  (L.lawH w y (KTerm v)).steps.trans
    ((KTerm_step v _).steps.context (fun t => app w t) Beta.right)
theorem b_steps_arg {y v1 v2 : Term} (s : Steps v1 v2) : Steps (b y v1) (b y v2) :=
  steps_app s (s.context (fun t => app y (KTerm t)) (fun p => Beta.right (Beta.body (beta_lift p 0))))
def C (L : Laws) : Term := H L (H L L.f)
def T (L : Laws) : Term := app (H L L.f) (C L)
def D (L : Laws) : Term := app (H L (H L L.f)) (KTerm (H L (T L)))
def U (L : Laws) : Term := app (H L (T L)) (D L)
def V (L : Laws) : Term := app (H L L.f) (H L (U L))
def Z (L : Laws) : Nat → Term
  | 0 => app (H L (U L)) (V L)
  | n + 1 =>
    let zn := Z L n
    app (H L L.f) (app (H L zn) (app (H L zn) (H L (H L zn))))
def A (L : Laws) (n : Nat) : Term := app (H L (Z L n)) (H L (H L (Z L n)))
def Q (L : Laws) (n : Nat) : Term := app (H L (Z L n)) (A L n)
theorem transparent_T (L : Laws) : Transparent (T L) := transparent_H L (transparent_F L) _
theorem transparent_U (L : Laws) : Transparent (U L) := transparent_H L (transparent_T L) _
theorem transparent_Z (L : Laws) (n : Nat) : Transparent (Z L n) := by
  cases n with
  | zero => exact transparent_H L (transparent_U L) _
  | succ _ => exact transparent_H L (transparent_F L) _
theorem Z0_step (L : Laws) (v : Term) : HeadForce (app (Z L 0) v) (app v (app L.f v)) :=
  ((L.lawH (U L) (V L) v).headForce.trans (transparent_U L _)).trans
    (HeadForce.of_steps ((H_step_K L L.f (H L (U L)) v).context (fun t => app v t) Beta.right))
theorem Zsucc_step (L : Laws) (n : Nat) (v : Term) :
    HeadForce (app (Z L (n + 1)) v) (app v (app (Z L n) v)) :=
  ((L.lawH L.f (Q L n) v).headForce.trans (transparent_F L _)).trans
    (HeadForce.of_steps ((H_step_K L (Z L n) (A L n) v).context (fun t => app v t) Beta.right))
theorem Z_to_F (L : Laws) (n : Nat) {v : Term} (hv : Transparent v) :
    HeadForce (app (Z L n) v) (app L.f v) := by
  induction n with
  | zero => exact (Z0_step L v).trans (hv (app L.f v))
  | succ n ih => exact ((Zsucc_step L n v).trans (hv (app (Z L n) v))).trans ih
theorem delayed_operand (L : Laws) {w : Term}
    (hw : Transparent w) (hwF : ∀ v, Transparent v → HeadForce (app w v) (app L.f v))
    (z : Term) : HeadForce (app L.f (app (H L w) z)) z := by
  let Y := app (H L w) z
  let D' := app z (KTerm (H L Y))
  let Lc := app (H L Y) D'
  have h1 : HeadForce (app L.f Y) (app w Lc) :=
    (L.lawF Y).headForce.trans (L.lawH w z (H L Y)).headForce
  have hLc_step : ∀ v, HeadForce (app Lc v)
      (app (app v (app D' (KTerm v))) (app z (KTerm (b D' v)))) := fun v =>
    ((L.lawH Y D' v).headForce.trans (L.lawH w z (b D' v)).headForce).trans (hw _)
  have hLc_tr : Transparent Lc := fun v => ((hLc_step v).trans (.appL _ _)).trans (.appL _ _)
  have h2 : HeadForce (app w Lc) (app Lc (H L Lc)) :=
    (hwF Lc hLc_tr).trans (L.lawF Lc).headForce
  have h4 : HeadForce (app (app (H L Lc) (app D' (KTerm (H L Lc))))
      (app z (KTerm (b D' (H L Lc))))) z :=
    (((L.lawH Lc _ _).headForce.trans (hLc_tr _)).trans (.appL _ _)).trans (.appL z _)
  exact ((h1.trans h2).trans (hLc_step (H L Lc))).trans h4
theorem Z_descent (L : Laws) (n : Nat) : HeadStrict (app L.f (Z L n)) (app L.f (Z L (n + 1))) := by
  let W := Z L n
  have hpeel : ∀ i, HeadForce (app (Z L i) (H L W)) (app (Z L 0) (H L W)) := by
    intro i
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have s1 : HeadForce (app (Z L (i + 1)) (H L W))
          (app L.f (app (H L W) (app (Z L i) (H L W)))) :=
        (L.lawH L.f (Q L i) (H L W)).headForce.trans
          (HeadForce.of_steps (((H_step_K L (Z L i) (A L i) (H L W)).context
            (fun t => app (H L W) t) Beta.right).context (fun t => app L.f t) Beta.right))
      exact (s1.trans (delayed_operand L (transparent_Z L n) (fun _ hv => Z_to_F L n hv) _)).trans ih
  have hZ0 : HeadForce (app (Z L 0) (H L W)) (b (D L) (Q L n)) := by
    have ha := ((L.lawH (U L) (V L) (H L W)).headForce.trans (L.lawH (T L) (D L) _).headForce).trans
      (transparent_T L _)
    have hb : Steps (b (V L) (H L W)) (Q L n) :=
      ((H_step_K L L.f (H L (U L)) (H L W)).trans (L.lawF (H L W)).steps).context
        (fun t => app (H L W) t) Beta.right
    exact ha.trans (HeadForce.of_steps (b_steps_arg hb))
  have hD : Steps (b (D L) (Q L n)) (app (Q L n) (Z L (n + 1))) :=
    (H_step_K L (H L L.f) (KTerm (H L (T L))) (Q L n)).context (fun t => app (Q L n) t) Beta.right
  have hQJ : HeadForce (app (Q L n) (Z L (n + 1))) (app L.f (Z L (n + 1))) := by
    let J := Z L (n + 1)
    have h1 := (L.lawH W (A L n) J).headForce.trans (transparent_Z L n _)
    have h2 : Steps (b (A L n) J) (app J (app W J)) :=
      (H_step_K L W (H L (H L W)) J).context (fun t => app J t) Beta.right
    exact ((h1.trans (HeadForce.of_steps h2)).trans (transparent_Z L (n + 1) _)).trans
      (Z_to_F L n (transparent_Z L (n + 1)))
  exact (L.lawF W).headStrict.trans_force
    (((hpeel n).trans hZ0).trans ((HeadForce.of_steps hD).trans hQJ))
theorem noStops_FZ0 (L : Laws) : NoStops (app L.f (Z L 0)) :=
  HeadStrict.noStops_chain (fun n => app L.f (Z L n)) (fun n => ⟨n + 1, Z_descent L n⟩) 0
def Yf (L : Laws) (z : Term) : Term := app (H L (H L L.f)) (KTerm z)
def Mf (L : Laws) (z : Term) : Term := app (H L (Yf L z)) z
theorem Yf_step (L : Laws) (z v : Term) : Steps (app (Yf L z) v) (app (H L L.f) (app v z)) :=
  (L.lawH (H L L.f) (KTerm z) v).steps.trans
    (((KTerm_step z (KTerm v)).steps.context (fun t => app v t) Beta.right).context
      (fun t => app (H L L.f) t) Beta.right)
theorem right_entry (L : Laws) : HeadForce (app L.f (app L.f L.f)) (app L.f (Z L 0)) := by
  have hFF : Steps (app L.f L.f) (T L) := (L.lawF L.f).steps.trans (L.lawF (H L L.f)).steps
  have hFT : Steps (app L.f (T L)) (app L.f (U L)) :=
    (L.lawF (T L)).steps.trans (L.lawH L.f (C L) (H L (T L))).steps
  have hFU : Steps (app L.f (U L)) (app L.f (b (C L) (Z L 0))) := by
    have sb : Steps (b (D L) (H L (U L))) (Z L 0) :=
      (H_step_K L (H L L.f) (KTerm (H L (T L))) (H L (U L))).context
        (fun t => app (H L (U L)) t) Beta.right
    exact (L.lawF (U L)).steps.trans ((L.lawH (T L) (D L) (H L (U L))).steps.trans
      ((L.lawH L.f (C L) _).steps.trans ((b_steps_arg sb).context (fun t => app L.f t) Beta.right)))
  let Z0 := Z L 0
  let Y := Yf L Z0
  let t0 := app (app L.f Y) Z0
  have hpassT : HeadForce (app Z0 Y) (b (D L) (b (V L) Y)) :=
    ((L.lawH (U L) (V L) Y).headForce.trans (L.lawH (T L) (D L) _).headForce).trans (transparent_T L _)
  have hbV : Steps (b (V L) Y) (app (H L L.f) t0) :=
    ((H_step_K L L.f (H L (U L)) Y).context (fun t => app Y t) Beta.right).trans (Yf_step L Z0 _)
  have hbD : HeadForce (b (D L) (app (H L L.f) t0)) t0 := by
    let r := app (H L L.f) t0
    have s1 := (H_step_K L (H L L.f) (KTerm (H L (T L))) r).context (fun x => app r x) Beta.right
    have h2 := (L.lawH L.f t0 (app (H L L.f) r)).headForce.trans (transparent_F L _)
    exact ((HeadForce.of_steps s1).trans h2).trans ((transparent_H L (transparent_F L) r _).trans (.appL t0 _))
  have ht0 : HeadForce t0 (app L.f Z0) := by
    have sFY : Steps (app L.f Y) (app (H L L.f) (Mf L Z0)) :=
      (L.lawF Y).steps.trans (Yf_step L Z0 (H L Y))
    have h1 := ((HeadForce.of_steps (sFY.context (fun x => app x Z0) Beta.left)).trans
      (L.lawH L.f (Mf L Z0) Z0).headForce).trans (transparent_F L _)
    have sMZ := (H_step_K L Y Z0 Z0).context (fun x => app Z0 x) Beta.right
    have hYZ_tr : Transparent (app Y Z0) := fun v =>
      (HeadForce.of_steps ((Yf_step L Z0 Z0).context (fun x => app x v) Beta.left)).trans
        (transparent_H L (transparent_F L) (app Z0 Z0) v)
    have h4 := (HeadForce.of_steps ((Yf_step L Z0 Z0).context (fun x => app L.f x) Beta.right)).trans
      (delayed_operand L (transparent_F L) (fun _ _ => .refl _) (app Z0 Z0))
    exact ((((h1.trans (HeadForce.of_steps sMZ)).trans (Z0_step L _)).trans (hYZ_tr _)).trans h4).trans
      (Z_to_F L 0 (transparent_Z L 0))
  have s0 := (hFF.context (fun x => app L.f x) Beta.right).trans (hFT.trans hFU)
  exact (((HeadForce.of_steps s0).trans (transparent_F L _)).trans hpassT).trans
    (((HeadForce.of_steps (b_steps_arg hbV)).trans hbD).trans ht0)
theorem left_entry (L : Laws) : HeadForce (app (app L.f L.f) L.f) (app L.f (app L.f L.f)) := by
  let Y := Yf L L.f
  let M := Mf L L.f
  let J := app (H L L.f) M
  let E := app (H L L.f) (app (H L J) L.f)
  let Lc := app (H L J) E
  let Z' := app (H L Lc) (app L.f (H L Lc))
  have hFF : Steps (app L.f L.f) (T L) := (L.lawF L.f).steps.trans (L.lawF (H L L.f)).steps
  have s1 := (hFF.context (fun x => app x L.f) Beta.left).trans (L.lawH L.f (C L) L.f).steps
  have sFJ := ((L.lawF Y).steps.trans (Yf_step L L.f (H L Y))).context (fun x => app L.f x) Beta.right
  have s2 : Steps (app L.f J) (app L.f Lc) :=
    (L.lawF J).steps.trans ((L.lawH L.f M (H L J)).steps.trans
      ((((H_step_K L Y L.f (H L J)).trans (Yf_step L L.f (H L J))).context
        (fun x => app (H L J) x) Beta.right).context (fun x => app L.f x) Beta.right))
  have hFLc : HeadForce (app L.f Lc) (app Z' (app Y Z')) := by
    have sd : Steps (b E (H L Lc)) Z' :=
      (H_step_K L L.f (app (H L J) L.f) (H L Lc)).context (fun x => app (H L Lc) x) Beta.right
    have se : Steps (b M (b E (H L Lc))) (app Z' (app Y Z')) :=
      (b_steps_arg sd).trans ((H_step_K L Y L.f Z').context (fun x => app Z' x) Beta.right)
    exact (HeadForce.of_steps ((L.lawF Lc).steps.trans ((L.lawH J E (H L Lc)).steps.trans
      ((L.lawH L.f M _).steps.trans (se.context (fun x => app L.f x) Beta.right))))).trans
      (transparent_F L _)
  have hJ_tr : Transparent J := transparent_H L (transparent_F L) M
  have hLc_tr : Transparent Lc := transparent_H L hJ_tr E
  have hLc_step : ∀ v, HeadForce (app Lc v) (app v (app L.f v)) := fun v =>
    ((L.lawH J E v).headForce.trans (hJ_tr _)).trans
      (HeadForce.of_steps ((H_step_K L L.f (app (H L J) L.f) v).context (fun x => app v x) Beta.right))
  have hZ'_step : ∀ v, HeadForce (app Z' v) (app v (app Lc v)) := fun v =>
    ((L.lawH Lc _ v).headForce.trans (hLc_tr _)).trans
      (HeadForce.of_steps ((((L.lawF (H L Lc)).steps.context (fun x => app x (KTerm v)) Beta.left).trans
        (H_step_K L Lc (H L (H L Lc)) v)).context (fun x => app v x) Beta.right))
  let r := app Y Z'
  have hr_tr : Transparent r := fun v =>
    (HeadForce.of_steps ((Yf_step L L.f Z').context (fun x => app x v) Beta.left)).trans
      (transparent_H L (transparent_F L) (app Z' L.f) v)
  have h1 : HeadForce (app Z' r) (app Lc r) := (hZ'_step r).trans (hr_tr _)
  have h2 : HeadForce (app Lc r) (app L.f r) := (hLc_step r).trans (hr_tr _)
  have h3 : HeadForce (app L.f r) (app Z' L.f) :=
    (HeadForce.of_steps ((Yf_step L L.f Z').context (fun x => app L.f x) Beta.right)).trans
      (delayed_operand L (transparent_F L) (fun _ _ => .refl _) (app Z' L.f))
  have h4 : HeadForce (app Z' L.f) (app Lc L.f) := (hZ'_step L.f).trans (transparent_F L _)
  have h5 : HeadForce (app Lc L.f) (app L.f (app L.f L.f)) := hLc_step L.f
  exact (((HeadForce.of_steps (s1.trans (sFJ.trans s2))).trans hFLc).trans h1).trans
    (((h2.trans h3).trans h4).trans h5)
def checkFCShape (isLeft : Bool) (f : Term) (args : List Term) : Bool :=
  if isLeft then match args with | a :: b :: _ => a == f && b == f | _ => false
  else match args with | app a b :: _ => a == f && b == f | _ => false
def verifyFC (t : Term) (isLeft : Bool) (cut outer inner : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match walkHead cut t with
  | none => false
  | some u =>
    let p := splitApps u
    if checkFCShape isLeft p.1 p.2 && closed 0 p.1 then
      match walkHead outer (app p.1 (var 0)) with
      | some (app (var 0) h0) =>
        if closed 1 h0 then
          walkHead inner (app (app h0 (var 1)) (var 2)) ==
            some (app (var 0) (app (var 2) (app (var 1) (lam (var 3)))))
        else false
      | _ => false
    else false
theorem verifyFC_sound {t : Term} {isLeft : Bool} {cut outer inner : Nat}
    (h : verifyFC t isLeft cut outer inner = true) : ¬ HasNormalForm t := by
  unfold verifyFC at h
  split at h; · cases h
  rename_i hbounds
  have houtPos : 0 < outer := by cases outer with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  have hinPos : 0 < inner := by cases inner with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  cases hcut : walkHead cut t with
  | none => simp [hcut] at h
  | some u =>
    simp only [hcut] at h
    have hsp := splitApps_eq u
    generalize hs : splitApps u = p at h hsp
    rcases p with ⟨f, args⟩
    simp only [] at h hsp
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hshape, hfcl⟩ := hok
      cases hout : walkHead outer (app f (var 0)) with
      | none => simp [hout] at h
      | some v =>
        simp only [hout] at h
        cases v with
        | var _ => simp at h
        | lam _ => simp at h
        | app x0 h0 =>
          cases x0 with
          | lam _ => simp at h
          | app _ _ => simp at h
          | var i0 =>
            cases i0 with
            | succ _ => simp at h
            | zero =>
              simp only [] at h
              split at h
              · rename_i hh0
                have hin : walkHead inner (app (app h0 (var 1)) (var 2)) =
                    some (app (var 0) (app (var 2) (app (var 1) (lam (var 3))))) := by
                  simpa [beq_iff_eq] using h
                let L : Laws := {
                  f := f, h0 := h0, hf := hfcl, hh0 := hh0
                  lawF := fun x => by
                    have s := headPlus_subst (walkHead_plus houtPos hout) 0 x
                    simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                      closed_subst (Nat.le_refl 0) hfcl] at s; exact s
                  lawH := fun x y z => by
                    have s := headPlus_subst (headPlus_subst (headPlus_subst (walkHead_plus hinPos hin)
                      2 (lift0 2 z)) 1 (lift0 1 y)) 0 x
                    simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                      show 0 < 2 by omega, show 1 < 2 by omega, show 0 < 1 by omega,
                      closed_subst (show 1 ≤ 2 by omega) hh0,
                      closed_subst (Nat.le_refl 1) hh0] at s
                    have hz : subst 0 x (subst 1 (lift0 1 y) (lift0 2 z)) = z := by
                      rw [subst_lift0 1 _ z, subst_lift0 0 _ z]; rfl
                    have hy : subst 0 x (lift0 1 y) = y := subst_lift0 0 _ y
                    have hkz : subst 1 (lift 0 x) (subst 2 (lift 0 (lift0 1 y)) (lift 0 (lift0 2 z))) = lift 0 z := by
                      rw [← lift_sub_lo (lift0 2 z) (lift0 1 y) (Nat.zero_le 1),
                        ← lift_sub_lo _ x (Nat.zero_le 0), subst_lift0 1 _ z, subst_lift0 0 _ z]; rfl
                    rw [hz, hy, hkz] at s; exact s
                }
                have hno : NoStops u := by
                  rw [← hsp]; unfold checkFCShape at hshape
                  cases isLeft with
                  | true =>
                    simp only [ite_true] at hshape
                    cases args with
                    | nil => simp at hshape
                    | cons a rest =>
                      cases rest with
                      | nil => simp at hshape
                      | cons b rest' =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hshape
                        obtain ⟨rfl, rfl⟩ := hshape
                        exact (HeadForce.applyArgs _ rest').noStops
                          (((left_entry L).trans (right_entry L)).noStops (noStops_FZ0 L))
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at hshape
                    cases args with
                    | nil => simp at hshape
                    | cons a rest =>
                      cases a with
                      | app a1 a2 =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hshape
                        obtain ⟨rfl, rfl⟩ := hshape
                        exact (HeadForce.applyArgs _ rest).noStops
                          ((right_entry L).noStops (noStops_FZ0 L))
                      | _ => simp at hshape
                exact ((HeadForce.of_steps (walkHead_steps hcut)).noStops hno).noNormalForm
              · cases h
    · cases h

end FC

end Limb.Theory.WordMachines
