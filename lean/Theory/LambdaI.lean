import Recurrence
import Height

/-!
Church-Klop Lambda-I Strong Normalization Theorem and Non-Erasing Under-Lambda Divergence.

In the lambda-I fragment (every lambda abstraction uses its bound variable at least once),
beta-reduction preserves lambda-I and never erases free variable occurrences.
Consequently, any lambda-I term with a beta-normal form is constructively strongly normalizing
(`SN`), so an infinite beta reduction anywhere inside an arbitrary subterm (including under
lambdas or inside unforced arguments) refutes `HasNormalForm` of the whole term.
-/
namespace Limb.Theory.LambdaI
open Limb.Trap Limb.Trap.Term

/-- Decidable check that every lambda binder in `t` occurs at least once in its body. -/
def isLambdaI : Term → Bool
  | var _ => true
  | lam b => decide (0 < Limb.Height.uses 0 b) && isLambdaI b
  | app f a => isLambdaI f && isLambdaI a

theorem isLambdaI_lift (t : Term) (k : Nat) : isLambdaI (lift k t) = isLambdaI t := by
  induction t generalizing k with
  | var _ => rfl
  | lam b ih =>
    simp only [lift, isLambdaI, ih (k + 1)]
    rw [Limb.Height.uses_lift_lo b (Nat.zero_le (k + 1))]
    simp
  | app f a il ir =>
    simp only [lift, isLambdaI, il k, ir k]

theorem isLambdaI_subst (ht : isLambdaI t = true) (hu : isLambdaI u = true) (k : Nat) :
    isLambdaI (subst k u t) = true := by
  induction t generalizing k u with
  | var i =>
    simp only [subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | lam b ih =>
    simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [subst, isLambdaI, Bool.and_eq_true, decide_eq_true_eq]
    have hz : Limb.Height.uses 0 (lift 0 u) = 0 := by
      rw [Limb.Height.uses_lift_lo u (Nat.zero_le 0)]; rfl
    refine ⟨?_, ih ht.2 (by rwa [isLambdaI_lift]) (k + 1)⟩
    rw [Limb.Height.uses_sub_lo b (lift 0 u) (Nat.zero_lt_succ k) hz]
    exact ht.1
  | app f a il ir =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    simp only [subst, isLambdaI, Bool.and_eq_true]
    exact ⟨il ht.1 hu k, ir ht.2 hu k⟩

theorem uses_beta_pos (ht : isLambdaI t = true) (p : Beta t u) (i : Nat)
    (hpos : 0 < Limb.Height.uses i t) : 0 < Limb.Height.uses i u := by
  induction p generalizing i with
  | @root b a =>
    simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [Limb.Height.uses] at hpos
    rw [Limb.Height.uses_sub_hi b a (Nat.zero_le i)]
    by_cases hb : 0 < Limb.Height.uses (i + 1) b
    · omega
    · have ha : 0 < Limb.Height.uses i a := by omega
      have hmul : 0 < Limb.Height.uses 0 b * Limb.Height.uses i a :=
        Nat.mul_pos ht.1.1 ha
      omega
  | body _ ih =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    exact ih ht.2 (i + 1) hpos
  | @left f _ _ _ ih =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    simp only [Limb.Height.uses] at hpos ⊢
    by_cases hf : 0 < Limb.Height.uses i f
    · have := ih ht.1 i hf; omega
    · omega
  | @right a _ _ _ ih =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    simp only [Limb.Height.uses] at hpos ⊢
    by_cases ha : 0 < Limb.Height.uses i a
    · have := ih ht.2 i ha; omega
    · omega

theorem isLambdaI_beta (ht : isLambdaI t = true) (p : Beta t u) : isLambdaI u = true := by
  induction p with
  | root =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    exact isLambdaI_subst ht.1.2 ht.2 0
  | body q ih =>
    simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    exact ⟨uses_beta_pos ht.2 q 0 ht.1, ih ht.2⟩
  | left _ ih =>
    simp only [isLambdaI, Bool.and_eq_true] at ht ⊢
    exact ⟨ih ht.1, ht.2⟩
  | right _ ih =>
    simp only [isLambdaI, Bool.and_eq_true] at ht ⊢
    exact ⟨ht.1, ih ht.2⟩

theorem isLambdaI_steps (ht : isLambdaI t = true) (p : Steps t u) : isLambdaI u = true := by
  induction p with
  | refl => exact ht
  | next s _ ih => exact ih (isLambdaI_beta ht s)

/-- Non-empty transitive closure of single-step beta reduction (`→⁺`). -/
inductive Plus : Term → Term → Prop where
  | single : Beta t u → Plus t u
  | step : Beta t u → Plus u v → Plus t v

theorem Plus.steps (p : Plus t u) : Steps t u := by
  induction p with
  | single b => exact .next b .refl
  | step b _ ih => exact .next b ih

theorem Plus.trans (p : Plus t u) (q : Plus u v) : Plus t v := by
  induction p with
  | single b => exact .step b q
  | step b _ ih => exact .step b (ih q)

theorem beta_steps_plus (b : Beta t u) (q : Steps u v) : Plus t v := by
  induction q generalizing t with
  | refl => exact .single b
  | next s _ ih => exact .step b (ih s)

theorem Plus.trans_steps (p : Plus t u) (q : Steps u v) : Plus t v := by
  induction p generalizing v with
  | single b => exact beta_steps_plus b q
  | step b _ ih => exact .step b (ih q)

theorem steps_trans_plus (p : Steps t u) (q : Plus u v) : Plus t v := by
  induction p with
  | refl => exact q
  | next b _ ih => exact .step b (ih q)

theorem Plus.context (p : Plus t u) (C : Term → Term)
    (h : ∀ {x y}, Beta x y → Beta (C x) (C y)) : Plus (C t) (C u) := by
  induction p with
  | single b => exact .single (h b)
  | step b _ ih => exact .step (h b) ih

theorem beta_lift (p : Beta t u) (k : Nat) : Beta (lift k t) (lift k u) := by
  induction p generalizing k with
  | root =>
    rw [lift_sub_hi _ _ (Nat.zero_le k)]
    exact .root
  | body _ ih => exact .body (ih (k + 1))
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)

theorem steps_lift (p : Steps t u) (k : Nat) : Steps (lift k t) (lift k u) := by
  induction p with
  | refl => exact .refl
  | next b _ ih => exact .next (beta_lift b k) ih

theorem Plus.lift (p : Plus t u) (k : Nat) : Plus (Limb.Trap.lift k t) (Limb.Trap.lift k u) := by
  induction p with
  | single b => exact .single (beta_lift b k)
  | step b _ ih => exact .step (beta_lift b k) ih

theorem beta_subst_body (p : Beta t u) (k : Nat) (a : Term) :
    Beta (subst k a t) (subst k a u) := by
  induction p generalizing k a with
  | root =>
    rw [sub_sub _ _ _ (Nat.zero_le k)]
    exact .root
  | body _ ih => exact .body (ih (k + 1) (lift 0 a))
  | left _ ih => exact .left (ih k a)
  | right _ ih => exact .right (ih k a)

theorem steps_subst_body (p : Steps t u) (k : Nat) (a : Term) :
    Steps (subst k a t) (subst k a u) := by
  induction p with
  | refl => exact .refl
  | next b _ ih => exact .next (beta_subst_body b k a) ih

theorem Plus.subst_body (p : Plus t u) (k : Nat) (a : Term) :
    Plus (subst k a t) (subst k a u) := by
  induction p with
  | single b => exact .single (beta_subst_body b k a)
  | step b _ ih => exact .step (beta_subst_body b k a) ih

theorem steps_subst_arg (p : Steps a b) (k : Nat) (t : Term) :
    Steps (subst k a t) (subst k b t) := by
  induction t generalizing k a b with
  | var i =>
    simp only [subst]
    split
    · exact .refl
    · split
      · exact p
      · exact .refl
  | lam body ih =>
    exact (ih (steps_lift p 0) (k + 1)).context lam Beta.body
  | app f arg il ir =>
    exact ((il p k).context (fun x => app x _) Beta.left).trans
      ((ir p k).context (app _) Beta.right)

theorem Plus.subst_arg (p : Beta a b) (k : Nat) (t : Term)
    (hpos : 0 < Limb.Height.uses k t) : Plus (subst k a t) (subst k b t) := by
  induction t generalizing k a b with
  | var i =>
    simp only [Limb.Height.uses] at hpos
    have hik : k = i := by split at hpos <;> omega
    subst hik
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact .single p
  | lam body ih =>
    exact (ih (beta_lift p 0) (k + 1) hpos).context lam Beta.body
  | app f arg il ir =>
    simp only [Limb.Height.uses] at hpos
    by_cases hf : 0 < Limb.Height.uses k f
    · exact ((il p k hf).context (fun x => app x _) Beta.left).trans_steps
        ((steps_subst_arg (.next p .refl) k arg).context (app _) Beta.right)
    · have ha : 0 < Limb.Height.uses k arg := by omega
      exact steps_trans_plus
        ((steps_subst_arg (.next p .refl) k f).context (fun x => app x _) Beta.left)
        ((ir p k ha).context (app _) Beta.right)

/-- Constructive strong normalization: every beta-reduction sequence terminates. -/
def SN (t : Term) : Prop := Acc (fun y x => Beta x y) t

/-- Strong normalization with respect to non-empty beta sequences (`Plus`). -/
def SNPlus (t : Term) : Prop := Acc (fun y x => Plus x y) t

theorem SN.step (h : SN t) (p : Beta t u) : SN u := Acc.inv h p

theorem SN.steps (h : SN t) (p : Steps t u) : SN u := by
  induction p with
  | refl => exact h
  | next b _ ih => exact ih (h.step b)

theorem SN.toPlus (h : SN t) : SNPlus t := by
  induction h with
  | intro x _ ih =>
    refine Acc.intro x fun y p => ?_
    cases p with
    | single b => exact ih y b
    | step b q => exact Acc.inv (ih _ b) q

theorem SNPlus.toSN (h : SNPlus t) : SN t := by
  induction h with
  | intro x _ ih => exact Acc.intro x fun y b => ih y (.single b)

/-- Left-associated application of `f` to a list of arguments. -/
def applyArgs (f : Term) : List Term → Term
  | [] => f
  | a :: as => applyArgs (app f a) as

/-- Single beta step inside exactly one element of an argument list. -/
inductive OneBeta : List Term → List Term → Prop where
  | head : Beta a a' → OneBeta (a :: as) (a' :: as)
  | tail : OneBeta as as' → OneBeta (a :: as) (a :: as')

theorem beta_applyArgs_left (p : Beta f f') (args : List Term) :
    Beta (applyArgs f args) (applyArgs f' args) := by
  induction args generalizing f f' with
  | nil => exact p
  | cons a as ih => exact ih (.left p)

theorem Plus.applyArgs_left (p : Plus f f') (args : List Term) :
    Plus (applyArgs f args) (applyArgs f' args) :=
  p.context (fun x => applyArgs x args) (fun b => beta_applyArgs_left b args)

theorem beta_applyArgs_args (p : OneBeta args args') (f : Term) :
    Beta (applyArgs f args) (applyArgs f args') := by
  induction p generalizing f with
  | head b => exact beta_applyArgs_left (.right b) _
  | tail _ ih => exact ih (app f _)

theorem beta_applyArgs_app (f0 a0 : Term) (args : List Term)
    (hv : Beta (applyArgs (app f0 a0) args) v) :
    (∃ g, Beta (app f0 a0) g ∧ v = applyArgs g args) ∨
    (∃ args', OneBeta args args' ∧ v = applyArgs (app f0 a0) args') := by
  induction args generalizing f0 a0 v with
  | nil => exact .inl ⟨v, hv, rfl⟩
  | cons x xs ih =>
    rcases ih (app f0 a0) x hv with ⟨g, hg, rfl⟩ | ⟨xs', hxs, rfl⟩
    · cases hg with
      | left hfa => exact .inl ⟨_, hfa, rfl⟩
      | right hx => exact .inr ⟨_, .head hx, rfl⟩
    · exact .inr ⟨_, .tail hxs, rfl⟩

theorem head_decompose (h : Limb.Height.Head t u) :
    ∃ b a args, t = applyArgs (app (lam b) a) args ∧ u = applyArgs (subst 0 a b) args := by
  induction h with
  | @root b a => exact ⟨b, a, [], rfl, rfl⟩
  | @left f g a _ ih =>
    obtain ⟨b, arg, args, rfl, rfl⟩ := ih
    have h1 : ∀ x (xs : List Term), app (applyArgs x xs) a = applyArgs x (xs ++ [a]) := by
      intro x xs
      induction xs generalizing x with
      | nil => rfl
      | cons y ys ihy => exact ihy (app x y)
    exact ⟨b, arg, args ++ [a], h1 _ _, h1 _ _⟩

theorem isLambdaI_applyArgs_head {f : Term} {args : List Term}
    (h : isLambdaI (applyArgs f args) = true) : isLambdaI f = true := by
  induction args generalizing f with
  | nil => exact h
  | cons a as ih =>
    have := ih h
    simp only [isLambdaI, Bool.and_eq_true] at this
    exact this.1

theorem sn_head_expand_aux (hu : SNPlus u) :
    ∀ b a args, u = applyArgs (subst 0 a b) args →
      isLambdaI b = true → 0 < Limb.Height.uses 0 b →
      SN (applyArgs (app (lam b) a) args) := by
  induction hu with
  | intro u hacc ih =>
    intro b a args heq hb hpos
    refine Acc.intro _ fun v hv => ?_
    rcases beta_applyArgs_app (lam b) a args hv with ⟨g, hg, rfl⟩ | ⟨args', hargs, rfl⟩
    · cases hg with
      | root =>
        rw [← heq]
        exact SNPlus.toSN (Acc.intro u hacc)
      | left hlam =>
        cases hlam with
        | @body _ b' qb =>
          have hp : Plus u (applyArgs (subst 0 a b') args) := by
            rw [heq]
            exact .single (beta_applyArgs_left (beta_subst_body qb 0 a) args)
          exact ih _ hp b' a args rfl (isLambdaI_beta hb qb) (uses_beta_pos hb qb 0 hpos)
      | @right _ a' _ qa =>
        have hp : Plus u (applyArgs (subst 0 a' b) args) := by
          rw [heq]
          exact (Plus.subst_arg qa 0 b hpos).applyArgs_left args
        exact ih _ hp b a' args rfl hb hpos
    · have hp : Plus u (applyArgs (subst 0 a b) args') := by
        rw [heq]
        exact .single (beta_applyArgs_args hargs (subst 0 a b))
      exact ih _ hp b a args' rfl hb hpos

theorem sn_head_expand (ht : isLambdaI t = true) (h : Limb.Height.Head t u) (su : SN u) : SN t := by
  obtain ⟨b, a, args, rfl, rfl⟩ := head_decompose h
  have hhead := isLambdaI_applyArgs_head ht
  simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at hhead
  exact sn_head_expand_aux su.toPlus b a args rfl hhead.1.2 hhead.1.1

theorem sn_lam (h : SN b) : SN (lam b) := by
  induction h with
  | intro x _ ih =>
    refine Acc.intro (lam x) fun y hy => ?_
    cases hy with
    | body p => exact ih _ p

theorem heightNeutral_to_rec {t : Term} (h : Limb.Height.Neutral t) : Limb.Recurrence.Neutral t := by
  induction h with
  | ref => exact .var
  | ap _ ih => exact .ap ih

theorem sn_neutral_app (hf : SN f) :
    ∀ a, Limb.Recurrence.Neutral f → SN a → SN (app f a) := by
  induction hf with
  | intro f _ ihf =>
    intro a hneu ha
    induction ha with
    | intro a hacc_a iha =>
      refine Acc.intro (app f a) fun y hy => ?_
      cases hy with
      | root => cases hneu
      | left p => exact ihf _ p a (hneu.preserve p) (Acc.intro a hacc_a)
      | right p => exact iha _ p

theorem lambdaI_sn_aux (m : Nat) :
    ∀ t v n, Limb.Recurrence.size v ≤ m → isLambdaI t = true →
      Steps t v → Normal v → Limb.Height.Stops t n → SN t := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro t v n hle ht st nf hs
    induction hs generalizing v with
    | @lam b =>
      obtain ⟨vb, rfl, stb⟩ := Limb.Recurrence.splitLam st rfl
      have nfb : Normal vb := by rintro ⟨_, p⟩; exact nf ⟨_, .body p⟩
      obtain ⟨mb, hsb⟩ := Limb.Height.standard ⟨vb, stb, nfb⟩
      simp only [isLambdaI, Bool.and_eq_true] at ht
      simp only [Limb.Recurrence.size] at hle
      exact sn_lam (ihm (Limb.Recurrence.size vb) (by omega) b vb mb (Nat.le_refl _) ht.2 stb nfb hsb)
    | @neu t hneu =>
      cases hneu with
      | ref => exact Acc.intro _ fun _ p => by cases p
      | @ap f a hnf =>
        have hrn := heightNeutral_to_rec hnf
        obtain ⟨vf, va, rfl, stf, sta⟩ := Limb.Recurrence.splitApp st rfl hrn
        have nff : Normal vf := by rintro ⟨_, p⟩; exact nf ⟨_, .left p⟩
        have nfa : Normal va := by rintro ⟨_, p⟩; exact nf ⟨_, .right p⟩
        obtain ⟨mf, hsf⟩ := Limb.Height.standard ⟨vf, stf, nff⟩
        obtain ⟨ma, hsa⟩ := Limb.Height.standard ⟨va, sta, nfa⟩
        simp only [isLambdaI, Bool.and_eq_true] at ht
        simp only [Limb.Recurrence.size] at hle
        have snf := ihm (Limb.Recurrence.size vf) (by omega) f vf mf (Nat.le_refl _) ht.1 stf nff hsf
        have sna := ihm (Limb.Recurrence.size va) (by omega) a va ma (Nat.le_refl _) ht.2 sta nfa hsa
        exact sn_neutral_app snf a hrn sna
    | @step t u _ h _ ihs =>
      obtain ⟨w, r, z⟩ := confluence (.next h.beta .refl) st
      obtain rfl := Limb.Recurrence.same z nf
      exact sn_head_expand ht h (ihs v hle (isLambdaI_beta ht h.beta) r nf)

/-- Church-Klop Lambda-I Strong Normalization Theorem:
every lambda-I term with a beta-normal form is strongly normalizing. -/
theorem lambdaI_sn (ht : isLambdaI t = true) (hnf : HasNormalForm t) : SN t := by
  obtain ⟨v, st, nf⟩ := hnf
  obtain ⟨n, hs⟩ := Limb.Height.standard ⟨v, st, nf⟩
  exact lambdaI_sn_aux (Limb.Recurrence.size v) t v n (Nat.le_refl _) ht st nf hs

/-- Arbitrary subterm relation (permits descending under lambdas and into either app child). -/
inductive Subterm : Term → Term → Prop where
  | here : Subterm t t
  | body : Subterm s b → Subterm s (lam b)
  | left : Subterm s f → Subterm s (app f a)
  | right : Subterm s a → Subterm s (app f a)

theorem Subterm.trans (p : Subterm a b) (q : Subterm b c) : Subterm a c := by
  induction q with
  | here => exact p
  | body _ ih => exact .body ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Subterm.beta_lift (sub : Subterm s t) (p : Beta s s') :
    ∃ t', Beta t t' ∧ Subterm s' t' := by
  induction sub with
  | here => exact ⟨s', p, .here⟩
  | body _ ih =>
    obtain ⟨b', hb, hs⟩ := ih
    exact ⟨lam b', .body hb, .body hs⟩
  | left _ ih =>
    obtain ⟨f', hf, hs⟩ := ih
    exact ⟨app f' _, .left hf, .left hs⟩
  | right _ ih =>
    obtain ⟨a', ha, hs⟩ := ih
    exact ⟨app _ a', .right ha, .right hs⟩

theorem Subterm.plus_lift (sub : Subterm s t) (p : Plus s s') :
    ∃ t', Plus t t' ∧ Subterm s' t' := by
  induction p generalizing t with
  | single b =>
    obtain ⟨t', hb, hs⟩ := sub.beta_lift b
    exact ⟨t', .single hb, hs⟩
  | step b _ ih =>
    obtain ⟨t1, hb, hs1⟩ := sub.beta_lift b
    obtain ⟨t2, hp, hs2⟩ := ih hs1
    exact ⟨t2, .step hb hp, hs2⟩

theorem Subterm.steps_lift (sub : Subterm s t) (p : Steps s s') :
    ∃ t', Steps t t' ∧ Subterm s' t' := by
  induction p generalizing t with
  | refl => exact ⟨t, .refl, sub⟩
  | next b _ ih =>
    obtain ⟨t1, hb, hs1⟩ := sub.beta_lift b
    obtain ⟨t2, hs, hs2⟩ := ih hs1
    exact ⟨t2, .next hb hs, hs2⟩

theorem SN.subterm (h : SN t) (sub : Subterm s t) : SN s := by
  have aux : ∀ t, SN t → ∀ s, Subterm s t → SN s := by
    intro t ht
    induction ht with
    | intro x _ ih =>
      intro s hs
      refine Acc.intro s fun s' p => ?_
      obtain ⟨x', hx, hs'⟩ := hs.beta_lift p
      exact ih x' hx s' hs'
  exact aux t h s sub

/-- Decidable subterm selector along a `Limb.Verify.Path` (`false` = body/left, `true` = right). -/
def selectSub (t : Term) (p : Limb.Verify.Path) : Option {s : Term // Subterm s t} :=
  match p, t with
  | [], t => some ⟨t, .here⟩
  | false :: q, lam b => do
    let ⟨s, h⟩ ← selectSub b q
    return ⟨s, .body h⟩
  | false :: q, app f _ => do
    let ⟨s, h⟩ ← selectSub f q
    return ⟨s, .left h⟩
  | true :: q, app _ a => do
    let ⟨s, h⟩ ← selectSub a q
    return ⟨s, .right h⟩
  | _, _ => none

/-- Application-only subterm relation (does not cross lambda binders, so substitution commutes). -/
inductive SubtermApp : Term → Term → Prop where
  | here : SubtermApp t t
  | left : SubtermApp s f → SubtermApp s (app f a)
  | right : SubtermApp s a → SubtermApp s (app f a)

theorem SubtermApp.toSubterm (h : SubtermApp s t) : Subterm s t := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem SubtermApp.subst (h : SubtermApp s t) (k : Nat) (u : Term) :
    SubtermApp (Limb.Trap.subst k u s) (Limb.Trap.subst k u t) := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

def selectSubApp (t : Term) (p : Limb.Verify.Path) : Option {s : Term // SubtermApp s t} :=
  match p, t with
  | [], t => some ⟨t, .here⟩
  | false :: q, app f _ => do
    let ⟨s, h⟩ ← selectSubApp f q
    return ⟨s, .left h⟩
  | true :: q, app _ a => do
    let ⟨s, h⟩ ← selectSubApp a q
    return ⟨s, .right h⟩
  | _, _ => none

/-- Non-empty verified path walk producing a `Plus` derivation. -/
def walkPlus (t : Term) : List Limb.Verify.Path → Option {u : Term // Plus t u}
  | [] => none
  | p :: ps => do
    let ⟨v, h⟩ ← Limb.Verify.contract t p
    let ⟨u, s⟩ ← Limb.Verify.walk v ps
    return ⟨u, (Plus.single h).trans_steps s⟩

theorem lambdaI_subterm_div (ht : isLambdaI t = true) (sub : Subterm s t) (bad : ¬ SN s) :
    ¬ HasNormalForm t :=
  fun hnf => bad ((lambdaI_sn ht hnf).subterm sub)

theorem lambdaI_subterm_wrap_div (ht : isLambdaI t = true) (p : Steps t u)
    (sub : Subterm s u) (bad : ¬ SN s) : ¬ HasNormalForm t :=
  backwards p (lambdaI_subterm_div (isLambdaI_steps ht p) sub bad)

theorem SN.no_chain {α : Type} (P : α → Term)
    (step : ∀ a, ∃ b u, Plus (P a) u ∧ Subterm (P b) u) (a : α) : ¬ SN (P a) := by
  intro hsn
  have aux : ∀ t, SNPlus t → ∀ x, Subterm (P x) t → False := by
    intro t h
    induction h with
    | intro t _ ih =>
      intro x sub
      obtain ⟨y, u, hp, hsu⟩ := step x
      obtain ⟨t', hpt, hst'⟩ := sub.plus_lift hp
      exact ih t' hpt y (hsu.trans hst')
  exact aux (P a) hsn.toPlus a .here

theorem lambdaI_no_chain {α : Type} (ht : isLambdaI t = true) (p : Steps t u)
    (P : α → Term) (a : α) (sub : Subterm (P a) u)
    (step : ∀ x, ∃ y v, Plus (P x) v ∧ Subterm (P y) v) : ¬ HasNormalForm t :=
  lambdaI_subterm_wrap_div ht p sub (SN.no_chain P step a)

end Limb.Theory.LambdaI
