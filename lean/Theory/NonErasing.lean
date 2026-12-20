import Theory.LambdaI
import Verify
import Theory.Schemes

/-!
Non-erasing under-lambda divergence verifiers backed by `Limb.Theory.LambdaI.lambdaI_no_chain`.

Every certificate checks `isLambdaI t = true` on the whole input term, walks a witnessed beta
prefix, selects an arbitrary subterm (no `Needs` / rigidity requirement), and discharges one of:
- `R` (`SubRec`): direct arbitrary-subterm recurrence `s →⁺ v ⊇sub s`.
- `S` (`SubScheme`): multi-phase parametric subterm recurrence `P[w] →⁺ v ⊇sub Q[b[w]]`.
- `W` (`ActionChain`): witnessed actions `D, S₁, ..., Sₙ` (`n ≥ 1`) with `S y z →⁺ ⊇sub z (y z)`.
- `C` (`CompGrammar`): witnessed closed `B, F, K` and 3-class `(U, V, P)` composition grammar.
- `T` (`TurnStack`): witnessed closed `H, F` with odd `m ≥ 1` and turn stack `Tₙ Tₙ₊₁`.
-/
namespace Limb.Theory.NonErasing
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.LambdaI
open Limb.Theory.Schemes (inScope stable composeSub parseTerm parseSteps readLid)

-- ============================================================================
-- Common substitution, context, and closed-term helpers
-- ============================================================================

theorem subst_closed (h : inScope 0 t = true) (k : Nat) (w : Term) : subst k w t = t :=
  stable h (Nat.zero_le k) w

theorem steps_app_left (p : Steps f f') (a : Term) : Steps (app f a) (app f' a) :=
  p.context (fun x => app x a) Beta.left

theorem steps_app_right (f : Term) (p : Steps a a') : Steps (app f a) (app f a') :=
  p.context (app f) Beta.right

theorem plus_app_left (p : Plus f f') (a : Term) : Plus (app f a) (app f' a) :=
  p.context (fun x => app x a) Beta.left

theorem inst3_steps (p : Steps t u) (a b c : Term) :
    Steps (subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) t)))
          (subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) u))) :=
  steps_subst_body (steps_subst_body (steps_subst_body p 0 (lift 0 (lift 0 c))) 0 (lift 0 b)) 0 a

theorem inst3_var2 (a b c : Term) :
    subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) (var 2))) = a := by simp [subst]

theorem inst3_var1 (a b c : Term) :
    subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) (var 1))) = b := by simp [subst, sub_lift]

theorem inst3_var0 (a b c : Term) :
    subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) (var 0))) = c := by simp [subst, sub_lift]

theorem inst3_app (a b c f x : Term) :
    subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) (app f x))) =
    app (subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) f)))
        (subst 0 a (subst 0 (lift 0 b) (subst 0 (lift 0 (lift 0 c)) x))) := rfl

theorem list_split_last {α : Type} : ∀ (xs : List α), xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨ys, z, hz⟩ := list_split_last (y :: rest) (List.cons_ne_nil _ _)
    exact ⟨x :: ys, z, by rw [hz]; rfl⟩

-- ============================================================================
-- 1. `R` (`SubRec`): direct arbitrary-subterm recurrence `s →⁺ v ⊇sub s`
-- ============================================================================

def verifySubRec (t : Term) (pre : List Path) (site : Path)
    (loopSteps : List Path) (retSite : Path) : Option (PLift (¬ HasNormalForm t)) := do
  if ht : isLambdaI t = true then
    let ⟨u, hp⟩ ← walk t pre
    let ⟨s, hsub⟩ ← selectSub u site
    let ⟨v, hplus⟩ ← walkPlus s loopSteps
    let ⟨s', hsub'⟩ ← selectSub v retSite
    match same s' s with
    | .isTrue heq =>
      return ⟨lambdaI_no_chain ht hp (fun (_ : Unit) => s) () hsub
        (fun _ => ⟨(), v, hplus, heq ▸ hsub'⟩)⟩
    | .isFalse _ => none
  else none

-- ============================================================================
-- 2. `S` (`SubScheme`): multi-phase parametric subterm recurrence
-- ============================================================================

structure SubFocus (d : Nat) (t : Term) where
  node : Term
  depth : Nat
  sub : ∀ w, ∃ z, Subterm (subst depth z node) (subst d w t)

def subWithDepth (d : Nat) (t : Term) (p : Path) : Option (SubFocus d t) :=
  match p, t with
  | [], t => some ⟨t, d, fun w => ⟨w, .here⟩⟩
  | false :: q, lam b => do
    let h ← subWithDepth (d + 1) b q
    return ⟨h.node, h.depth, fun w => by obtain ⟨z, hz⟩ := h.sub (lift 0 w); exact ⟨z, .body hz⟩⟩
  | false :: q, app f _ => do
    let h ← subWithDepth d f q
    return ⟨h.node, h.depth, fun w => by obtain ⟨z, hz⟩ := h.sub w; exact ⟨z, .left hz⟩⟩
  | true :: q, app _ a => do
    let h ← subWithDepth d a q
    return ⟨h.node, h.depth, fun w => by obtain ⟨z, hz⟩ := h.sub w; exact ⟨z, .right hz⟩⟩
  | _, _ => none

def SubReach (strict : Bool) (P Q : Term) : Prop :=
  ∀ w, ∃ w' v, (if strict then Plus (subst 0 w P) v else Steps (subst 0 w P) v) ∧
    Subterm (subst 0 w' Q) v

theorem SubReach.trans_right {P Q R : Term}
    (p : SubReach true P Q) (q : SubReach s Q R) : SubReach true P R := by
  intro w; obtain ⟨w1, v1, hp1, hsub1⟩ := p w; obtain ⟨w2, v2, hq2, hsub2⟩ := q w1
  cases s with
  | true => obtain ⟨v3, hp3, hsub3⟩ := hsub1.plus_lift hq2; exact ⟨w2, v3, hp1.trans hp3, hsub2.trans hsub3⟩
  | false => obtain ⟨v3, hs3, hsub3⟩ := hsub1.steps_lift hq2; exact ⟨w2, v3, hp1.trans_steps hs3, hsub2.trans hsub3⟩

structure SubPhase where
  pattern : Term
  steps : List Path
  retSite : Path
  nextArg : Term

def checkSubPhase : (strict : Bool) → (ph : SubPhase) → (Q : Term) →
    Option (PLift (SubReach strict ph.pattern Q))
  | true, ph, Q => do
    if scope : inScope 1 Q = true then
      let ⟨v, hp⟩ ← walkPlus ph.pattern ph.steps
      let sf ← subWithDepth 0 v ph.retSite
      match same sf.node (subst 0 ph.nextArg Q) with
      | .isTrue heq =>
        return ⟨fun w => by
          obtain ⟨z, hz⟩ := sf.sub w; rw [heq, composeSub scope] at hz
          exact ⟨subst sf.depth z ph.nextArg, subst 0 w v, hp.subst_body 0 w, hz⟩⟩
      | .isFalse _ => none
    else none
  | false, ph, Q => do
    if scope : inScope 1 Q = true then
      let ⟨v, hs⟩ ← walk ph.pattern ph.steps
      let sf ← subWithDepth 0 v ph.retSite
      match same sf.node (subst 0 ph.nextArg Q) with
      | .isTrue heq =>
        return ⟨fun w => by
          obtain ⟨z, hz⟩ := sf.sub w; rw [heq, composeSub scope] at hz
          exact ⟨subst sf.depth z ph.nextArg, subst 0 w v, steps_subst_body hs 0 w, hz⟩⟩
      | .isFalse _ => none
    else none

def checkSubChain (ph : SubPhase) (target : Term) :
    List SubPhase → Option (PLift (SubReach true ph.pattern target))
  | [] => checkSubPhase true ph target
  | next :: rest => do
    let p ← checkSubPhase true ph next.pattern
    let q ← checkSubChainAux next target rest
    return ⟨p.down.trans_right q.down⟩
where
  checkSubChainAux (ph : SubPhase) (target : Term) :
      List SubPhase → Option (PLift (SubReach false ph.pattern target))
    | [] => checkSubPhase false ph target
    | next :: rest => do
      let p ← checkSubPhase false ph next.pattern
      let q ← checkSubChainAux next target rest
      return ⟨fun w => by
        obtain ⟨w1, v1, hs1, hsub1⟩ := p.down w; obtain ⟨w2, v2, hs2, hsub2⟩ := q.down w1
        obtain ⟨v3, hs3, hsub3⟩ := hsub1.steps_lift hs2
        exact ⟨w2, v3, hs1.trans hs3, hsub2.trans hsub3⟩⟩

def verifySubScheme (t : Term) (pre : List Path) (site : Path) (arg : Term)
    (m : SubPhase) (rest : List SubPhase) : Option (PLift (¬ HasNormalForm t)) := do
  if ht : isLambdaI t = true then
    let ⟨u, hp⟩ ← walk t pre
    let ⟨s, hsub⟩ ← selectSub u site
    match same s (subst 0 arg m.pattern) with
    | .isTrue heq =>
      let cycle ← checkSubChain m m.pattern rest
      return ⟨lambdaI_no_chain ht hp (fun w => subst 0 w m.pattern) arg (heq ▸ hsub) cycle.down⟩
    | .isFalse _ => none
  else none

-- ============================================================================
-- 3. `W` (`ActionChain`): witnessed actions `D, S₁, ..., Sₙ` (`n ≥ 1`)
-- ============================================================================

def IsAction (S : Term) : Prop :=
  ∀ y z : Term, ∃ u, Plus (app (app S y) z) u ∧ Subterm (app z (app y z)) u

def checkAction (S : Term) (steps : List Path) (retPath : Path) : Option (PLift (IsAction S)) := do
  let probe := app (app (lift 0 (lift 0 S)) (var 1)) (var 0)
  let ⟨u, hp⟩ ← walkPlus probe steps
  let ⟨sub, hsub⟩ ← selectSubApp u retPath
  match same sub (app (var 0) (app (var 1) (var 0))) with
  | .isTrue heq =>
    return ⟨fun y z => by
      have hp' := (hp.subst_body 0 (lift 0 z)).subst_body 0 y
      have hsub' := (hsub.subst 0 (lift 0 z)).subst 0 y
      rw [heq] at hsub'; simp [subst, sub_lift, probe] at hp' hsub'
      exact ⟨_, hp', hsub'.toSubterm⟩⟩
  | .isFalse _ => none

def wrapChain (D : Term) : List Term → Term
  | [] => D
  | S :: Ss => app S (wrapChain D Ss)

theorem actionChain_step (D : Term) (S : Term) (Ss : List Term)
    (hS : IsAction S) (hSs : ∀ x ∈ Ss, IsAction x) (z : Term) :
    ∃ u, Plus (app (wrapChain D (S :: Ss)) z) u ∧ Subterm (app z (app D z)) u := by
  induction Ss generalizing S with
  | nil => exact hS D z
  | cons S' rest ih =>
    obtain ⟨u1, hp1, hsub1⟩ := hS (wrapChain D (S' :: rest)) z
    have hsubY : Subterm (app (wrapChain D (S' :: rest)) z) u1 := (Subterm.right .here).trans hsub1
    obtain ⟨u2, hp2, hsub2⟩ := ih S' (hSs S' (List.mem_cons_self ..))
      (fun x hx => hSs x (List.mem_cons_of_mem S' hx))
    obtain ⟨u3, hp3, hsub3⟩ := hsubY.plus_lift hp2
    exact ⟨u3, hp1.trans hp3, hsub2.trans hsub3⟩

def peelActions : Nat → Term → Term → Option (List Term)
  | 0, y, d => match same y d with | .isTrue _ => some [] | .isFalse _ => none
  | n + 1, app s rest, d => do return s :: (← peelActions n rest d)
  | _ + 1, _, _ => none

theorem peelActions_eq (n : Nat) (y d : Term) (ss : List Term)
    (h : peelActions n y d = some ss) : y = wrapChain d ss ∧ ss.length = n := by
  induction n generalizing y ss with
  | zero =>
    simp only [peelActions] at h
    cases hsame : same y d with
    | isTrue heq => rw [hsame] at h; cases Option.some.inj h; exact ⟨heq, rfl⟩
    | isFalse _ => rw [hsame] at h; cases h
  | succ n ih =>
    cases y with
    | app s rest =>
      simp only [peelActions, Option.bind_eq_bind] at h
      cases htl : peelActions n rest d with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h; cases Option.some.inj h
        obtain ⟨hy, hlen⟩ := ih rest tl htl
        exact ⟨by simp [wrapChain, hy], by simp [hlen]⟩
    | var _ | lam _ => cases h

def checkActionList : (ts : List Term) → List (List Path × Path) →
    Option (PLift (∀ S ∈ ts, IsAction S))
  | [], [] => some ⟨fun _ h => by cases h⟩
  | t :: ts, (st, rp) :: ws => do
    let ht ← checkAction t st rp; let hts ← checkActionList ts ws
    return ⟨fun x hx => by cases hx with | head => exact ht.down | tail _ hm => exact hts.down x hm⟩
  | _, _ => none

def verifyActionChain (t : Term) (pre : List Path) (site : Path) (layers : Nat)
    (dSteps : List Path) (dRet : Path) (wits : List (List Path × Path)) :
    Option (PLift (¬ HasNormalForm t)) := do
  if ht : isLambdaI t = true then
    let ⟨u, hp⟩ ← walk t pre
    let ⟨s, hsub⟩ ← selectSub u site
    match layers, hs : s with
    | n + 1, app y (app d y') =>
      match same y y' with
      | .isFalse _ => none
      | .isTrue hyy' =>
        match hpeel : peelActions (n + 1) y d with
        | none => none
        | some ss =>
          let hD ← checkAction d dSteps dRet
          let hSs ← checkActionList ss wits
          have ⟨hyeq, hlen⟩ := peelActions_eq (n + 1) y d ss hpeel
          have hne : ss ≠ [] := fun h => by rw [h] at hlen; cases hlen
          let P : {xs : List Term // xs ≠ [] ∧ ∀ x ∈ xs, IsAction x} → Term :=
            fun st => app (wrapChain d st.val) (app d (wrapChain d st.val))
          have hinit : P ⟨ss, hne, hSs.down⟩ = s := by rw [hs]; simp only [P, ← hyeq, ← hyy']
          return ⟨lambdaI_no_chain ht hp P ⟨ss, hne, hSs.down⟩ (hinit.symm ▸ hsub) fun st => by
            rcases st with ⟨xs, hxs_ne, hxs_ok⟩
            cases xs with
            | nil => exact False.elim (hxs_ne rfl)
            | cons s0 rest =>
              have hs0 : IsAction s0 := hxs_ok s0 (List.mem_cons_self ..)
              have hrest : ∀ x ∈ rest, IsAction x := fun x hx => hxs_ok x (List.mem_cons_of_mem s0 hx)
              obtain ⟨v, hpv, hsubv⟩ := actionChain_step d s0 rest hs0 hrest (app d (wrapChain d (s0 :: rest)))
              exact ⟨⟨d :: s0 :: rest, List.cons_ne_nil _ _, fun x hx => by
                cases hx with | head => exact hD.down | tail _ hm => exact hxs_ok x hm⟩, v, hpv, hsubv⟩⟩
    | _, _ => none
  else none

-- ============================================================================
-- 4. `C` (`CompGrammar`): 3-class `(U, V, P)` composition grammar
-- ============================================================================

inductive InUV (B : Term) : Bool → Term → Prop where
  | uBase : InUV B false (app (app B B) B)
  | uLift : InUV B true v → InUV B false (app B v)
  | uComp : InUV B false u1 → InUV B false u2 → InUV B false (app (app B u1) u2)
  | vLift : InUV B false u → InUV B true (app B u)
  | vComp : InUV B true v1 → InUV B true v2 → InUV B true (app (app B v1) v2)

inductive InP (B F : Term) : Term → Prop where
  | base : InP B F F
  | step : InUV B false u → InP B F p → InP B F (app (app B u) p)

def checkUV (B : Term) (isV : Bool) (t : Term) : Option (PLift (InUV B isV t)) :=
  match isV, t with
  | false, app (app b1 b2) b3 =>
    match same b1 B, same b2 B, same b3 B with
    | .isTrue h1, .isTrue h2, .isTrue h3 => some ⟨by rw [h1, h2, h3]; exact .uBase⟩
    | .isTrue h1, _, _ => do
      let hu1 ← checkUV B false b2; let hu2 ← checkUV B false b3
      return ⟨by rw [h1]; exact .uComp hu1.down hu2.down⟩
    | _, _, _ =>
      match same (app b1 b2) B with
      | .isTrue h => do let hv ← checkUV B true b3; return ⟨by rw [h]; exact .uLift hv.down⟩
      | .isFalse _ => none
  | false, app b1 v =>
    match same b1 B with
    | .isTrue h => do let hv ← checkUV B true v; return ⟨by rw [h]; exact .uLift hv.down⟩
    | .isFalse _ => none
  | true, app (app b1 v1) v2 =>
    match same b1 B with
    | .isTrue h1 => do
      let hv1 ← checkUV B true v1; let hv2 ← checkUV B true v2
      return ⟨by rw [h1]; exact .vComp hv1.down hv2.down⟩
    | .isFalse _ =>
      match same (app b1 v1) B with
      | .isTrue h => do let hu ← checkUV B false v2; return ⟨by rw [h]; exact .vLift hu.down⟩
      | .isFalse _ => none
  | true, app b1 u =>
    match same b1 B with
    | .isTrue h => do let hu ← checkUV B false u; return ⟨by rw [h]; exact .vLift hu.down⟩
    | .isFalse _ => none
  | _, _ => none

def checkP (B F : Term) (t : Term) : Option (PLift (InP B F t)) :=
  match same t F with
  | .isTrue h => some ⟨h ▸ .base⟩
  | .isFalse _ =>
    match t with
    | app (app b1 u) p =>
      match same b1 B with
      | .isTrue h1 => do
        let hu ← checkUV B false u; let hp ← checkP B F p
        return ⟨by rw [h1]; exact .step hu.down hp.down⟩
      | .isFalse _ => none
    | _ => none

theorem inU_app_inV {B : Term} (hB : ∀ a b c, Steps (app (app (app B a) b) c) (app a (app b c)))
    {isV u} (hu : InUV B isV u) (his : isV = false) :
    ∀ v, InUV B true v → ∃ v', Steps (app u v) v' ∧ InUV B true v' := by
  induction hu with
  | uBase => intro v hv; exact ⟨app B (app B v), hB B B v, .vLift (.uLift hv)⟩
  | uLift hv1 => intro v hv; exact ⟨app (app B _) v, .refl, .vComp hv1 hv⟩
  | uComp _ _ ih1 ih2 =>
    intro v hv; obtain ⟨v1, s1, hv1⟩ := ih2 rfl v hv; obtain ⟨v2, s2, hv2⟩ := ih1 rfl v1 hv1
    exact ⟨v2, (hB _ _ v).trans ((steps_app_right _ s1).trans s2), hv2⟩
  | vLift _ | vComp _ _ => cases his

theorem inV_app_inP {B F : Term} (hB : ∀ a b c, Steps (app (app (app B a) b) c) (app a (app b c)))
    {isV v} (hv : InUV B isV v) (his : isV = true) :
    ∀ p, InP B F p → ∃ p', Steps (app v p) p' ∧ InP B F p' := by
  induction hv with
  | vLift hu => intro p hp; exact ⟨app (app B _) p, .refl, .step hu hp⟩
  | vComp _ _ ih1 ih2 =>
    intro p hp; obtain ⟨p1, s1, hp1⟩ := ih2 rfl p hp; obtain ⟨p2, s2, hp2⟩ := ih1 rfl p1 hp1
    exact ⟨p2, (hB _ _ p).trans ((steps_app_right _ s1).trans s2), hp2⟩
  | uBase | uLift _ | uComp _ _ => cases his

theorem inP_app_K {B F K : Term}
    (hB : ∀ a b c, Steps (app (app (app B a) b) c) (app a (app b c)))
    (hFK : ∃ v, Steps (app F K) v ∧ InUV B true v)
    {p} (hp : InP B F p) : ∃ v, Steps (app p K) v ∧ InUV B true v := by
  induction hp with
  | base => exact hFK
  | step hu _ ih =>
    obtain ⟨v1, s1, hv1⟩ := ih; obtain ⟨v2, s2, hv2⟩ := inU_app_inV hB hu rfl v1 hv1
    exact ⟨v2, (hB _ _ K).trans ((steps_app_right _ s1).trans s2), hv2⟩

theorem inP_app_any {B F : Term}
    (hB : ∀ a b c, Steps (app (app (app B a) b) c) (app a (app b c)))
    {p} (hp : InP B F p) (z : Term) : ∃ w, Steps (app p z) w ∧ Subterm (app F z) w := by
  induction hp with
  | base => exact ⟨app F z, .refl, .here⟩
  | step _ _ ih => obtain ⟨w, sw, hsub⟩ := ih; exact ⟨app _ w, (hB _ _ z).trans (steps_app_right _ sw), .right hsub⟩

def verifyCompGrammar (t : Term) (pre : List Path) (site : Path)
    (B : Term) (bSteps : List Path) (K : Term) (fSteps : List Path) (fRet : Path)
    (fkSteps : List Path) : Option (PLift (¬ HasNormalForm t)) := do
  if ht : isLambdaI t = true then
    let ⟨u, hp⟩ ← walk t pre
    let ⟨s, hsub⟩ ← selectSub u site
    match hs_eq : s with
    | app F p =>
      if hcB : inScope 0 B = true then
        if hcF : inScope 0 F = true then
          if hcK : inScope 0 K = true then
            let ⟨bRes, hbWalk⟩ ← walk (app (app (app B (var 2)) (var 1)) (var 0)) bSteps
            match same bRes (app (var 2) (app (var 1) (var 0))) with
            | .isFalse _ => none
            | .isTrue hbEq =>
              have hB : ∀ a b c, Steps (app (app (app B a) b) c) (app a (app b c)) := fun a b c => by
                have hs := inst3_steps hbWalk a b c; rw [hbEq] at hs
                simp only [inst3_app, subst_closed hcB, inst3_var2, inst3_var1, inst3_var0] at hs; exact hs
              let ⟨fRes, hfPlus⟩ ← walkPlus (app F (var 0)) fSteps
              let ⟨fSub, hfSub⟩ ← selectSubApp fRes fRet
              match same fSub (app (var 0) (app (app (var 0) K) (var 0))) with
              | .isFalse _ => none
              | .isTrue hfEq =>
                have hF : ∀ x, ∃ v, Plus (app F x) v ∧ Subterm (app x (app (app x K) x)) v := fun x => by
                  have hpx := hfPlus.subst_body 0 x; have hsx := hfSub.subst 0 x; rw [hfEq] at hsx
                  simp only [subst, subst_closed hcF, subst_closed hcK] at hpx hsx; exact ⟨_, hpx, hsx.toSubterm⟩
                let ⟨fkRes, hfkWalk⟩ ← walk (app F K) fkSteps
                let hv0 ← checkUV B true fkRes
                let hp0 ← checkP B F p
                let P : {q : Term // InP B F q} → Term := fun st => app F st.val
                have hsubP : Subterm (P ⟨p, hp0.down⟩) u := by dsimp only [P]; rwa [← hs_eq]
                return ⟨lambdaI_no_chain ht hp P ⟨p, hp0.down⟩ hsubP fun ⟨q, hq⟩ => by
                  obtain ⟨v1, hp1, hsub1⟩ := hF q
                  obtain ⟨vK, sK, hvK⟩ := inP_app_K hB ⟨fkRes, hfkWalk, hv0.down⟩ hq
                  obtain ⟨q', sP, hq'⟩ := inV_app_inP hB hvK rfl q hq
                  have sMid : Steps (app q (app (app q K) q)) (app q q') :=
                    steps_app_right q ((steps_app_left sK q).trans sP)
                  obtain ⟨w, sW, hsubW⟩ := inP_app_any hB hq q'
                  obtain ⟨v2, s2, hsub2⟩ := hsub1.steps_lift (sMid.trans sW)
                  exact ⟨⟨q', hq'⟩, v2, hp1.trans_steps s2, hsubW.trans hsub2⟩⟩
          else none
        else none
      else none
    | _ => none
  else none

-- ============================================================================
-- 5. `T` (`TurnStack`): witnessed closed `H, F` with odd `m ≥ 1`
-- ============================================================================

def appH : Nat → Term → Term → Term
  | 0, x, _ => x
  | n + 1, x, H => app (appH n x H) H

theorem appH_add (a b : Nat) (x H : Term) : appH (a + b) x H = appH b (appH a x H) H := by
  induction b with | zero => rfl | succ b ih => rw [Nat.add_succ, appH, appH, ih]

theorem appH_succ_left (n : Nat) (x H : Term) : appH (n + 1) x H = appH n (app x H) H := by
  rw [show n + 1 = 1 + n by omega, appH_add]; rfl

theorem steps_appH (n : Nat) (p : Steps x y) (H : Term) : Steps (appH n x H) (appH n y H) := by
  induction n with | zero => exact p | succ _ ih => exact steps_app_left ih H

theorem plus_appH (n : Nat) (p : Plus x y) (H : Term) : Plus (appH n x H) (appH n y H) := by
  induction n with | zero => exact p | succ _ ih => exact plus_app_left ih H

theorem subst_appH (n k : Nat) (w x H : Term) (hcH : inScope 0 H = true) :
    subst k w (appH n x H) = appH n (subst k w x) H := by
  induction n with | zero => rfl | succ _ ih => simp only [appH, subst, ih, subst_closed hcH]

def turnT (H F : Term) : Nat → Term
  | 0 => F
  | i + 1 => app (app H (turnT H F i)) H

def appPairList (t H : Term) : List Term → Term
  | [] => t
  | y :: ys => appPairList (app (app t y) H) H ys

def appAltList (t H : Term) : List Term → Term
  | [] => t
  | y :: ys => appAltList (app (app t H) y) H ys

theorem steps_appPairList (p : Steps t u) (H : Term) (ys : List Term) :
    Steps (appPairList t H ys) (appPairList u H ys) := by
  induction ys generalizing t u with
  | nil => exact p
  | cons y _ ih => exact ih (steps_app_left (steps_app_left p y) H)

theorem plus_appPairList (p : Plus t u) (H : Term) (ys : List Term) :
    Plus (appPairList t H ys) (appPairList u H ys) := by
  induction ys generalizing t u with
  | nil => exact p
  | cons y _ ih => exact ih (plus_app_left (plus_app_left p y) H)

theorem appAltList_concat (X H : Term) (ys : List Term) (y : Term) :
    appAltList X H (ys ++ [y]) = app (appPairList (app X H) H ys) y := by
  induction ys generalizing X with
  | nil => rfl
  | cons y0 _ ih => simp only [List.cons_append, appAltList, appPairList]; exact ih (app (app X H) y0)

theorem h_absorb_HH {H : Term}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (j : Nat) (A : Term) : Steps (appH (2 * j) (app H A) H) (app H (appH (2 * j) A H)) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, appH, appH, appH, appH]
    exact (steps_app_left (steps_app_left ih H) H).trans (hH _ H H)

theorem h_absorb_pairs {H : Term}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (ys : List Term) (A : Term) : Steps (appPairList (app H A) H ys) (app H (appAltList A H ys)) := by
  induction ys generalizing A with
  | nil => exact .refl
  | cons y rest ih =>
    simp only [appPairList, appAltList]
    exact (steps_appPairList (hH A y H) H rest).trans (ih (app (app A H) y))

theorem produce_pairs {H F : Term}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (n : Nat) : ∀ i (ys : List Term), ∃ ys' : List Term, ys'.length = ys.length + i ∧
      Steps (appPairList (app (app (turnT H F i) (turnT H F (n + 2))) H) H ys)
            (appPairList (app (app F (turnT H F (n + 2))) H) H ys') := by
  intro i; induction i with
  | zero => intro ys; exact ⟨ys, rfl, .refl⟩
  | succ i ih =>
    intro ys
    let P := turnT H F (n + 2); let X := app (app (turnT H F i) P) H
    let Y := app (app (turnT H F (n + 1)) X) H
    have s12 := (steps_app_left (hH (turnT H F i) H P) H).trans (steps_app_left (hH (turnT H F (n + 1)) H X) H)
    obtain ⟨ys', hlen, s3⟩ := ih (Y :: ys)
    exact ⟨ys', by simp [hlen]; omega, (steps_appPairList s12 H ys).trans s3⟩

theorem spend_pairs {H F : Term}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (P : Term) (i : Nat) : ∀ (j : Nat) (ys : List Term), ys.length = i →
      ∃ u, Steps (appPairList (app (app (appH (2 * j + 1) (turnT H F (i + 1)) H) P) H) H ys) u ∧
        Subterm (app (appH (2 * (j + i + 1) + 1) F H) P) u := by
  induction i with
  | zero =>
    intro j ys hlen; cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      have s1 : Steps (appH (2 * j + 1) (turnT H F 1) H) (app H (appH (2 * j + 2) F H)) := by
        rw [appH_succ_left]
        have h1 := (steps_appH (2 * j) (hH F H H) H).trans (h_absorb_HH hH j (appH 2 F H))
        rw [← appH_add, show 2 + 2 * j = 2 * j + 2 by omega] at h1; exact h1
      exact ⟨_, (steps_app_left (steps_app_left s1 P) H).trans (hH (appH (2 * j + 2) F H) P H), .right .here⟩
  | succ i ih =>
    intro j ys hlen
    have hne : ys ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    obtain ⟨ys', yLast, rfl⟩ := list_split_last ys hne
    have hlen' : ys'.length = i := by simp at hlen; omega
    have s1 : Steps (appH (2 * j + 1) (turnT H F (i + 2)) H) (app H (appH (2 * j + 2) (turnT H F (i + 1)) H)) := by
      rw [appH_succ_left]
      have h1 := (steps_appH (2 * j) (hH (turnT H F (i + 1)) H H) H).trans
        (h_absorb_HH hH j (appH 2 (turnT H F (i + 1)) H))
      rw [← appH_add, show 2 + 2 * j = 2 * j + 2 by omega] at h1; exact h1
    have s2 := (steps_app_left (steps_app_left s1 P) H).trans (hH (appH (2 * j + 2) (turnT H F (i + 1)) H) P H)
    have s3 := (steps_appPairList s2 H (ys' ++ [yLast])).trans
      (h_absorb_pairs hH (ys' ++ [yLast]) (app (appH (2 * j + 3) (turnT H F (i + 1)) H) P))
    rw [appAltList_concat] at s3
    have hsubNext : Subterm
        (appPairList (app (app (appH (2 * (j + 1) + 1) (turnT H F (i + 1)) H) P) H) H ys')
        (app H (app (appPairList (app (app (appH (2 * j + 3) (turnT H F (i + 1)) H) P) H) H ys') yLast)) :=
      .right (.left .here)
    obtain ⟨u, su, hsubu⟩ := ih (j + 1) ys' hlen'
    obtain ⟨v, sv, hsubv⟩ := hsubNext.steps_lift su
    rw [show j + 1 + i + 1 = j + (i + 1) + 1 by omega] at hsubu
    exact ⟨v, s3.trans sv, hsubu.trans hsubv⟩

theorem unwind_H {H : Term}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (P : Term) (r : Nat) :
    ∃ u, Steps (app (appH (2 * r + 2) H H) P) u ∧ Subterm (app P (app (app H P) H)) u := by
  induction r with
  | zero => exact ⟨_, hH H H P, .here⟩
  | succ r ih =>
    have h0 : Steps (appH 3 H H) (app H (appH 2 H H)) := hH H H H
    have h1 : Steps (appH (2 * r + 3) H H) (app H (appH (2 * r + 2) H H)) := by
      have ha := (steps_appH (2 * r) h0 H).trans (h_absorb_HH hH r (appH 2 H H))
      rw [← appH_add, ← appH_add, show 3 + 2 * r = 2 * r + 3 by omega,
        show 2 + 2 * r = 2 * r + 2 by omega] at ha
      exact ha
    have h2 : Steps (app (appH (2 * (r + 1) + 2) H H) P) (app P (app (app (appH (2 * r + 2) H H) P) H)) := by
      rw [show 2 * (r + 1) + 2 = (2 * r + 3) + 1 by omega, appH]
      exact (steps_app_left (steps_app_left h1 H) P).trans (hH (appH (2 * r + 2) H H) H P)
    obtain ⟨u, su, hsubu⟩ := ih
    obtain ⟨v, sv, hsubv⟩ := (Subterm.right (.left .here)).steps_lift su
    exact ⟨v, h2.trans sv, hsubu.trans hsubv⟩

theorem turnStack_step {H F : Term} {k : Nat}
    (hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)))
    (hF : ∀ x, Plus (app F x) (app (appH (2 * k + 1) x H) x)) (n : Nat) :
    ∃ u, Plus (app (turnT H F (n + 1)) (turnT H F (n + 2))) u ∧
      Subterm (app (turnT H F (n + 2)) (turnT H F (n + 3))) u := by
  let P := turnT H F (n + 2); let Q := turnT H F (n + 1)
  let X := app (app (turnT H F n) P) H; let Y1 := app (app (turnT H F n) X) H
  have s12 := (hH (turnT H F n) H P).trans (hH Q H X)
  have s3 : Steps (app (app Q X) H) (app (app X Y1) H) := steps_app_left (hH (turnT H F n) H X) H
  obtain ⟨ys, hlen, s4⟩ := produce_pairs hH n n [Y1]
  have hlen' : ys.length = n + 1 := by simp at hlen; omega
  have pF := plus_appPairList (plus_app_left (hF P) H) H ys
  obtain ⟨u1, su1, hsub1⟩ := spend_pairs hH P (n + 1) k ys hlen'
  let q := k + (n + 1) + 1
  have pF2 : Plus (app (appH (2 * q + 1) F H) P) (app (appH (2 * (k + q + 1)) H H) P) := by
    rw [appH_succ_left]
    have h0 : Plus (app F H) (appH (2 * k + 2) H H) := hF H
    have h1 := plus_app_left (plus_appH (2 * q) h0 H) P
    rw [← appH_add, show 2 * k + 2 + 2 * q = 2 * (k + q + 1) by omega] at h1; exact h1
  obtain ⟨u2, su2, hsub2⟩ := unwind_H hH P (k + q)
  have hFinal : Plus (app (appH (2 * q + 1) F H) P) u2 :=
    pF2.trans_steps (by rw [show 2 * (k + q) + 2 = 2 * (k + q + 1) by omega] at su2; exact su2)
  have pMid : Plus (app (app Q X) H) u1 := (steps_trans_plus (s3.trans s4) pF).trans_steps su1
  obtain ⟨u3, hp3, hsub3⟩ := hsub1.plus_lift hFinal
  obtain ⟨u4, hp4, hsub4⟩ := (Subterm.right .here).plus_lift (pMid.trans hp3)
  exact ⟨u4, steps_trans_plus s12 hp4, (hsub2.trans hsub3).trans hsub4⟩

def peelTurnF (H : Term) : Nat → Term → Option Term
  | 0, u => some u
  | n + 1, app (app h1 inner) h2 =>
    match same h1 H, same h2 H with
    | .isTrue _, .isTrue _ => peelTurnF H n inner
    | _, _ => none
  | _ + 1, _ => none

def verifyTurnStack (t : Term) (pre : List Path) (site : Path) (layers width : Nat)
    (H : Term) (hSteps fSteps : List Path) : Option (PLift (¬ HasNormalForm t)) := do
  if ht : isLambdaI t = true then
    if hodd : width % 2 = 1 then
      match layers with
      | 0 => none
      | n + 1 =>
        let ⟨u, hp⟩ ← walk t pre
        let ⟨s, hsub⟩ ← selectSub u site
        match s with
        | app left _ =>
          let F ← peelTurnF H (n + 1) left
          if hcH : inScope 0 H = true then
            if hcF : inScope 0 F = true then
              match same s (app (turnT H F (n + 1)) (turnT H F (n + 2))) with
              | .isFalse _ => none
              | .isTrue hsEq =>
                let ⟨hRes, hhWalk⟩ ← walk (app (app (app H (var 2)) (var 1)) (var 0)) hSteps
                match same hRes (app (var 0) (app (app (var 2) (var 0)) (var 1))) with
                | .isFalse _ => none
                | .isTrue hhEq =>
                  have hH : ∀ a b c, Steps (app (app (app H a) b) c) (app c (app (app a c) b)) :=
                    fun a b c => by
                      have hs := inst3_steps hhWalk a b c; rw [hhEq] at hs
                      simp only [inst3_app, subst_closed hcH, inst3_var2, inst3_var1, inst3_var0] at hs; exact hs
                  let k := width / 2
                  let ⟨fRes, hfPlus⟩ ← walkPlus (app F (var 0)) fSteps
                  match same fRes (app (appH (2 * k + 1) (var 0) H) (var 0)) with
                  | .isFalse _ => none
                  | .isTrue hfEq =>
                    have hF : ∀ x, Plus (app F x) (app (appH (2 * k + 1) x H) x) := fun x => by
                      have hpx := hfPlus.subst_body 0 x; rw [hfEq] at hpx
                      simp only [subst, subst_closed hcF, subst_appH _ _ _ _ _ hcH] at hpx; exact hpx
                    let P : Nat → Term := fun i => app (turnT H F (i + 1)) (turnT H F (i + 2))
                    have hsubP : Subterm (P n) u := by dsimp only [P]; rwa [← hsEq]
                    return ⟨lambdaI_no_chain ht hp P n hsubP fun i => by
                      obtain ⟨v, hpv, hsubv⟩ := turnStack_step hH hF i; exact ⟨i + 1, v, hpv, hsubv⟩⟩
            else none
          else none
        | _ => none
    else none
  else none

-- ============================================================================
-- Unified parsing, `verifyLambdaITerm`, `checkLine`, `verifyBlcLambdaILine`, `audit`
-- ============================================================================

def parseSubPhase (pat steps ret arg : String) : Option SubPhase := do
  return ⟨← parseTerm pat, ← parseSteps steps, ← parsePath ret, ← parseTerm arg⟩

def parseSubRest : List String → Option (List SubPhase)
  | [] => some []
  | pat :: steps :: ret :: arg :: xs => do return (← parseSubPhase pat steps ret arg) :: (← parseSubRest xs)
  | _ => none

def parseActionWits : List String → Option (List (List Path × Path))
  | [] => some []
  | st :: rp :: xs => do return ((← parseSteps st), (← parsePath rp)) :: (← parseActionWits xs)
  | _ => none

/-- Core dispatcher: `isLambdaI` is checked on the input term `t` itself. -/
def verifyLambdaICore (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) :=
  match args with
  | ["R", pre, site, loopSteps, retSite] => do
    verifySubRec t (← parseSteps pre) (← parsePath site) (← parseSteps loopSteps) (← parsePath retSite)
  | "S" :: pre :: site :: pat :: arg :: steps :: ret :: nextArg :: rest => do
    verifySubScheme t (← parseSteps pre) (← parsePath site) (← parseTerm arg)
      (← parseSubPhase pat steps ret nextArg) (← parseSubRest rest)
  | "W" :: pre :: site :: layers :: dSteps :: dRet :: rest => do
    verifyActionChain t (← parseSteps pre) (← parsePath site) (← layers.toNat?)
      (← parseSteps dSteps) (← parsePath dRet) (← parseActionWits rest)
  | ["C", pre, site, bTerm, bSteps, kTerm, fSteps, fRet, fkSteps] => do
    verifyCompGrammar t (← parseSteps pre) (← parsePath site)
      (← parseTerm bTerm) (← parseSteps bSteps) (← parseTerm kTerm)
      (← parseSteps fSteps) (← parsePath fRet) (← parseSteps fkSteps)
  | ["T", pre, site, layers, width, hTerm, hSteps, fSteps] => do
    verifyTurnStack t (← parseSteps pre) (← parsePath site)
      (← layers.toNat?) (← width.toNat?)
      (← parseTerm hTerm) (← parseSteps hSteps) (← parseSteps fSteps)
  | _ => none

/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BLI`.
Reachable-λI: `P <steps> <tag> ...` walks a witnessed prefix `t →* u`, checks `isLambdaI u`
(not `t`, so erasing redexes fired by the prefix are allowed) and pulls back via `backwards`. -/
def verifyLambdaITerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) :=
  match args with
  | "P" :: reach :: rest => do
    let ⟨u, hp⟩ ← walk t (← parseSteps reach)
    let ⟨h⟩ ← verifyLambdaICore u rest
    return ⟨backwards hp h⟩
  | _ => verifyLambdaICore t args

/-- Verify a LID line `<R|S|W|C|T> <lid> ...`. -/
def checkLine (line : String) :
    Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest =>
    let n ← ns.toNat?
    match dec : readLid n with
    | none => none
    | some t =>
      let ⟨h⟩ ← verifyLambdaITerm t (tag :: rest)
      return ⟨n, t, dec, h⟩
  | _ => none

/-- Verify a BLC line `BLI <R|S|W|C|T> <bits> ...` parameterized by a BLC parser. -/
def verifyBlcLambdaILine (dec : String → Option Term) (line : String) : Option Term :=
  match line.trimAscii.toString.splitOn " " with
  | "BLI" :: tag :: bits :: rest =>
    match dec bits with
    | none => none
    | some t =>
      match verifyLambdaITerm t (tag :: rest) with
      | some _ => some t
      | none => none
  | _ => none

theorem verifyBlcLambdaILine_sound {dec : String → Option Term} {line : String} {t : Term}
    (h : verifyBlcLambdaILine dec line = some t) : ¬ HasNormalForm t := by
  unfold verifyBlcLambdaILine at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i pf _; cases Option.some.inj h; exact pf.down
      · cases h
  · cases h

/-- Strict LID auditor: requires `expected > 0`, strict ascending LIDs (`prev < lid`), exact count. -/
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  if expected == 0 then throw (IO.userError "NonErasing audit requires expected > 0")
  let mut prev : Option Nat := none
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"NonErasing certificate rejected at line {count}")
    if let some p := prev then
      if lid == p then throw (IO.userError s!"Duplicate NonErasing LID {lid} at line {count}")
      if lid < p then throw (IO.userError s!"Unsorted NonErasing LID {lid} after {p} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"NonErasing count exceeded {expected} at line {count}")
    prev := some lid
  unless count == expected do throw (IO.userError s!"Expected {expected} NonErasing certs, read {count}")
  IO.println s!"Verified {count} NonErasing divergences"

-- Local BLC parser solely for compile-time `#guard` tests on the 3 shared 43-bit holdouts.
private def countOnesLocal : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => countOnesLocal cs (acc + 1)
  | '0' :: cs, acc => some (acc, cs)
  | _, _ => none

private def parseBlcLocalAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do
    let (b, rest) ← parseBlcLocalAux fuel cs (depth + 1); return (lam b, rest)
  | fuel + 1, '0' :: '1' :: cs, depth => do
    let (f, mid) ← parseBlcLocalAux fuel cs depth; let (a, rest) ← parseBlcLocalAux fuel mid depth
    return (app f a, rest)
  | _ + 1, '1' :: cs, depth => do
    let (idx, rest) ← countOnesLocal cs 0; guard (idx < depth); return (var idx, rest)
  | _, _, _ => none

private def parseBlcLocal (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcLocalAux (cs.length + 1) cs 0
  guard rest.isEmpty; return t

-- Positive #guards: all 3 shared 43-bit holdouts (`T`, `W`, `C`)
#guard (verifyBlcLambdaILine parseBlcLocal
  "BLI T 0100011010000101100000000110010111101011010 r,r,r0,r00,r0,r,r,r000,r00,r0,r010,r0100,r010,r01,r0,r000100,r00010,r0001,r00011000,r0001100,r000110,r r0110 1 1 lllav0aav2v0v1 r00,r0,r r").isSome
#guard (verifyBlcLambdaILine parseBlcLocal
  "BLI W 0100011010000101100000000111100110011101010 r,r,r0,r00,r0,r,r1,r100,r10,r1,r1,r1000,r100,r10,r10,r1000,r100,r10,r1000,r100,r10,r10100,r1010,r101,r10100,r1010,r101,r101100,r10110,r1011,r10111100,r1011110,r101111,r101100,r10110,r1011,r1011100,r101110,r10111,r101111100,r10111110,r1011111,r10111111100,r1011111110,r101111111,r1011111111100,r101111111110,r10111111111 r101111111111 5 r00,r0,r r1 r00,r0,r r1 r00,r0,r r1 r00,r0,r r1 r00,r0,r r1 r00,r0,r r1").isSome
#guard (verifyBlcLambdaILine parseBlcLocal
  "BLI C 0100011010000110010110000000011110011101010 r r lllav2av1v0 r00,r0,r lllav2av1v0 r r r").isSome

-- Positive #guards: 1B `SubRec` LIDs (`214051977`, `874389897`)
#guard (checkLine "R 214051977 r r r,r0010000,r001000,r00100 r001001000").isSome
#guard (checkLine "R 874389897 r r r,r0011100,r001110,r00111 r001111110").isSome

-- Negative #guards: normalizers and non-lambdaI erasing terms MUST be rejected
#guard (verifyBlcLambdaILine parseBlcLocal "BLI R 0010 - r r r").isNone
#guard (verifyBlcLambdaILine parseBlcLocal "BLI R 01000010010001101000011010 - r1 r r").isNone
#guard (verifyBlcLambdaILine parseBlcLocal "BLI C 0100011010000110010110000000011110011101010 - r lllav2av1v0 r00,r0,r lllav2av1v0 r r r").isNone
#guard (checkLine "R 0 - r r r").isNone
#guard (checkLine "R 21185 - r r r").isNone
#guard (checkLine "R 214051977 r r - r").isNone

-- Reachable-λI #guards: `(λa. Ω) I` is erasing (not λI) but reaches λI `Ω` after one root beta
#guard (verifyBlcLambdaILine parseBlcLocal "BLI P 01000100011010000110100010 r R - r r r").isSome
#guard (verifyBlcLambdaILine parseBlcLocal "BLI R 01000100011010000110100010 - r r r").isNone
#guard (verifyBlcLambdaILine parseBlcLocal "BLI P 01000010010001101000011010 r R - r r r").isNone

end Limb.Theory.NonErasing
