import Theory.WordMachinesCore

/-!
Base definitions and explicit-stack eager spine evaluator (`spineLoop`) for Mode `DC`
(DemandCycle, Note 49; BLC 44 Row 7 = LID 274586193).
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

namespace DC

structure Laws where
  f : Term
  h0 : Term
  hf : closed 0 f = true
  hh0 : closed 1 h0 = true
  lawF : ∀ x, HeadPlus (app f x) (app x (subst 0 x h0))
  lawH : ∀ x y z, HeadPlus (app (app (subst 0 x h0) y) z) (app x (app z (app z (KTerm y))))

def H (L : Laws) (x : Term) : Term := subst 0 x L.h0

inductive DAct where
  | F
  | H (w : List DAct)
  | K (w : List DAct)
  | B (w : List DAct)
  | Q

mutual
  def actEq : DAct → DAct → Bool
    | .F, .F | .Q, .Q => true
    | .H w1, .H w2 | .K w1, .K w2 | .B w1, .B w2 => wordEq w1 w2
    | _, _ => false

  def wordEq : List DAct → List DAct → Bool
    | [], [] => true
    | a :: u, b :: v => actEq a b && wordEq u v
    | _, _ => false
end

mutual
  theorem actEq_sound : ∀ (a b : DAct), actEq a b = true → a = b
    | .F, .F, _ | .Q, .Q, _ => rfl
    | .H w1, .H w2, h => congrArg DAct.H (wordEq_sound w1 w2 h)
    | .K w1, .K w2, h => congrArg DAct.K (wordEq_sound w1 w2 h)
    | .B w1, .B w2, h => congrArg DAct.B (wordEq_sound w1 w2 h)
    | .F, .Q, h | .F, .H _, h | .F, .K _, h | .F, .B _, h
    | .Q, .F, h | .Q, .H _, h | .Q, .K _, h | .Q, .B _, h
    | .H _, .F, h | .H _, .Q, h | .H _, .K _, h | .H _, .B _, h
    | .K _, .F, h | .K _, .Q, h | .K _, .H _, h | .K _, .B _, h
    | .B _, .F, h | .B _, .Q, h | .B _, .H _, h | .B _, .K _, h => by cases h

  theorem wordEq_sound : ∀ (u v : List DAct), wordEq u v = true → u = v
    | [], [], _ => rfl
    | a :: u, b :: v, h => by
      simp only [wordEq, Bool.and_eq_true] at h
      rw [actEq_sound a b h.1, wordEq_sound u v h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

def isBOnly : List DAct → Bool
  | [] => true
  | .B _ :: rest => isBOnly rest
  | _ => false

def isValWord : List DAct → Bool
  | .F :: rest | .Q :: rest | .H _ :: rest | .K _ :: rest => isBOnly rest
  | _ => false

theorem isBOnly_append {u v : List DAct} (hu : isBOnly u = true) (hv : isBOnly v = true) :
    isBOnly (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons c _ ih => cases c with | B _ => exact ih hu | _ => cases hu

theorem isValWord_append_B {u y : List DAct} (hu : isValWord u = true) :
    isValWord (u ++ [.B y]) = true := by
  cases u with
  | nil => cases hu
  | cons a _ =>
    cases a with
    | B _ => cases hu
    | _ => simp only [List.cons_append, isValWord]; exact isBOnly_append hu rfl

mutual
  def noQAct : DAct → Bool
    | .F => true
    | .Q => false
    | .H w | .K w | .B w => noQWord w

  def noQWord : List DAct → Bool
    | [] => true
    | c :: rest => noQAct c && noQWord rest
end

mutual
  def denoteA (L : Laws) (q : Term) : DAct → Term
    | .F => L.f
    | .Q => q
    | .H w => H L (denoteVal L q w)
    | .K w => KTerm (denoteVal L q w)
    | .B _ => L.f

  def denoteValAux (L : Laws) (q : Term) (acc : Term) : List DAct → Term
    | [] => acc
    | .B y :: rest => denoteValAux L q (app (H L acc) (denoteVal L q y)) rest
    | _ :: rest => denoteValAux L q acc rest

  def denoteVal (L : Laws) (q : Term) : List DAct → Term
    | [] => L.f
    | a :: rest => denoteValAux L q (denoteA L q a) rest
end

def applyA (L : Laws) (q : Term) : DAct → Term → Term
  | .F, t => app L.f t
  | .Q, t => app q t
  | .H w, t => app (H L (denoteVal L q w)) t
  | .K w, t => app (KTerm (denoteVal L q w)) t
  | .B y, t => app t (app t (KTerm (denoteVal L q y)))

def applyW (L : Laws) (q : Term) : List DAct → Term → Term
  | [], t => t
  | c :: w, t => applyA L q c (applyW L q w t)

mutual
  theorem denoteA_noQ (L : Laws) (q1 q2 : Term) : ∀ c, noQAct c = true →
      denoteA L q1 c = denoteA L q2 c
    | .F, _ | .B _, _ => rfl
    | .Q, h => by cases h
    | .H w, h => congrArg (H L) (denoteVal_noQ L q1 q2 w h)
    | .K w, h => congrArg KTerm (denoteVal_noQ L q1 q2 w h)

  theorem denoteValAux_noQ (L : Laws) (q1 q2 acc : Term) : ∀ w, noQWord w = true →
      denoteValAux L q1 acc w = denoteValAux L q2 acc w
    | [], _ => rfl
    | .B y :: rest, h => by
      simp only [noQWord, noQAct, Bool.and_eq_true] at h
      simp only [denoteValAux, denoteVal_noQ L q1 q2 y h.1]
      exact denoteValAux_noQ L q1 q2 _ rest h.2
    | .F :: rest, h | .Q :: rest, h | .H _ :: rest, h | .K _ :: rest, h => by
      simp only [noQWord, Bool.and_eq_true] at h
      exact denoteValAux_noQ L q1 q2 acc rest h.2

  theorem denoteVal_noQ (L : Laws) (q1 q2 : Term) : ∀ w, noQWord w = true →
      denoteVal L q1 w = denoteVal L q2 w
    | [], _ => rfl
    | a :: rest, h => by
      simp only [noQWord, Bool.and_eq_true] at h
      simp only [denoteVal, denoteA_noQ L q1 q2 a h.1]
      exact denoteValAux_noQ L q1 q2 _ rest h.2
end

theorem applyW_noQ (L : Laws) (q1 q2 : Term) : ∀ w, noQWord w = true → ∀ t,
    applyW L q1 w t = applyW L q2 w t
  | [], _, _ => rfl
  | c :: w, h, t => by
    simp only [noQWord, Bool.and_eq_true] at h
    have ih := applyW_noQ L q1 q2 w h.2 t
    cases c with
    | F => simp only [applyW, applyA, ih]
    | Q => cases h.1
    | H u => simp only [applyW, applyA, ih, denoteVal_noQ L q1 q2 u h.1]
    | K u => simp only [applyW, applyA, ih, denoteVal_noQ L q1 q2 u h.1]
    | B y => simp only [applyW, applyA, ih, denoteVal_noQ L q1 q2 y h.1]

theorem applyW_append (L : Laws) (q : Term) (u v : List DAct) (t : Term) :
    applyW L q (u ++ v) t = applyW L q u (applyW L q v t) := by
  induction u with | nil => rfl | cons _ _ ih => simp only [List.cons_append, applyW, ih]

theorem applyA_steps (L : Laws) (q : Term) (c : DAct) {a b : Term} (s : Steps a b) :
    Steps (applyA L q c a) (applyA L q c b) := by
  cases c with
  | F => exact s.context (fun x => app L.f x) Beta.right
  | Q => exact s.context (fun x => app q x) Beta.right
  | H _ => exact s.context (fun x => app (H L _) x) Beta.right
  | K _ => exact s.context (fun x => app (KTerm _) x) Beta.right
  | B y => exact steps_app s (s.context (fun x => app x (KTerm (denoteVal L q y))) Beta.left)

theorem applyW_steps (L : Laws) (q : Term) (w : List DAct) {a b : Term} (s : Steps a b) :
    Steps (applyW L q w a) (applyW L q w b) := by
  induction w with | nil => exact s | cons c _ ih => exact applyA_steps L q c ih

theorem denoteValAux_append_B (L : Laws) (q : Term) (acc : Term) (bs y : List DAct) :
    denoteValAux L q acc (bs ++ [.B y]) = app (H L (denoteValAux L q acc bs)) (denoteVal L q y) := by
  induction bs generalizing acc with | nil => rfl | cons c _ ih => cases c <;> exact ih _

theorem denoteVal_append_B (L : Laws) (q : Term) (u y : List DAct) (hu : isValWord u = true) :
    denoteVal L q (u ++ [.B y]) = app (H L (denoteVal L q u)) (denoteVal L q y) := by
  cases u with | nil => cases hu | cons a rest => exact denoteValAux_append_B L q (denoteA L q a) rest y

theorem denoteValAux_apply (L : Laws) (q : Term) (bs : List DAct) (hbs : isBOnly bs = true)
    (acc y : Term) : Steps (app (denoteValAux L q acc bs) y) (app acc (applyW L q bs y)) := by
  induction bs generalizing acc y with
  | nil => exact .refl
  | cons c rest ih =>
    cases c with
    | B u =>
      simp only [denoteValAux, applyW, applyA]
      exact (ih hbs (app (H L acc) (denoteVal L q u)) y).trans (L.lawH acc (denoteVal L q u) _).steps
    | _ => cases hbs

theorem denoteVal_apply (L : Laws) (q : Term) (w : List DAct) (hw : isValWord w = true) (y : Term) :
    Steps (app (denoteVal L q w) y) (applyW L q w y) := by
  cases w with
  | nil => cases hw
  | cons a rest =>
    cases a with
    | B _ => cases hw
    | F => exact denoteValAux_apply L q rest hw L.f y
    | Q => exact denoteValAux_apply L q rest hw q y
    | H u => exact denoteValAux_apply L q rest hw (H L (denoteVal L q u)) y
    | K u => exact denoteValAux_apply L q rest hw (KTerm (denoteVal L q u)) y

def isDelayed : List DAct → Bool
  | .H [.F] :: .B _ :: rest => isBOnly rest
  | _ => false

def peelK2 : DAct → Option (List DAct)
  | .B [.K [.K t]] => some t
  | _ => none

theorem delayed_cancel (L : Laws) (q : Term) {x u t : List DAct} (hx : isDelayed x = true) :
    Steps (applyA L q (.B [.K [.K t]]) (applyA L q (.B u) (denoteVal L q x)))
      (applyA L q .F (denoteVal L q t)) := by
  cases x with | nil => cases hx | cons a rest =>
  cases a with | H w0 => _ | _ => cases hx
  cases w0 with | nil => cases hx | cons a0 w0' =>
  cases a0 with | F => _ | _ => cases hx
  cases w0' with | cons _ _ => cases hx | nil =>
  cases rest with | nil => cases hx | cons b0 rest' =>
  cases b0 with | B y0 => _ | _ => cases hx
  have hval : isValWord (.H [.F] :: .B y0 :: rest') = true := hx
  let d := denoteVal L q (.H [.F] :: .B y0 :: rest')
  let r := applyW L q (.B y0 :: rest') (app d (KTerm (denoteVal L q u)))
  have s1 : Steps (applyA L q (.B u) d) (app (H L L.f) r) :=
    denoteVal_apply L q (.H [.F] :: .B y0 :: rest') hval _
  let R := app (H L L.f) r
  let dt := denoteVal L q t
  have sR1 : Steps (app R (KTerm (KTerm (KTerm dt)))) (KTerm dt) :=
    (L.lawH L.f r _).steps.trans
      (((KTerm_step (KTerm (KTerm dt)) _).steps.context (fun z => app L.f z) Beta.right).trans
        ((L.lawF (KTerm (KTerm dt))).steps.trans (KTerm_step (KTerm dt) _).steps))
  have sR2 : Steps (app R (KTerm dt)) (app L.f dt) :=
    (L.lawH L.f r (KTerm dt)).steps.trans ((KTerm_step dt _).steps.context (fun z => app L.f z) Beta.right)
  have s2 : Steps (applyA L q (.B [.K [.K t]]) R) (app L.f dt) := by
    show Steps (app R (app R (KTerm (KTerm (KTerm dt))))) (app L.f dt)
    exact (sR1.context (fun z => app R z) Beta.right).trans sR2
  exact (applyA_steps L q (.B [.K [.K t]]) s1).trans s2

-- ============================================================================
-- Explicit-Stack Saved-Context Eager Spine (`spineLoop`)
-- ============================================================================

structure DFrame where
  pref : List DAct
  act : DAct
  arg : List DAct

def frameEq (a b : DFrame) : Bool :=
  wordEq a.pref b.pref && actEq a.act b.act && wordEq a.arg b.arg

theorem frameEq_sound {a b : DFrame} (h : frameEq a b = true) : a = b := by
  unfold frameEq at h; simp only [Bool.and_eq_true] at h
  cases a; cases b; simp only [DFrame.mk.injEq]
  exact ⟨wordEq_sound _ _ h.1.1, actEq_sound _ _ h.1.2, wordEq_sound _ _ h.2⟩

def frameTerm (L : Laws) (q : Term) (fr : DFrame) : Term :=
  applyW L q fr.pref (applyA L q fr.act (denoteVal L q fr.arg))

def frameBody (L : Laws) (q : Term) (fr : DFrame) : Term :=
  applyA L q fr.act (denoteVal L q fr.arg)

def ChainOk (L : Laws) (q : Term) : List DFrame → Prop
  | [] | [_] => True
  | fr1 :: fr2 :: rest => Steps (frameBody L q fr1) (frameTerm L q fr2) ∧ ChainOk L q (fr2 :: rest)

def concatPrefs : List DFrame → List DAct
  | [] => []
  | fr :: rest => fr.pref ++ concatPrefs rest

theorem concatPrefs_append (a b : List DFrame) :
    concatPrefs (a ++ b) = concatPrefs a ++ concatPrefs b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, concatPrefs, ih, List.append_assoc]

theorem chain_reduce (L : Laws) (q : Term) : ∀ (path : List DFrame) (fr : DFrame),
    ChainOk L q (path ++ [fr]) →
    match path with
    | [] => True
    | fr0 :: _ => Steps (frameTerm L q fr0) (applyW L q (concatPrefs path) (frameTerm L q fr))
  | [], _, _ => trivial
  | [fr0], fr, hc => by
    simp only [List.cons_append, List.nil_append, ChainOk] at hc
    simp only [concatPrefs, List.append_nil, frameTerm]
    exact applyW_steps L q fr0.pref hc.1
  | fr0 :: fr1 :: rest, fr, hc => by
    simp only [List.cons_append, ChainOk] at hc
    have ih := chain_reduce L q (fr1 :: rest) fr hc.2
    simp only [concatPrefs, applyW_append, frameTerm] at ih ⊢
    exact (applyW_steps L q fr0.pref hc.1).trans (applyW_steps L q fr0.pref ih)

theorem chainOk_drop (L : Laws) (q : Term) : ∀ (n : Nat) (l : List DFrame),
    ChainOk L q l → ChainOk L q (l.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => by simp [ChainOk]
  | _ + 1, [_], _ => by simp [ChainOk]
  | n + 1, _ :: fr2 :: rest, h => chainOk_drop L q n (fr2 :: rest) h.2

theorem chainOk_take (L : Laws) (q : Term) : ∀ (n : Nat) (l : List DFrame),
    ChainOk L q l → ChainOk L q (l.take n)
  | 0, _, _ => by simp [ChainOk]
  | 1, [], _ => by simp [ChainOk]
  | 1, _ :: _, _ => by simp [ChainOk]
  | _ + 2, [], _ => by simp [ChainOk]
  | _ + 2, [_], _ => by simp [ChainOk]
  | n + 2, fr1 :: fr2 :: rest, h => by
    have ih := chainOk_take L q (n + 1) (fr2 :: rest) h.2
    simp only [List.take_succ_cons, ChainOk] at ih ⊢
    exact ⟨h.1, ih⟩

inductive SCont where
  | next (outside revW : List DAct) (fr : DFrame)
  | bSecond (outside revW x : List DAct) (fr : DFrame)

def SCont.frame : SCont → DFrame
  | .next _ _ fr | .bSecond _ _ _ fr => fr

def extractPath (stk : List SCont) (last : DFrame) : List DFrame :=
  (stk.map SCont.frame).reverse ++ [last]

inductive SMode where
  | step (outside revW x : List DAct)
  | ret (outside x : List DAct)

def SMode.outside : SMode → List DAct
  | .step o _ _ | .ret o _ => o

def expectedOutside : List SCont → List DAct
  | [] | .next _ _ _ :: _ => []
  | .bSecond _ _ bx _ :: _ => bx

def modeTerm (L : Laws) (q : Term) : SMode → Term
  | .step outside revW x => applyW L q (outside ++ revW.reverse) (denoteVal L q x)
  | .ret outside x => applyW L q outside (denoteVal L q x)

def tryShortcut (c : DAct) (revW' x : List DAct) : DAct × List DAct × List DAct × Bool :=
  match c, revW' with
  | .B _, prev :: revW'' =>
    if isDelayed x then
      match peelK2 prev with
      | some t => (DAct.F, revW'', t, isValWord t)
      | none => (c, revW', x, true)
    else (c, revW', x, true)
  | _, _ => (c, revW', x, true)

def spineLoop : Nat → Nat → List SCont → SMode → Option (List DFrame)
  | 0, _, _, _ => none
  | steps + 1, budget, stk, .ret _ x =>
    if !isValWord x then none
    else match stk with
    | [] => none
    | .next outside revW _ :: stk' => spineLoop steps budget stk' (.step outside revW x)
    | .bSecond outside revW bx fr :: stk' =>
      spineLoop steps budget (.next outside revW fr :: stk') (.step [] bx.reverse x)
  | steps + 1, budget, stk, .step outside revW x =>
    if !isValWord x then none
    else match revW with
    | [] => spineLoop steps budget stk (.ret outside x)
    | c :: revW' =>
      match tryShortcut c revW' x with
      | (c', revRest, x', scOk) =>
        if !scOk then none
        else
          let fr : DFrame := ⟨outside ++ revRest.reverse, c', x'⟩
          if budget == 0 || x'.length > 100 then some (extractPath stk fr)
          else match c' with
          | .Q => some (extractPath stk fr)
          | .F => spineLoop steps (budget - 1) (.next outside revRest fr :: stk) (.step [] x'.reverse [.H x'])
          | .H u =>
            if isValWord u then spineLoop steps (budget - 1) stk (.step outside revRest (u ++ [.B x']))
            else none
          | .K u =>
            if isValWord u then spineLoop steps (budget - 1) stk (.step outside revRest u)
            else none
          | .B y =>
            match x' with
            | [.K u] =>
              if isValWord u then spineLoop steps (budget - 1) stk (.step outside revRest u)
              else none
            | _ =>
              spineLoop steps (budget - 1) (.bSecond outside revRest x' fr :: stk) (.step x' x'.reverse [.K y])

def SStackWf (L : Laws) (q : Term) (start : Term) : List SCont → Term → Prop
  | [], cur => Steps start cur
  | .next outside revW fr :: stk, cur =>
    outside = expectedOutside stk ∧
    fr.pref = outside ++ revW.reverse ∧
    Steps (frameBody L q fr) cur ∧
    SStackWf L q start stk (frameTerm L q fr)
  | .bSecond outside revW _ fr :: stk, cur =>
    outside = expectedOutside stk ∧
    fr.pref = outside ++ revW.reverse ∧
    Steps (frameBody L q fr) cur ∧
    SStackWf L q start stk (frameTerm L q fr)

theorem sstack_chain (L : Laws) (q : Term) (start : Term) :
    ∀ (stk : List SCont) (fr : DFrame),
      SStackWf L q start stk (frameTerm L q fr) →
      match extractPath stk fr with
      | [] => True
      | fr0 :: rest => Steps start (frameTerm L q fr0) ∧ ChainOk L q (fr0 :: rest)
  | [], fr, hwf => ⟨hwf, trivial⟩
  | sc :: stk, fr, hwf => by
    have hparent : SStackWf L q start stk (frameTerm L q sc.frame) ∧
        Steps (frameBody L q sc.frame) (frameTerm L q fr) := by
      cases sc <;> exact ⟨hwf.2.2.2, hwf.2.2.1⟩
    have ih := sstack_chain L q start stk sc.frame hparent.1
    have happ : ∀ (l : List DFrame) (a b : DFrame),
        ChainOk L q (l ++ [a]) → Steps (frameBody L q a) (frameTerm L q b) →
        ChainOk L q ((l ++ [a]) ++ [b]) := by
      intro l a b hc hs
      induction l with
      | nil => exact ⟨hs, trivial⟩
      | cons _ l' ihl =>
        cases l' with
        | nil => exact ⟨hc.1, hs, trivial⟩
        | cons _ _ => exact ⟨hc.1, ihl hc.2⟩
    have heq : extractPath (sc :: stk) fr = extractPath stk sc.frame ++ [fr] := by
      simp [extractPath, List.append_assoc]
    rw [heq]
    cases hp : extractPath stk sc.frame with
    | nil => simp [extractPath] at hp
    | cons fr0 rest =>
      rw [hp] at ih
      have hp' : (stk.map SCont.frame).reverse ++ [sc.frame] = fr0 :: rest := hp
      have hchain := happ (stk.map SCont.frame).reverse sc.frame fr (by rw [hp']; exact ih.2) hparent.2
      rw [hp'] at hchain
      exact ⟨ih.1, hchain⟩

theorem sstack_step_cur (L : Laws) (q : Term) (start : Term) :
    ∀ (stk : List SCont) {a b : Term}, SStackWf L q start stk a → Steps a b → SStackWf L q start stk b
  | [], _, _, h, s => h.trans s
  | .next _ _ _ :: _, _, _, ⟨ho, hp, hb, hr⟩, s => ⟨ho, hp, hb.trans s, hr⟩
  | .bSecond _ _ _ _ :: _, _, _, ⟨ho, hp, hb, hr⟩, s => ⟨ho, hp, hb.trans s, hr⟩

theorem peelK2_sound {prev : DAct} {t : List DAct} (h : peelK2 prev = some t) :
    prev = .B [.K [.K t]] := by
  cases prev with
  | B w =>
    cases w with
    | cons a r =>
      cases a with
      | K w2 =>
        cases r with
        | nil =>
          cases w2 with
          | cons a2 r2 =>
            cases a2 with
            | K t0 =>
              cases r2 with
              | nil => simp [peelK2] at h; subst h; rfl
              | cons _ _ => simp [peelK2] at h
            | _ => simp [peelK2] at h
          | nil => simp [peelK2] at h
        | cons _ _ => simp [peelK2] at h
      | _ => simp [peelK2] at h
    | nil => simp [peelK2] at h
  | _ => simp [peelK2] at h

theorem tryShortcut_spec (L : Laws) (q : Term) (outside : List DAct)
    (c : DAct) (revW' x : List DAct) (hxVal : isValWord x = true)
    (c' : DAct) (revRest x' : List DAct) (scOk : Bool)
    (heq : tryShortcut c revW' x = (c', revRest, x', scOk)) (hok : scOk = true) :
    isValWord x' = true ∧
    Steps (modeTerm L q (.step outside (c :: revW') x))
      (frameTerm L q ⟨outside ++ revRest.reverse, c', x'⟩) := by
  have htriv :
      (c' = c ∧ revRest = revW' ∧ x' = x) →
      isValWord x' = true ∧
      Steps (modeTerm L q (.step outside (c :: revW') x))
        (frameTerm L q ⟨outside ++ revRest.reverse, c', x'⟩) := by
    rintro ⟨rfl, rfl, rfl⟩
    refine ⟨hxVal, ?_⟩
    simp only [modeTerm, frameTerm, List.reverse_cons, ← List.append_assoc, applyW_append, applyW]
    exact .refl
  unfold tryShortcut at heq
  cases c with
  | B u =>
    cases revW' with
    | nil => simp only [Prod.mk.injEq] at heq; exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
    | cons prev revW'' =>
      cases hdel : isDelayed x with
      | false =>
        simp only [hdel, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
      | true =>
        cases hpk : peelK2 prev with
        | none =>
          simp only [hdel, ↓reduceIte, hpk, Prod.mk.injEq] at heq
          exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
        | some t =>
          simp only [hdel, ↓reduceIte, hpk, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, hsc⟩
          refine ⟨hsc.symm ▸ hok, ?_⟩
          have hprev := peelK2_sound hpk; subst hprev
          simp only [modeTerm, frameTerm, List.reverse_cons, ← List.append_assoc, applyW_append, applyW]
          exact applyW_steps L q outside (applyW_steps L q revW''.reverse (delayed_cancel L q hdel))
  | F => simp only [Prod.mk.injEq] at heq; exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
  | Q => simp only [Prod.mk.injEq] at heq; exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
  | H _ => simp only [Prod.mk.injEq] at heq; exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩
  | K _ => simp only [Prod.mk.injEq] at heq; exact htriv ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm⟩

theorem spineLoop_sound (L : Laws) (q : Term) (start : Term) :
    ∀ (steps budget : Nat) (stk : List SCont) (m : SMode),
      m.outside = expectedOutside stk →
      SStackWf L q start stk (modeTerm L q m) →
      ∀ path, spineLoop steps budget stk m = some path →
        match path with
        | [] => True
        | fr0 :: rest => Steps start (frameTerm L q fr0) ∧ ChainOk L q (fr0 :: rest)
  | 0, _, _, _, _, _, _, h => by cases h
  | steps + 1, budget, stk, .ret o x, hmo, hwf, path, h => by
    simp only [spineLoop] at h
    split at h; · cases h
    cases stk with
    | nil => cases h
    | cons sc stk' =>
      cases sc with
      | next outside revW fr =>
        simp only [SMode.outside, expectedOutside] at hmo; subst hmo
        obtain ⟨hout, hpref, hbody, hrest⟩ := hwf
        have hstep : Steps (frameTerm L q fr) (applyW L q (outside ++ revW.reverse) (denoteVal L q x)) := by
          unfold frameTerm; rw [hpref]; exact applyW_steps L q _ hbody
        exact spineLoop_sound L q start steps budget stk' (.step outside revW x) hout
          (sstack_step_cur L q start stk' hrest hstep) path h
      | bSecond outside revW bx fr =>
        simp only [SMode.outside, expectedOutside] at hmo; subst hmo
        obtain ⟨hout, hpref, hbody, hrest⟩ := hwf
        have hmt : modeTerm L q (.step [] o.reverse x) = modeTerm L q (.ret o x) := by
          simp [modeTerm]
        exact spineLoop_sound L q start steps budget (.next outside revW fr :: stk')
          (.step [] o.reverse x) rfl ⟨hout, hpref, hmt ▸ hbody, hrest⟩ path h
  | steps + 1, budget, stk, .step outside revW x, hmo, hwf, path, h => by
    simp only [SMode.outside] at hmo
    simp only [spineLoop] at h
    split at h; · cases h
    rename_i hx
    have hxVal : isValWord x = true := by
      cases hv : isValWord x with | true => rfl | false => rw [hv] at hx; exact absurd rfl hx
    cases revW with
    | nil =>
      have hmt : modeTerm L q (.ret outside x) = modeTerm L q (.step outside [] x) := by
        simp [modeTerm]
      exact spineLoop_sound L q start steps budget stk (.ret outside x) hmo (hmt ▸ hwf) path h
    | cons c revW' =>
      dsimp only at h
      cases hscEq : tryShortcut c revW' x with
      | mk c' r1 =>
        rcases r1 with ⟨revRest, x', scOk⟩
        rw [hscEq] at h; dsimp only at h
        split at h; · cases h
        rename_i hscNotFalse
        have hscTrue : scOk = true := by
          cases scOk with | true => rfl | false => exact absurd rfl hscNotFalse
        obtain ⟨hx'Val, hfrStep⟩ := tryShortcut_spec L q outside c revW' x hxVal c' revRest x' scOk hscEq hscTrue
        let fr : DFrame := ⟨outside ++ revRest.reverse, c', x'⟩
        have hwfFr : SStackWf L q start stk (frameTerm L q fr) :=
          sstack_step_cur L q start stk hwf hfrStep
        split at h
        · cases h; exact sstack_chain L q start stk fr hwfFr
        · cases c' with
          | Q => dsimp only at h; cases h; exact sstack_chain L q start stk fr hwfFr
          | F =>
            dsimp only at h
            have hF : Steps (frameBody L q fr) (modeTerm L q (.step [] x'.reverse [.H x'])) := by
              simp only [frameBody, applyA, modeTerm, List.nil_append, List.reverse_reverse, denoteVal, denoteA, denoteValAux]
              exact (L.lawF (denoteVal L q x')).steps.trans
                (denoteVal_apply L q x' hx'Val (H L (denoteVal L q x')))
            exact spineLoop_sound L q start steps (budget - 1) (.next outside revRest fr :: stk)
              (.step [] x'.reverse [.H x']) rfl ⟨hmo, rfl, hF, hwfFr⟩ path h
          | H u =>
            dsimp only at h
            split at h
            · rename_i hu
              have hH : frameTerm L q fr = modeTerm L q (.step outside revRest (u ++ [.B x'])) := by
                simp only [fr, frameTerm, applyA, modeTerm, denoteVal_append_B L q u x' hu]
              exact spineLoop_sound L q start steps (budget - 1) stk
                (.step outside revRest (u ++ [.B x'])) hmo (hH ▸ hwfFr) path h
            · cases h
          | K u =>
            dsimp only at h
            split at h
            · have hK : Steps (frameTerm L q fr) (modeTerm L q (.step outside revRest u)) := by
                simp only [frameTerm, applyA, modeTerm]
                exact applyW_steps L q (outside ++ revRest.reverse) (KTerm_step _ _).steps
              exact spineLoop_sound L q start steps (budget - 1) stk (.step outside revRest u) hmo
                (sstack_step_cur L q start stk hwfFr hK) path h
            · cases h
          | B y =>
            dsimp only at h
            split at h
            · rename_i u _
              split at h
              · have hBK : Steps (frameTerm L q fr) (modeTerm L q (.step outside revRest u)) := by
                  simp only [fr, frameTerm, applyA, modeTerm, denoteVal, denoteA, denoteValAux]
                  exact applyW_steps L q (outside ++ revRest.reverse) (KTerm_step _ _).steps
                exact spineLoop_sound L q start steps (budget - 1) stk (.step outside revRest u) hmo
                  (sstack_step_cur L q start stk hwfFr hBK) path h
              · cases h
            · have hB : Steps (frameBody L q fr) (modeTerm L q (.step x' x'.reverse [.K y])) := by
                simp only [frameBody, applyA, modeTerm, List.reverse_reverse, applyW_append,
                  denoteVal, denoteA, denoteValAux]
                have s1 := denoteVal_apply L q x' hx'Val (KTerm (denoteVal L q y))
                have s2 := s1.context (fun z => app (denoteVal L q x') z) Beta.right
                exact s2.trans (denoteVal_apply L q x' hx'Val _)
              exact spineLoop_sound L q start steps (budget - 1) (.bSecond outside revRest x' fr :: stk)
                (.step x' x'.reverse [.K y]) rfl ⟨hmo, rfl, hB, hwfFr⟩ path h

end DC

end Limb.Theory.WordMachines
