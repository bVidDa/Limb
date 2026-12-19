import Theory.WordMachinesCore

/-!
Mode `UP` — UnaryPump (Note 47; BLC 44 Row 2).
Proves weak-head divergence for closed `F` satisfying:
  `F x y →⁺ y (G y) x`, `G y z →⁺ y (y (K z))`
via an explicit-stack symbolic unary evaluator (`plugFrame`/`plugStack`) and inductive hypotheses.
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

namespace UP

structure Laws where
  f : Term
  g0 : Term
  hf : closed 0 f = true
  hg0 : closed 1 g0 = true
  lawF : ∀ x y, HeadPlus (app (app f x) y) (app (app y (subst 0 y g0)) x)
  lawG : ∀ y z, HeadPlus (app (subst 0 y g0) z) (app y (app y (KTerm z)))

def G (L : Laws) (x : Term) : Term := subst 0 x L.g0

theorem G_steps (L : Laws) {x y : Term} (s : Steps x y) : Steps (G L x) (G L y) := by
  -- Prove `Steps x y → Steps (subst k x t) (subst k y t)` for arbitrary `t`!
  have aux : ∀ (t : Term) (k : Nat) (a b : Term), Steps a b → Steps (subst k a t) (subst k b t) := by
    intro t
    induction t with
    | var i =>
      intro k a b sab; simp only [subst]
      split
      · exact .refl
      · split
        · exact sab
        · exact .refl
    | lam body ih =>
      intro k a b sab
      have sl : Steps (lift 0 a) (lift 0 b) := by
        induction sab with | refl => exact .refl | next h _ ihs => exact .next (beta_lift h 0) ihs
      exact (ih (k + 1) _ _ sl).context lam Beta.body
    | app f a ihf iha =>
      intro k x y sxy; exact steps_app (ihf k x y sxy) (iha k x y sxy)
  exact aux L.g0 0 x y s

def Gn (L : Laws) : Nat → Term
  | 0 => L.f
  | n + 1 => G L (Gn L n)

inductive ULet where | P | K deriving DecidableEq
inductive UBase where | term (n : Nat) | var deriving DecidableEq

structure UWord where
  ls : List ULet
  base : UBase
  deriving DecidableEq

def UWord.prepend (p : List ULet) (w : UWord) : UWord := ⟨p ++ w.ls, w.base⟩
def UWord.subst (w t : UWord) : UWord :=
  match w.base with | .var => ⟨w.ls ++ t.ls, t.base⟩ | .term _ => w

def blockS : Nat → List ULet
  | 0 => [.P]
  | n + 1 => let s := blockS n; s ++ s ++ [.K]

def denoteBase (L : Laws) (t : Term) : UBase → Term
  | .var => t
  | .term n => Gn L n

def denoteLs (L : Laws) : List ULet → Term → Term
  | [], x => x
  | .P :: ls, x => app L.f (denoteLs L ls x)
  | .K :: ls, x => KTerm (denoteLs L ls x)

def denoteW (L : Laws) (t : Term) (w : UWord) : Term :=
  denoteLs L w.ls (denoteBase L t w.base)

theorem denoteLs_append (L : Laws) (p q : List ULet) (x : Term) :
    denoteLs L (p ++ q) x = denoteLs L p (denoteLs L q x) := by
  induction p with
  | nil => rfl
  | cons c _ ih => cases c <;> simp [denoteLs, ih]

theorem denoteW_prepend (L : Laws) (t : Term) (p : List ULet) (w : UWord) :
    denoteW L t (w.prepend p) = denoteLs L p (denoteW L t w) :=
  denoteLs_append L p w.ls (denoteBase L t w.base)

theorem denoteW_subst (L : Laws) (t : Term) (w u : UWord) :
    denoteW L t (w.subst u) = denoteW L (denoteW L t u) w := by
  cases hb : w.base with
  | term n => simp [UWord.subst, denoteW, hb, denoteBase]
  | var => simp [UWord.subst, denoteW, hb, denoteBase, denoteLs_append]

theorem denoteLs_steps (L : Laws) (ls : List ULet) {x y : Term} (s : Steps x y) :
    Steps (denoteLs L ls x) (denoteLs L ls y) := by
  induction ls with
  | nil => exact s
  | cons c _ ih =>
    cases c with
    | P => exact ih.context (fun q => app L.f q) Beta.right
    | K => exact ih.context KTerm (fun p => Beta.body (beta_lift p 0))

theorem Gn_step (L : Laws) (n : Nat) (x : Term) :
    Steps (app (Gn L n) x) (denoteLs L (blockS n) x) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    have s1 := (L.lawG (Gn L n) x).steps
    have s2 := ih (KTerm x)
    have s3 := ih (denoteLs L (blockS n) (KTerm x))
    have s := s1.trans ((s2.context (fun q => app (Gn L n) q) Beta.right).trans s3)
    simpa [Gn, G, blockS, denoteLs_append, denoteLs] using s

/-- Key Note 47 reduction: `R (P t) →⁺ R (P t ((P t t) t)) t t`. -/
theorem R_P_expand (L : Laws) (t : Term) :
    let y := app L.f t
    let w := app y (app (app y t) t)
    HeadPlus (app y (G L y)) (app (app (app w (G L w)) t) t) := by
  let y := app L.f t
  have h1 : HeadPlus (app y (G L y)) (app (app (G L y) (G L (G L y))) t) := L.lawF t (G L y)
  have hPK : ∀ z, Steps (app y (KTerm z)) (app z t) := fun z =>
    (L.lawF t (KTerm z)).steps.trans ((KTerm_step z (G L (KTerm z))).steps.context (fun q => app q t) Beta.left)
  have hGy : ∀ z, Steps (app (G L y) z) (app y (app z t)) := fun z =>
    (L.lawG y z).steps.trans ((hPK z).context (fun q => app y q) Beta.right)
  have s2 : Steps (app (G L y) (G L (G L y))) (app y (app (G L (G L y)) t)) := hGy (G L (G L y))
  have s3 : Steps (app (G L (G L y)) t) (app y (app (app y t) t)) := by
    have sa := (L.lawG (G L y) t).steps
    have sb : Steps (app (G L y) (KTerm t)) (app y t) :=
      (hGy (KTerm t)).trans ((KTerm_step t t).steps.context (fun q => app y q) Beta.right)
    have sc := (sb.context (fun q => app (G L y) q) Beta.right).trans (hGy (app y t))
    exact sa.trans sc
  let w := app y (app (app y t) t)
  have s4 : Steps (app (app y (app (G L (G L y)) t)) t) (app (app y w) t) :=
    (s3.context (fun q => app y q) Beta.right).context (fun q => app q t) Beta.left
  have s5 : Steps (app (app y w) t) (app (app (app w (G L w)) t) t) :=
    (L.lawF t w).steps.context (fun q => app q t) Beta.left
  obtain ⟨v, hv, sv⟩ := h1
  exact ⟨v, hv, sv.trans ((s2.context (fun q => app q t) Beta.left).trans (s4.trans s5))⟩

inductive UReq where
  | R (w : UWord)
  | app (x y : UWord)
  deriving DecidableEq

def UReq.subst (q : UReq) (t : UWord) : UReq :=
  match q with | .R w => .R (w.subst t) | .app x y => .app (x.subst t) (y.subst t)

def reqTerm (L : Laws) (t : Term) : UReq → Term
  | .R w => let d := denoteW L t w; app d (G L d)
  | .app x y => app (denoteW L t x) (denoteW L t y)

theorem reqTerm_subst (L : Laws) (t : Term) (q : UReq) (u : UWord) :
    reqTerm L t (q.subst u) = reqTerm L (denoteW L t u) q := by
  cases q <;> simp [UReq.subst, reqTerm, denoteW_subst]

inductive UFrame where
  | appR (x' : UWord)
  | rp1 (t0 : UWord)
  | rp2 (t0 : UWord)
  | rp3 (t0 : UWord)
  | rp4 (t0 : UWord)
  | rp5 (t0 : UWord)

def plugFrame (L : Laws) (t : Term) : UFrame → Term → Term
  | .appR x', v => app v (denoteW L t x')
  | .rp1 t0, u =>
    let dt := denoteW L t t0; let y := app L.f dt; let w := app y (app u dt)
    app (app (app w (G L w)) dt) dt
  | .rp2 t0, v =>
    let dt := denoteW L t t0; let y := app L.f dt; let w := app y v
    app (app (app w (G L w)) dt) dt
  | .rp3 t0, w => let dt := denoteW L t t0; app (app (app w (G L w)) dt) dt
  | .rp4 t0, r => let dt := denoteW L t t0; app (app r dt) dt
  | .rp5 t0, s => app s (denoteW L t t0)

theorem plugFrame_steps (L : Laws) (t : Term) (fr : UFrame) {a b : Term} (s : Steps a b) :
    Steps (plugFrame L t fr a) (plugFrame L t fr b) := by
  cases fr with
  | appR x' => exact s.context (fun q => app q _) Beta.left
  | rp1 t0 =>
    let dt := denoteW L t t0; let y := app L.f dt
    have sw : Steps (app y (app a dt)) (app y (app b dt)) :=
      (s.context (fun q => app q dt) Beta.left).context (fun q => app y q) Beta.right
    exact ((steps_app sw (G_steps L sw)).context (fun q => app q dt) Beta.left).context (fun q => app q dt) Beta.left
  | rp2 t0 =>
    let dt := denoteW L t t0; let y := app L.f dt
    have sw : Steps (app y a) (app y b) := s.context (fun q => app y q) Beta.right
    exact ((steps_app sw (G_steps L sw)).context (fun q => app q dt) Beta.left).context (fun q => app q dt) Beta.left
  | rp3 t0 =>
    let dt := denoteW L t t0
    exact ((steps_app s (G_steps L s)).context (fun q => app q dt) Beta.left).context (fun q => app q dt) Beta.left
  | rp4 t0 =>
    let dt := denoteW L t t0
    exact (s.context (fun q => app q dt) Beta.left).context (fun q => app q dt) Beta.left
  | rp5 t0 => exact s.context (fun q => app q _) Beta.left

theorem plugFrame_force (L : Laws) (t : Term) (fr : UFrame) (a : Term) :
    HeadForce (plugFrame L t fr a) a := by
  cases fr with
  | appR _ => exact .appL a _
  | rp1 t0 =>
    let dt := denoteW L t t0; let y := app L.f dt; let v := app a dt; let w := app y v
    have h1 : HeadForce (app (app (app w (G L w)) dt) dt) w :=
      ((HeadForce.appL _ dt).trans (.appL _ dt)).trans (.appL w _)
    have h2 : HeadForce w v := ((L.lawF dt v).headForce.trans (.appL _ dt)).trans (.appL v _)
    exact (h1.trans h2).trans (.appL a dt)
  | rp2 t0 =>
    let dt := denoteW L t t0; let y := app L.f dt; let w := app y a
    have h1 : HeadForce (app (app (app w (G L w)) dt) dt) w :=
      ((HeadForce.appL _ dt).trans (.appL _ dt)).trans (.appL w _)
    exact h1.trans (((L.lawF dt a).headForce.trans (.appL _ dt)).trans (.appL a _))
  | rp3 t0 => exact ((HeadForce.appL _ _).trans (.appL _ _)).trans (.appL a _)
  | rp4 t0 => exact (HeadForce.appL _ _).trans (.appL a _)
  | rp5 t0 => exact .appL a _

def plugStack (L : Laws) (t : Term) : List UFrame → Term → Term
  | [], x => x
  | fr :: stk, x => plugStack L t stk (plugFrame L t fr x)

theorem plugStack_steps (L : Laws) (t : Term) (stk : List UFrame) {a b : Term} (s : Steps a b) :
    Steps (plugStack L t stk a) (plugStack L t stk b) := by
  induction stk generalizing a b with
  | nil => exact s
  | cons fr _ ih => exact ih (plugFrame_steps L t fr s)

theorem plugStack_force (L : Laws) (t : Term) (stk : List UFrame) (a : Term) :
    HeadForce (plugStack L t stk a) a := by
  induction stk generalizing a with
  | nil => exact .refl a
  | cons fr _ ih => exact (ih (plugFrame L t fr a)).trans (plugFrame_force L t fr a)

inductive URes where | val (w : UWord) | hit | fail deriving DecidableEq
inductive UState where | req (q : UReq) | ret (v : UWord)

def lookupFact : List (UReq × UWord) → UReq → Option UWord
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else lookupFact rest q

def evalLoop (facts : List (UReq × UWord)) (stop : Option UReq) :
    Nat → List UFrame → UState → URes
  | 0, _, _ => .fail
  | fuel + 1, stk, .ret v =>
    match stk with
    | [] => .val v
    | .appR x' :: stk' => evalLoop facts stop fuel stk' (.req (.app v x'))
    | .rp1 t0 :: stk' => evalLoop facts stop fuel (.rp2 t0 :: stk') (.req (.app v t0))
    | .rp2 t0 :: stk' => evalLoop facts stop fuel (.rp3 t0 :: stk') (.req (.app ⟨.P :: t0.ls, t0.base⟩ v))
    | .rp3 t0 :: stk' => evalLoop facts stop fuel (.rp4 t0 :: stk') (.req (.R v))
    | .rp4 t0 :: stk' => evalLoop facts stop fuel (.rp5 t0 :: stk') (.req (.app v t0))
    | .rp5 t0 :: stk' => evalLoop facts stop fuel stk' (.req (.app v t0))
  | fuel + 1, stk, .req q =>
    if stop == some q then .hit
    else match lookupFact facts q with
    | some v => evalLoop facts stop fuel stk (.ret v)
    | none =>
      match q with
      | .app ⟨.K :: ls, b⟩ _ => evalLoop facts stop fuel stk (.ret ⟨ls, b⟩)
      | .app ⟨.P :: ls, b⟩ y => evalLoop facts stop fuel (.appR ⟨ls, b⟩ :: stk) (.req (.R y))
      | .app ⟨[], .term n⟩ y => evalLoop facts stop fuel stk (.ret (y.prepend (blockS n)))
      | .app ⟨[], .var⟩ _ => .fail
      | .R ⟨.K :: ls, b⟩ => evalLoop facts stop fuel stk (.ret ⟨ls, b⟩)
      | .R ⟨[], .term n⟩ => evalLoop facts stop fuel stk (.ret ⟨blockS n, .term (n + 1)⟩)
      | .R ⟨.P :: ls, b⟩ =>
        let t0 : UWord := ⟨ls, b⟩
        evalLoop facts stop fuel (.rp1 t0 :: stk) (.req (.app ⟨.P :: ls, b⟩ t0))
      | .R ⟨[], .var⟩ => .fail

def stateTerm (L : Laws) (t : Term) : UState → Term
  | .req q => reqTerm L t q
  | .ret v => denoteW L t v

def FactsOk (L : Laws) (t : Term) (facts : List (UReq × UWord)) : Prop :=
  ∀ q v, lookupFact facts q = some v → Steps (reqTerm L t q) (denoteW L t v)

def ResOk (L : Laws) (t : Term) (stop : Option UReq) (root : Term) : URes → Prop
  | .val w => Steps root (denoteW L t w)
  | .hit => ∃ q, stop = some q ∧ HeadForce root (reqTerm L t q)
  | .fail => True

theorem evalLoop_sound (L : Laws) (t : Term) (facts : List (UReq × UWord))
    (hf : FactsOk L t facts) (stop : Option UReq) :
    ∀ (fuel : Nat) (stk : List UFrame) (st : UState) (root : Term),
      Steps root (plugStack L t stk (stateTerm L t st)) →
      ResOk L t stop root (evalLoop facts stop fuel stk st)
  | 0, _, _, _, _ => trivial
  | fuel + 1, stk, .ret v, root, hroot => by
    simp only [evalLoop]
    cases stk with
    | nil => exact hroot
    | cons fr stk' =>
      cases fr with
      | appR x' => exact evalLoop_sound L t facts hf stop fuel stk' (.req (.app v x')) root hroot
      | rp1 t0 => exact evalLoop_sound L t facts hf stop fuel (.rp2 t0 :: stk') (.req (.app v t0)) root hroot
      | rp2 t0 => exact evalLoop_sound L t facts hf stop fuel (.rp3 t0 :: stk') (.req (.app ⟨.P :: t0.ls, t0.base⟩ v)) root hroot
      | rp3 t0 => exact evalLoop_sound L t facts hf stop fuel (.rp4 t0 :: stk') (.req (.R v)) root hroot
      | rp4 t0 => exact evalLoop_sound L t facts hf stop fuel (.rp5 t0 :: stk') (.req (.app v t0)) root hroot
      | rp5 t0 => exact evalLoop_sound L t facts hf stop fuel stk' (.req (.app v t0)) root hroot
  | fuel + 1, stk, .req q, root, hroot => by
    simp only [evalLoop]
    split
    · rename_i hstop
      simp only [beq_iff_eq] at hstop
      exact ⟨q, hstop, (HeadForce.of_steps hroot).trans (plugStack_force L t stk (reqTerm L t q))⟩
    · cases hl : lookupFact facts q with
      | some v =>
        exact evalLoop_sound L t facts hf stop fuel stk (.ret v) root
          (hroot.trans (plugStack_steps L t stk (hf q v hl)))
      | none =>
        cases q with
        | app x y =>
          cases x with | mk ls b =>
          cases ls with
          | nil =>
            cases b with
            | var => trivial
            | term n =>
              have s1 : Steps (reqTerm L t (.app ⟨[], .term n⟩ y)) (denoteW L t (y.prepend (blockS n))) := by
                rw [denoteW_prepend]; exact Gn_step L n (denoteW L t y)
              exact evalLoop_sound L t facts hf stop fuel stk (.ret _) root
                (hroot.trans (plugStack_steps L t stk s1))
          | cons c ls' =>
            cases c with
            | K =>
              exact evalLoop_sound L t facts hf stop fuel stk (.ret ⟨ls', b⟩) root
                (hroot.trans (plugStack_steps L t stk (KTerm_step _ _).steps))
            | P =>
              have s1 : Steps (reqTerm L t (.app ⟨.P :: ls', b⟩ y))
                  (plugFrame L t (.appR ⟨ls', b⟩) (reqTerm L t (.R y))) :=
                (L.lawF (denoteW L t ⟨ls', b⟩) (denoteW L t y)).steps
              exact evalLoop_sound L t facts hf stop fuel (.appR ⟨ls', b⟩ :: stk) (.req (.R y)) root
                (hroot.trans (plugStack_steps L t stk s1))
        | R y =>
          cases y with | mk ls b =>
          cases ls with
          | nil =>
            cases b with
            | var => trivial
            | term n =>
              have s1 : Steps (reqTerm L t (.R ⟨[], .term n⟩)) (denoteW L t ⟨blockS n, .term (n + 1)⟩) :=
                Gn_step L n (Gn L (n + 1))
              exact evalLoop_sound L t facts hf stop fuel stk (.ret _) root
                (hroot.trans (plugStack_steps L t stk s1))
          | cons c ls' =>
            cases c with
            | K =>
              exact evalLoop_sound L t facts hf stop fuel stk (.ret ⟨ls', b⟩) root
                (hroot.trans (plugStack_steps L t stk (KTerm_step _ _).steps))
            | P =>
              let t0 : UWord := ⟨ls', b⟩
              have s1 : Steps (reqTerm L t (.R ⟨.P :: ls', b⟩))
                  (plugFrame L t (.rp1 t0) (reqTerm L t (.app ⟨.P :: ls', b⟩ t0))) :=
                (R_P_expand L (denoteW L t t0)).steps
              exact evalLoop_sound L t facts hf stop fuel (.rp1 t0 :: stk) (.req (.app ⟨.P :: ls', b⟩ t0)) root
                (hroot.trans (plugStack_steps L t stk s1))

/-- Strict version for the cyclic step starting at `R (P ?)`: the first expansion is `HeadPlus`! -/
theorem evalLoop_cycle_strict (L : Laws) (t : Term) (facts : List (UReq × UWord))
    (hf : FactsOk L t facts) (target : UReq) (fuel : Nat)
    (hres : evalLoop facts (some target) fuel [.rp1 ⟨[], .var⟩]
      (.req (.app ⟨[.P], .var⟩ ⟨[], .var⟩)) = .hit) :
    HeadStrict (reqTerm L t (.R ⟨[.P], .var⟩)) (reqTerm L t target) := by
  have hhp : HeadPlus (reqTerm L t (.R ⟨[.P], .var⟩))
      (plugFrame L t (.rp1 ⟨[], .var⟩) (reqTerm L t (.app ⟨[.P], .var⟩ ⟨[], .var⟩))) :=
    R_P_expand L t
  have hs := evalLoop_sound L t facts hf (some target) fuel [.rp1 ⟨[], .var⟩]
    (.req (.app ⟨[.P], .var⟩ ⟨[], .var⟩)) _ .refl
  rw [hres] at hs
  obtain ⟨q, hq, hforce⟩ := hs
  cases hq
  exact hhp.headStrict.trans_force hforce

-- Wire parser for `UP` words/facts:
def parseULets : List Char → Option (List ULet)
  | [] => some []
  | 'P' :: cs => (parseULets cs).map (.P :: ·)
  | 'K' :: cs => (parseULets cs).map (.K :: ·)
  | _ => none

def parseUBase (c : Char) : Option UBase :=
  if c == '?' then some .var
  else if 'a' ≤ c && c ≤ 'm' then some (.term (c.toNat - 'a'.toNat))
  else none

def parseUWord (s : String) : Option UWord :=
  match s.toList.reverse with
  | [] => none
  | c :: revLs =>
    match parseUBase c, parseULets revLs.reverse with
    | some b, some ls => some ⟨ls, b⟩
    | _, _ => none

def parseUReq (s : String) : Option UReq :=
  if s.startsWith "R:" then (parseUWord (s.drop 2).toString).map .R
  else match s.splitOn "," with
  | [a, b] => match parseUWord a, parseUWord b with | some wa, some wb => some (.app wa wb) | _, _ => none
  | _ => none

def parseUFacts (s : String) : Option (List (UReq × UWord)) :=
  if s == "-" then some []
  else (s.splitOn ";").mapM fun item =>
    match item.splitOn "=" with
    | [lhs, rhs] => match parseUReq lhs, parseUWord rhs with | some q, some v => some (q, v) | _, _ => none
    | _ => none

def checkFactsBase (seed : UWord) : List (UReq × UWord) → Bool
  | [] => true
  | (q, v) :: rest =>
    (evalLoop [] none 500 [] (.req (q.subst seed)) == .val (v.subst seed)) && checkFactsBase seed rest

def checkFactsStep (facts : List (UReq × UWord)) (block : List ULet) : List (UReq × UWord) → Bool
  | [] => true
  | (q, v) :: rest =>
    let bw : UWord := ⟨block, .var⟩
    (evalLoop facts none 1000 [] (.req (q.subst bw)) == .val (v.subst bw)) && checkFactsStep facts block rest

theorem checkFactsBase_sound (L : Laws) (seed : UWord) (facts : List (UReq × UWord))
    (h : checkFactsBase seed facts = true) : FactsOk L (denoteW L L.f seed) facts := by
  induction facts with
  | nil => intro q v hl; cases hl
  | cons kv rest ih =>
    rcases kv with ⟨q0, v0⟩
    simp only [checkFactsBase, Bool.and_eq_true, beq_iff_eq] at h
    intro q v hl
    simp only [lookupFact] at hl
    split at hl
    · rename_i heq; simp only [beq_iff_eq] at heq; cases hl; subst heq
      have hs := evalLoop_sound L L.f [] (fun _ _ h0 => by cases h0) none 500 [] (.req (q0.subst seed)) _ .refl
      rw [h.1] at hs
      simpa [ResOk, plugStack, stateTerm, reqTerm_subst, denoteW_subst] using hs
    · exact ih h.2 q v hl

theorem checkFactsStep_sound (L : Laws) (t : Term) (block : List ULet) (facts : List (UReq × UWord))
    (hf : FactsOk L t facts) (h : checkFactsStep facts block facts = true) :
    FactsOk L (denoteLs L block t) facts := by
  have aux : ∀ sub, checkFactsStep facts block sub = true →
      ∀ q v, lookupFact sub q = some v → Steps (reqTerm L (denoteLs L block t) q) (denoteW L (denoteLs L block t) v) := by
    intro sub hsub
    induction sub with
    | nil => intro q v hl; cases hl
    | cons kv rest ih =>
      rcases kv with ⟨q0, v0⟩
      simp only [checkFactsStep, Bool.and_eq_true, beq_iff_eq] at hsub
      intro q v hl
      simp only [lookupFact] at hl
      split at hl
      · rename_i heq; simp only [beq_iff_eq] at heq; cases hl; subst heq
        have hs := evalLoop_sound L t facts hf none 1000 [] (.req (q0.subst ⟨block, .var⟩)) _ .refl
        rw [hsub.1] at hs
        have hdw : denoteW L t ⟨block, .var⟩ = denoteLs L block t := rfl
        simpa [ResOk, plugStack, stateTerm, reqTerm_subst, denoteW_subst, hdw] using hs
      · exact ih hsub.2 q v hl
  exact aux facts h

def verifyUP (t : Term) (cut outer inner : Nat) (seedS blockStr factsS : String) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match parseUWord seedS, parseULets blockStr.toList, parseUFacts factsS with
  | some seed, some block, some facts =>
    if block.isEmpty || seed.base == .var then false
    else match walkHead cut t with
    | none => false
    | some u =>
      let p := splitApps u
      match p.2 with
      | a :: b :: _ =>
        if a == p.1 && b == p.1 && closed 0 p.1 then
          match walkHead outer (app (app p.1 (var 1)) (var 0)) with
          | some (app (app (var 0) g0) (var 1)) =>
            if closed 1 g0 &&
               (walkHead inner (app g0 (var 1)) == some (app (var 0) (app (var 0) (lam (var 2))))) &&
               checkFactsBase seed facts &&
               checkFactsStep facts block facts &&
               (evalLoop facts (some (.R ⟨.P :: block, .var⟩)) 15000 [.rp1 ⟨[], .var⟩]
                 (.req (.app ⟨[.P], .var⟩ ⟨[], .var⟩)) == .hit) &&
               (evalLoop [] (some (.R ⟨.P :: seed.ls, seed.base⟩)) 25000 []
                 (.req (.app ⟨[.P], .term 0⟩ ⟨[], .term 0⟩)) == .hit)
            then true else false
          | _ => false
        else false
      | _ => false
  | _, _, _ => false

theorem verifyUP_sound {t : Term} {cut outer inner : Nat} {seedS blockStr factsS : String}
    (h : verifyUP t cut outer inner seedS blockStr factsS = true) : ¬ HasNormalForm t := by
  unfold verifyUP at h
  split at h; · cases h
  rename_i hbounds
  have houtPos : 0 < outer := by cases outer with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  have hinPos : 0 < inner := by cases inner with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  cases hsd : parseUWord seedS with
  | none => simp [hsd] at h
  | some seed =>
    cases hbl : parseULets blockStr.toList with
    | none => simp [hsd, hbl] at h
    | some block =>
      cases hfa : parseUFacts factsS with
      | none => simp [hsd, hbl, hfa] at h
      | some facts =>
        simp only [hsd, hbl, hfa] at h
        split at h; · cases h
        cases hcut : walkHead cut t with
        | none => simp [hcut] at h
        | some u =>
          simp only [hcut] at h
          have hsp := splitApps_eq u
          generalize hs : splitApps u = p at h hsp
          rcases p with ⟨f, args⟩; simp only [] at h hsp
          cases args with
          | nil => simp at h
          | cons a rest =>
            cases rest with
            | nil => simp at h
            | cons b rest' =>
              simp only [] at h
              split at h
              · rename_i hfc
                simp only [Bool.and_eq_true, beq_iff_eq] at hfc
                obtain ⟨⟨ha, hb⟩, hfcl⟩ := hfc
                rw [ha, hb] at hsp
                cases hout : walkHead outer (app (app f (var 1)) (var 0)) with
                | none => simp [hout] at h
                | some v =>
                  simp only [hout] at h
                  cases v with
                  | var _ => simp at h | lam _ => simp at h
                  | app v1 v2 =>
                    cases v1 with
                    | var _ => simp at h | lam _ => simp at h
                    | app y0 g0 =>
                      cases y0 with
                      | lam _ => simp at h | app _ _ => simp at h
                      | var i0 =>
                        cases i0 with
                        | succ _ => simp at h
                        | zero =>
                          cases v2 with
                          | lam _ => simp at h | app _ _ => simp at h
                          | var j0 =>
                            cases j0 with
                            | zero => simp at h
                            | succ j1 =>
                              cases j1 with
                              | succ _ => simp at h
                              | zero =>
                                simp only [] at h
                                split at h
                                · rename_i hchecks
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hchecks
                                  obtain ⟨⟨⟨⟨⟨hg0, hin⟩, hbase⟩, hstep⟩, hcyc⟩, hentry⟩ := hchecks
                                  let L : Laws := {
                                    f := f, g0 := g0, hf := hfcl, hg0 := hg0
                                    lawF := fun x y => by
                                      have s := headPlus_subst (headPlus_subst (walkHead_plus houtPos hout)
                                        1 (lift0 1 x)) 0 y
                                      simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                        show 0 < 1 by omega,
                                        closed_subst (show 0 ≤ 1 by omega) hfcl,
                                        closed_subst (Nat.le_refl 0) hfcl,
                                        closed_subst (Nat.le_refl 1) hg0] at s
                                      have hx : subst 0 y (lift0 1 x) = x := subst_lift0 0 _ x
                                      rw [hx] at s; exact s
                                    lawG := fun y z => by
                                      have s := headPlus_subst (headPlus_subst (walkHead_plus hinPos hin)
                                        1 (lift0 1 z)) 0 y
                                      simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                        show 0 < 1 by omega,
                                        closed_subst (Nat.le_refl 1) hg0] at s
                                      have hz : subst 0 y (lift0 1 z) = z := subst_lift0 0 _ z
                                      have hkz : subst 1 (lift 0 y) (lift 0 (lift0 1 z)) = lift 0 z := by
                                        rw [← lift_sub_lo (lift0 1 z) y (Nat.zero_le 0), subst_lift0 0 _ z]; rfl
                                      rw [hz, hkz] at s; exact s
                                  }
                                  let tn : Nat → Term := fun n => Nat.rec (denoteW L L.f seed) (fun _ acc => denoteLs L block acc) n
                                  have hfacts : ∀ n, FactsOk L (tn n) facts := by
                                    intro n
                                    induction n with
                                    | zero => exact checkFactsBase_sound L seed facts hbase
                                    | succ n ih => exact checkFactsStep_sound L (tn n) block facts ih hstep
                                  have hchain : NoStops (reqTerm L (tn 0) (.R ⟨[.P], .var⟩)) :=
                                    HeadStrict.noStops_chain (fun n => reqTerm L (tn n) (.R ⟨[.P], .var⟩))
                                      (fun n => by
                                        refine ⟨n + 1, ?_⟩
                                        have hst := evalLoop_cycle_strict L (tn n) facts (hfacts n)
                                          (.R ⟨.P :: block, .var⟩) 15000 hcyc
                                        simpa [reqTerm, denoteW, denoteLs, denoteBase, tn] using hst)
                                      0
                                  have hsE := evalLoop_sound L L.f [] (fun _ _ h0 => by cases h0)
                                    (some (.R ⟨.P :: seed.ls, seed.base⟩)) 25000 []
                                    (.req (.app ⟨[.P], .term 0⟩ ⟨[], .term 0⟩)) _ .refl
                                  rw [hentry] at hsE
                                  obtain ⟨q, hq, hforceE⟩ := hsE
                                  cases hq
                                  simp only [plugStack, stateTerm] at hforceE
                                  have heqStart : reqTerm L L.f (.app ⟨[.P], .term 0⟩ ⟨[], .term 0⟩) = app (app L.f L.f) L.f := rfl
                                  have heqTarget : reqTerm L L.f (.R ⟨.P :: seed.ls, seed.base⟩) = reqTerm L (tn 0) (.R ⟨[.P], .var⟩) := rfl
                                  rw [heqStart, heqTarget] at hforceE
                                  have hnoU : NoStops u := by
                                    rw [← hsp]
                                    exact ((HeadForce.applyArgs (app (app L.f L.f) L.f) rest').trans hforceE).noStops hchain
                                  exact ((HeadForce.of_steps (walkHead_steps hcut)).noStops hnoU).noNormalForm
                                · cases h
              · cases h

end UP

end Limb.Theory.WordMachines
