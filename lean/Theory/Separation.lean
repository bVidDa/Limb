import Theory.Closures
import Recurrence
import Theory.Tape
import Theory.Iterators
import Theory.Common

/-!
Certified normal-form prefix observer via Krivine-style closure transitions.
Preorder node encoding: `0` for lambda, `1` for application, `i + 2` for variable `i`.
The fuel-bounded observer certifies lower bounds on compressed normal-form size
and exact normal-form prefixes without materializing the full normal-form tree,
enabling pairwise separation and exclusion of symbolic Church/iterator families.
-/
namespace Limb.Theory.Separation
open Limb.Trap Limb.Trap.Term Limb.Theory.Closures Limb.Recurrence Limb.Theory.Tape
open Limb.Theory.Common

inductive Closure where
  | ref (i : Nat)
  | code (t : Term) (env : Nat → Closure)

def read : Closure → Term
  | .ref i => var i
  | .code t e => plug (fun i => read (e i)) t

def raise : Closure → Closure
  | .ref i => .ref (i + 1)
  | .code t e => .code t (fun i => raise (e i))

theorem readRaise (x : Closure) : read (raise x) = lift 0 (read x) := by
  induction x with
  | ref _ => rfl
  | code t _ ih =>
    rw [raise, read, read, liftPlug]
    exact congrArg (fun ρ => plug ρ t) (funext ih)

def cons (c : Closure) (e : Nat → Closure) : Nat → Closure
  | 0 => c
  | i + 1 => e i

def extendEnv (e : Nat → Closure) : Nat → Closure := cons (.ref 0) (raise ∘ e)

theorem readExtend (e : Nat → Closure) : read ∘ extendEnv e = up (read ∘ e) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact readRaise (e i)

theorem readCons (a : Closure) (e : Nat → Closure) :
    (fun i => read (cons a e i)) = pushT (read a) (read ∘ e) := by
  funext i
  cases i <;> rfl

abbrev Task := Closure × List Closure

def chain (t : Term) (args : List Closure) : Term :=
  args.foldl (fun u c => app u (read c)) t

inductive Fits : List Task → List Nat → Prop where
  | nil : Fits [] []
  | next (p : Steps (chain (read x) args) v) (nf : Normal v) (h : Fits todo zs) :
      Fits ((x, args) :: todo) (tape v ++ zs)

def todoArg (a : Closure) : Task := (a, [])

theorem front (f : Term) (args : List Closure) (h : Neutral f) :
    Neutral (chain f args) := by
  induction args generalizing f with
  | nil => exact h
  | cons _ _ ih => exact ih _ (.ap h)

theorem revInd {motive : List Closure → Prop} (args : List Closure)
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) : motive args := by
  rw [← List.reverse_reverse args]
  generalize args.reverse = ys
  induction ys with
  | nil => exact nil
  | cons _ _ ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem expose (args : List Closure) (p : Steps (chain (var i) args) v)
    (nf : Normal v) (h : Fits todo zs) :
    ∃ ys, Fits (args.map todoArg ++ todo) ys ∧
      tape v ++ zs = List.replicate args.length 1 ++ [i + 2] ++ ys := by
  induction args using revInd generalizing v todo zs with
  | nil =>
    have eq := Limb.Recurrence.same p (by rintro ⟨_, q⟩; cases q)
    subst v
    exact ⟨_, h, rfl⟩
  | snoc args a ih =>
    have eq : chain (var i) (args ++ [a]) = app (chain (var i) args) (read a) := by
      simp [chain]
    obtain ⟨g, b, rfl, r, s⟩ := splitApp p eq (front _ _ .var)
    have ga : Normal g := by rintro ⟨_, q⟩; exact nf ⟨_, .left q⟩
    have ba : Normal b := by rintro ⟨_, q⟩; exact nf ⟨_, .right q⟩
    obtain ⟨ys, u, z⟩ := ih r ga (Fits.next (x := a) (args := []) s ba h)
    refine ⟨ys, by simpa [todoArg] using u, ?_⟩
    simp [tape, List.replicate_succ, List.append_assoc] at z ⊢
    exact z

theorem inChain (h : Beta t u) (args : List Closure) :
    Beta (chain t args) (chain u args) := by
  induction args generalizing t u with
  | nil => exact h
  | cons _ _ ih => exact ih (.left h)

/-- Single Krivine machine transition: on a free variable, emit the spine
applications and variable token, pushing arguments left-to-right onto the worklist. -/
def tick (x : Closure) (args : List Closure) (todo : List Task) : List Nat × List Task :=
  match x, args with
  | .ref i, as => (List.replicate as.length 1 ++ [i + 2], as.map todoArg ++ todo)
  | .code (var i) e, as => ([], (e i, as) :: todo)
  | .code (app f a) e, as => ([], (.code f e, .code a e :: as) :: todo)
  | .code (lam b) e, [] => ([0], (.code b (extendEnv e), []) :: todo)
  | .code (lam b) e, a :: as => ([], (.code b (cons a e), as) :: todo)

/-- Every normal form compatible with the initial queue begins with the tokens
emitted by `tick`, and the remaining tape matches the updated worklist. -/
theorem tickOk (h : Fits ((x, args) :: todo) zs) :
    ∃ ys, Fits (tick x args todo).2 ys ∧ zs = (tick x args todo).1 ++ ys := by
  cases h with
  | @next _ _ v _ ws p nf rest =>
    cases x with
    | ref i => exact expose args p nf rest
    | code t e =>
      cases t with
      | var _ => exact ⟨_, Fits.next p nf rest, rfl⟩
      | app _ _ => exact ⟨_, Fits.next p nf rest, rfl⟩
      | lam b =>
        cases args with
        | nil =>
          obtain ⟨w, rfl, q⟩ :=
            splitLam p (show chain _ [] = lam (plug (up (read ∘ e)) b) from rfl)
          rw [← readExtend] at q
          have nw : Normal w := by rintro ⟨_, s⟩; exact nf ⟨_, .body s⟩
          exact ⟨_, Fits.next q nw rest, rfl⟩
        | cons a as =>
          have step : Beta (chain (read (.code (lam b) e)) (a :: as))
              (chain (read (.code b (cons a e))) as) := by
            rw [read, read, readCons, ← enter]
            exact inChain .root as
          obtain ⟨w, q, r⟩ := confluence p (.next step .refl)
          obtain rfl := Limb.Recurrence.same q nf
          exact ⟨_, Fits.next r nf rest, rfl⟩

def go : Nat → List Task → List Nat → List Nat
  | 0, _, out => out.reverse
  | _ + 1, [], out => out.reverse
  | k + 1, (x, args) :: todo, out =>
    let (a, t) := tick x args todo
    go k t (a.reverse ++ out)

theorem goOk (h : Fits todo zs) (k : Nat) (out : List Nat) :
    ∃ ys, out.reverse ++ zs = go k todo out ++ ys := by
  induction k generalizing todo zs out with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    cases todo with
    | nil => exact ⟨_, rfl⟩
    | cons hd tl =>
      obtain ⟨x, args⟩ := hd
      obtain ⟨ys, h', rfl⟩ := tickOk h
      obtain ⟨us, j⟩ := ih h' ((tick x args tl).1.reverse ++ out)
      refine ⟨us, ?_⟩
      simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at j
      exact j

def observe (t : Term) (fuel : Nat) : List Nat :=
  go fuel [(.code t Closure.ref, [])] []

theorem observed (s : Steps t v) (nf : Normal v) (fuel : Nat) :
    ∃ tail, tape v = observe t fuel ++ tail := by
  have eq : chain (read (.code t Closure.ref)) [] = t := identityPlug t
  rw [← eq] at s
  have h := goOk (Fits.next s nf Fits.nil) fuel []
  simp only [List.append_nil, List.reverse_nil, List.nil_append] at h
  exact h

def weight (xs : List Nat) : Nat := (xs.filter (· != 0)).length

/-- Compressed node count matching the census budget (applications and variables). -/
def compressed : Term → Nat
  | var _ => 1
  | lam b => compressed b
  | app f a => compressed f + compressed a + 1

theorem weightTape (t : Term) : weight (tape t) = compressed t := by
  induction t with
  | var _ => simp [weight, tape, compressed]
  | lam _ h => simpa [weight, tape, compressed] using h
  | app _ _ hf ha =>
    simp [weight, tape, compressed] at hf ha ⊢
    omega

abbrev Row := Nat × List Nat

def check (r : Row) : Bool :=
  match Limb.Verify.decode r.1 with
  | none => false
  | some t =>
    let w := observe t 50000
    decide (4096 < weight w ∧ r.2.length = 1200 ∧ w.take 1200 = r.2)

theorem cert (h : check r = true) (d : Limb.Verify.decode r.1 = some t)
    (s : Steps t v) (nf : Normal v) :
    4096 < compressed v ∧ (tape v).take 1200 = r.2 := by
  simp only [check, d, decide_eq_true_eq] at h
  obtain ⟨tail, hw⟩ := observed s nf 50000
  obtain ⟨le, len, sig⟩ := h
  constructor
  · rw [← weightTape, hw]
    simp only [weight, List.filter_append, List.length_append] at le ⊢
    omega
  · have eq := congrArg List.length sig
    rw [List.length_take, len] at eq
    rw [hw, List.take_append_of_le_length (by omega), sig]

def independent (rows : List Row) : Bool :=
  rows.all fun r => check r &&
    rows.all fun q => decide (r.1 = q.1 ∨ r.2 ≠ q.2)

theorem noCollision (h : independent rows = true)
    (a : r ∈ rows) (b : q ∈ rows) (ne : r.1 ≠ q.1)
    (x : Limb.Verify.decode r.1 = some t) (y : Limb.Verify.decode q.1 = some u)
    (s : Steps t w) (p : Steps u w) (nf : Normal w) : False := by
  simp only [independent, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have E := ((h r a).2 q b).resolve_left ne
  exact E ((cert (h r a).1 x s nf).2.symm.trans (cert (h q b).1 y p nf).2)

theorem disjoint (h : independent rows = true)
    (a : r ∈ rows) (b : q ∈ rows) (ne : r.1 ≠ q.1)
    (x : Limb.Verify.decode r.1 = some t) (y : Limb.Verify.decode q.1 = some u)
    (nf : HasNormalForm t) : ¬ ∃ v, Steps t v ∧ Steps u v := by
  rintro ⟨v, p, z⟩
  obtain ⟨w, s, n⟩ := nf
  obtain ⟨j, o, k⟩ := confluence s p
  obtain rfl := Limb.Recurrence.same o n
  exact noCollision h a b ne x y s (z.trans k) n

/-- After leading lambdas, every positive Church numeral starts with application
followed by variable `1` (token `3`). Short prefixes and numeral `0` also match. -/
def churchPrefix : List Nat → Bool
  | 0 :: xs => churchPrefix xs
  | [] | [1] | 2 :: _ | 1 :: 3 :: _ => true
  | _ => false

def symbolic (xs : List Nat) : Bool :=
  churchPrefix xs || xs.take 3 == [0, 1, 1]

theorem church (k n m : Nat) :
    churchPrefix ((tape (Limb.Verify.wrap k (Limb.Theory.Church.num n))).take m) = true := by
  induction k generalizing m with
  | succ _ ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih m
  | zero =>
    rcases m with _ | _ | _ | _ | _ | m <;> cases n <;> rfl

theorem iterBPrefix (p n : Nat) (hn : 2 ≤ n) :
    ((tape (lam (Limb.Theory.Iterators.B p n))).take 1200).take 3 = [0, 1, 1] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

theorem excludes (h : symbolic xs = false) (e : (tape v).take 1200 = xs) :
    (∀ k n, v ≠ Limb.Verify.wrap k (Limb.Theory.Church.num n)) ∧ v ≠ I ∧
      ∀ p n, 2 ≤ n → v ≠ lam (Limb.Theory.Iterators.B p n) := by
  rw [← e, symbolic, Bool.or_eq_false_iff] at h
  refine ⟨?_, ?_, ?_⟩
  · intro k n eq
    rw [eq, church] at h
    exact Bool.noConfusion h.1
  · intro eq
    rw [eq] at h
    exact Bool.noConfusion (show true = false from h.1)
  · intro p n hn eq
    rw [eq, iterBPrefix p n hn] at h
    exact Bool.noConfusion (show true = false from h.2)

theorem excludes_power256 (h : symbolic xs = false) (e : (tape v).take 1200 = xs) :
    v ≠ lam (Limb.Theory.Iterators.B 2 (2 ^ 256)) := by
  have hn : 2 ≤ 2 ^ 256 := by
    have h1 : 2 ^ 1 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    exact Nat.le_trans (by decide) h1
  exact (excludes h e).2.2 2 (2 ^ 256) hn

def distinguishes (rows : List Row) (k : Nat) : Bool :=
  rows.all fun r => rows.all fun q => decide (r.1 = q.1 ∨ r.2.take k ≠ q.2.take k)

end Limb.Theory.Separation
