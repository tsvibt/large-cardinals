module
public import Replay.Projection

@[expose] public section

/-! A closed game with arbitrary first moves and binary replies. A strategy
uses the opponent history only. No determinacy hypothesis is needed here. -/
set_option autoImplicit false
namespace Replay.ClosedGame

universe u
variable {A : Type u}

def past (x : ℕ → A) : ℕ → List A
  | 0 => []
  | n+1 => x 0 :: past (fun i => x (i+1)) n

theorem snoc (x : ℕ → A) (n : ℕ) :
    past x (n+1) = past x n ++ [x n] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (x 0)) (ih (fun i => x (i+1)))

theorem past_eq {x y : ℕ → A} {n : ℕ} (e : ∀ i, i < n → x i = y i) :
    past x n = past y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snoc, snoc y, ih (fun i hi => e i (Nat.lt_succ_of_lt hi)), e n (Nat.lt_succ_self n)]

/-- The transcript of a deterministic rule. The current opponent bit is
available to the rule, but the stored state only sees earlier bits. -/
def state (f : List A → List Bool → Bool → A) (x : Stream) :
    ℕ → List A
  | 0 => []
  | n+1 => state f x n ++ [f (state f x n) (past x n) (x n)]

def run (f : List A → List Bool → Bool → A) (x : Stream) (n : ℕ) : A :=
  f (state f x n) (past x n) (x n)

theorem transcript (f : List A → List Bool → Bool → A) (x : Stream) (n : ℕ) :
    past (run f x) n = state f x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snoc, ih]
    rfl

theorem state_eq (f : List A → List Bool → Bool → A) {x y : Stream} {n : ℕ}
    (e : ∀ i, i < n → x i = y i) : state f x n = state f y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e' : ∀ i, i < n → x i = y i := fun i h => e i (Nat.lt_succ_of_lt h)
    change state f x n ++ [f (state f x n) (past x n) (x n)] =
      state f y n ++ [f (state f y n) (past y n) (y n)]
    rw [ih e', past_eq e', e n (Nat.lt_succ_self n)]

def reply (f : List A → Bool) (x : ℕ → A) : Stream :=
  fun n => f (past x (n+1))

variable (safe : List A → List Bool → Prop)

/-- From (s,t), II can force a finite failure. Only the future
opponent moves are used as arguments of the continuation strategy. -/
def Blocks (s : List A) (t : List Bool) : Prop :=
  ∃ f : List A → Bool, ∀ x : ℕ → A, ∃ n,
    ¬safe (s ++ past x n) (t ++ past (reply f x) n)

theorem stop {s : List A} {t : List Bool} (h : ¬safe s t) :
    Blocks safe s t := by
  refine ⟨fun _ => false,fun _ => ⟨0,?_⟩⟩
  simpa only [past,List.append_nil] using h

/-- Glue the counterstrategies for the different opening moves. -/
theorem splice {s : List A} {t : List Bool}
    (h : ∀ a, ∃ b, Blocks safe (s ++ [a]) (t ++ [b])) :
    Blocks safe s t := by
  obtain ⟨b,hb⟩ := Classical.skolem.mp h
  unfold Blocks at hb
  obtain ⟨g,hg⟩ := Classical.skolem.mp hb
  let f : List A → Bool
    | [] => false
    | [a] => b a
    | a :: c :: cs => g a (c :: cs)
  refine ⟨f,fun x => ?_⟩
  let y := fun i => x (i+1)
  obtain ⟨n,hn⟩ := hg (x 0) y
  have e : past (reply f x) (n+1) =
      b (x 0) :: past (reply (g (x 0)) y) n := by rfl
  refine ⟨n+1,?_⟩
  rw [e]
  change ¬safe (s ++ (x 0 :: past y n)) (t ++ (b (x 0) :: past (reply (g (x 0)) y) n))
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hn

/-- At a position with no blocking strategy, some first move avoids
all blocking continuations. -/
theorem escape {s : List A} {t : List Bool} (h : ¬Blocks safe s t) :
    ∃ a, ∀ b, ¬Blocks safe (s ++ [a]) (t ++ [b]) := by
  by_contra hn
  apply h
  apply splice
  intro a
  by_contra bad
  exact hn ⟨a,fun b hb => bad ⟨b,hb⟩⟩

/-- A winning first strategy is strictly causal in the binary opponent. -/
theorem closed [Nonempty A] :
    (∃ f : Stream → ℕ → A,
      (∀ x y n, (∀ i, i < n → x i = y i) → f x n = f y n) ∧
      ∀ x n, safe (past (f x) n) (past x n)) ∨
    (∃ f : List A → Bool, ∀ x : ℕ → A, ∃ n,
      ¬safe (past x n) (past (reply f x) n)) := by
  by_cases h : Blocks safe [] []
  · right
    simpa only [Blocks,List.nil_append] using h
  left
  have hex (s : List A) (t : List Bool) :
      ∃ a, ¬Blocks safe s t → ∀ b, ¬Blocks safe (s ++ [a]) (t ++ [b]) := by
    by_cases hs : Blocks safe s t
    · exact ⟨Classical.arbitrary A,fun hn => (hn hs).elim⟩
    obtain ⟨a,ha⟩ := escape safe hs
    exact ⟨a,fun _ => ha⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp (fun s => Classical.skolem.mp (hex s))
  let f := fun s t (_ : Bool) => g s t
  refine ⟨run f,?_,?_⟩
  · intro x y n e
    change g (state f x n) (past x n) = g (state f y n) (past y n)
    rw [state_eq f e,past_eq e]
  intro x n
  have inv : ¬Blocks safe (state f x n) (past x n) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [snoc x n]
      exact hg _ _ ih (x n)
  rw [transcript]
  exact Classical.byContradiction fun hn => inv (stop safe hn)

end Replay.ClosedGame
