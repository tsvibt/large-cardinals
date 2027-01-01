module
public import Replay.Game

@[expose] public section

/-!
# Exhaustive finite verification for Replay Windows

All quantifiers over words, dependent policies, tables and boards are realized
by finite lists. Jobs are never enumerated: a play visits only tickets and
snapshots already present, pushing the current job at every word boundary.
The lists grow very rapidly. This is a reference decision procedure.
-/

set_option autoImplicit false
namespace Replay.Verifier

variable {X W : Type} {d n : ℕ}

/-- An exhaustive enumeration. Repetitions do not affect minimax. -/
structure Enum (X : Type) where
  first : X
  items : List X
  complete : ∀ x, x ∈ items

def Enum.all (e : Enum X) (p : X → Bool) : Bool := e.items.all p
def Enum.any (e : Enum X) (p : X → Bool) : Bool := e.items.any p

theorem Enum.all_iff (e : Enum X) (p : X → Bool) :
    e.all p = true ↔ ∀ x, p x = true := by
  rw [all, List.all_eq_true]
  exact ⟨fun h x => h x (e.complete x), fun h x _ => h x⟩

theorem Enum.any_iff (e : Enum X) (p : X → Bool) :
    e.any p = true ↔ ∃ x, p x = true := by
  rw [any, List.any_eq_true]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, e.complete x, hx⟩⟩

section Functions

variable {Y : X → Type} [DecidableEq X] (E : ∀ x, Enum (Y x))

/-- Assign the values on an explicit list of arguments. -/
def assignments : List X → List ((x : X) → Y x)
  | [] => [fun x => (E x).first]
  | a :: xs => (E a).items.flatMap fun y =>
      (assignments xs).map fun f => Function.update f a y

theorem assignments_agree (f : (x : X) → Y x) (xs : List X) :
    ∃ g ∈ assignments E xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨fun x => (E x).first, List.mem_singleton_self _, fun _ h => nomatch h⟩
  | cons a xs ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨Function.update g a (f a), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨_, (E a).complete (f a), List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    · intro x hx
      by_cases h : x = a
      · subst x
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne h]
        exact he x ((List.mem_cons.mp hx).resolve_left h)

/-- Exhaust all dependent functions, including the unique empty tuple. -/
def functions (xs : List X) (cover : ∀ x, x ∈ xs) : Enum ((x : X) → Y x) where
  first := fun x => (E x).first
  items := assignments E xs
  complete f := by
    obtain ⟨g, hg, he⟩ := assignments_agree E f xs
    have eq : g = f := funext fun x => he x (cover x)
    exact eq ▸ hg

end Functions

def tuples {Y : Fin n → Type} (E : ∀ j, Enum (Y j)) : Enum ((j : Fin n) → Y j) :=
  functions E (List.finRange n) List.mem_finRange

/-- Compare tuples by visiting their indices explicitly. -/
def tupleEq [DecidableEq X] : DecidableEq (Fin n → X) := fun f g =>
  decidable_of_bool ((List.finRange n).all fun i => decide (f i = g i)) (by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    exact funext_iff.symm)

def arrows {Z : Type} [DecidableEq X] (e : Enum X) (v : Enum Z) : Enum (X → Z) :=
  functions (Y := fun _ => Z) (fun _ => v) e.items e.complete

def bits : Enum Bool := ⟨false, [false, true], by intro x; cases x <;> simp⟩

def words (n : ℕ) : Enum (Word n) := tuples (fun _ => bits)

def labels (d l : ℕ) : Enum (Label d l) :=
  letI : DecidableEq (Word l) := tupleEq
  letI : DecidableEq (Fin d → Word l) := tupleEq
  let zs : Enum (Fin d → Word l) := tuples fun _ => words l
  arrows (words l) (arrows (words l) (arrows zs bits))

def tables (d n : ℕ) : Enum (Table d n) :=
  tuples fun j => labels d (j.val + 1)

def boards (d n : ℕ) : Enum (Board d n) :=
  tuples fun j =>
    letI : DecidableEq (Word (j.val + 1)) := tupleEq
    arrows (words (j.val + 1)) (labels d (j.val + 1))

def actions (n : ℕ) (a : Bool) : Enum ((j : Fin n) → Word (obs a j.val) → Bool) :=
  tuples fun j =>
    letI : DecidableEq (Word (obs a j.val)) := tupleEq
    arrows (words (obs a j.val)) bits

def policies (n : ℕ) : Enum (Policy n) where
  first := idle n
  items := bits.items.flatMap fun a => (actions n a).items.map fun f => ⟨a, f⟩
  complete := by
    rintro ⟨a, f⟩
    exact List.mem_flatMap.mpr ⟨a, bits.complete a,
      List.mem_map.mpr ⟨f, (actions n a).complete f, rfl⟩⟩

/-! Use structural lookup and a direct observation bound to keep the evaluator
independent of choice, including in the proof dependencies of its arguments. -/

def fetch : List (Word n) → ℕ → Word n
  | [], _ => zero n
  | z :: _, 0 => z
  | _ :: zs, i + 1 => fetch zs i

theorem fetch_eq (zs : List (Word n)) (i : ℕ) : fetch zs i = zs.getD i (zero n) := by
  induction zs generalizing i with
  | nil => rfl
  | cons z zs ih =>
    cases i with
    | zero => rw [fetch, List.getD_cons_zero]
    | succ i => rw [fetch, List.getD_cons_succ, ih]

def emit (P : Table d n) (x y : Word n) (zs : List (Word n)) : Word n :=
  fun j => P j (trunc x _ j.isLt) (trunc y _ j.isLt)
    fun i => trunc (fetch zs i.val) _ j.isLt

theorem emit_eq (P : Table d n) : emit P = output P := by
  funext x y zs j
  simp only [emit, fetch_eq, output]

theorem observed (a : Bool) (j : Fin n) : obs a j.val ≤ n := by
  cases a
  · exact j.isLt
  · exact Nat.le_of_lt j.isLt

def ticket (P : Table d n) (p : Policy n) : Ticket (Word n) := fun w =>
  let x : Word n := fun j => p.act j (trunc w _ (observed p.side j))
  ⟨p.side, true, d, if p.side then emit P x w else emit P w x⟩

theorem ticket_eq (P : Table d n) (p : Policy n) : ticket P p = register P p := by
  unfold ticket
  rw [emit_eq]
  rfl

abbrev TestPost (W : Type) := Row W → List (Job W) → Bool

def tail (e : Enum W) : ℕ → Job W → List (Job W) → TestPost W → Bool
  | 0, J, S, K => K J.row S
  | r+1, J, S, K =>
    if J.turn = J.side then e.any fun z => tail e r (J.next z) (J :: S) K
    else e.all fun z => tail e r (J.next z) (J :: S) K

theorem tail_iff (e : Enum W) (r : ℕ) (J : Job W) (S : List (Job W))
    {K : TestPost W} {L : Post W} (h : ∀ row jobs, K row jobs = true ↔ L row jobs) :
    tail e r J S K = true ↔ Tail r J S L := by
  induction r generalizing J S with
  | zero => exact h J.row S
  | succ r ih =>
    rw [tail, Tail]
    split <;> simp only [Enum.any_iff, Enum.all_iff, ih]

def play (e : Enum W) (B : List (Ticket W)) (S : List (Job W)) (K : TestPost W) : Bool :=
  (B.all fun f => e.all fun w => tail e (f w).left (f w) S K) &&
  (S.all fun J => tail e J.left J S K)

theorem play_iff (e : Enum W) (B : List (Ticket W)) (S : List (Job W))
    {K : TestPost W} {L : Post W} (h : ∀ row jobs, K row jobs = true ↔ L row jobs) :
    play e B S K = true ↔ Play B S L := by
  simp only [play, Play, Bool.and_eq_true, List.all_eq_true, Enum.all_iff, tail_iff _ _ _ _ h]

def hit (w : Word n) (a b : ℕ) : Bool :=
  (List.finRange n).any fun j => decide (a ≤ j.val) && (decide (j.val < b) && w j)

theorem hit_iff (w : Word n) (a b : ℕ) : hit w a b = true ↔ Hit w a b := by
  simp only [hit, Hit, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]

def check (R : List (Row (Word n))) (a b : ℕ) : Bool :=
  decide (a < b) && (decide (b ≤ n) && R.all fun r => decide (hit r.word a b = r.side))

theorem check_iff (R : List (Row (Word n))) (a b : ℕ) :
    check R a b = true ↔ Check R a b := by
  have row (r : Row (Word n)) : decide (hit r.word a b = r.side) = true ↔
      (Hit r.word a b ↔ r.side = true) := by
    rw [decide_eq_true_eq, Bool.eq_iff_iff, hit_iff]
  simp only [check, Check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, row]

/-- The explicit bound on the next cut follows from the check on inherited rows. -/
def searchCut (R : List (Row (Word n))) (a : ℕ) (K : ℕ → Bool) : Bool :=
  (List.range (n+1)).any fun b => check R a b && K b

theorem searchCut_iff (R : List (Row (Word n))) (a : ℕ)
    {K : ℕ → Bool} {L : ℕ → Prop} (h : ∀ b, K b = true ↔ L b) :
    searchCut R a K = true ↔ ∃ b, Check R a b ∧ L b := by
  simp only [searchCut, List.any_eq_true, List.mem_range, Bool.and_eq_true, check_iff, h]
  exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hc, hk⟩ =>
    ⟨b, Nat.lt_succ_of_le hc.2.1, hc, hk⟩⟩

def win (d : ℕ) {n : ℕ} : ℕ → ℕ → List (Ticket (Word n)) → List (Job (Word n)) →
    List (Row (Word n)) → Bool
  | 0, _, _, _, _ => true
  | k+1, a, B, S, R => (tables d n).all fun P => (policies n).any fun p =>
    play (words n) (ticket P p :: B) S fun r S' =>
      searchCut R a fun b => win d k b (ticket P p :: B) S' (r :: R)

theorem win_iff (d : ℕ) (k a : ℕ) (B : List (Ticket (Word n))) (S : List (Job (Word n)))
    (R : List (Row (Word n))) : win d k a B S R = true ↔ Win d k a B S R := by
  induction k generalizing a B S R with
  | zero => exact iff_true_intro rfl
  | succ k ih =>
    rw [win, Win]
    simp only [Enum.all_iff, Enum.any_iff, ticket_eq]
    refine forall_congr' fun P => exists_congr fun p => ?_
    apply play_iff
    intro r S'
    exact searchCut_iff _ _ fun b => ih b _ _ _

def feedback (F : Board d n) : ℕ → ℕ → List (Ticket (Word n)) →
    List (Job (Word n)) → List (Row (Word n)) → Bool
  | 0, _, _, _, _ => true
  | k+1, a, B, S, R => play (words n) B S fun r S' =>
    (policies n).any fun p => searchCut R a fun b =>
      feedback F k b (ticket (sectionAt F r.word) p :: B) S' (r :: R)

theorem feedback_iff (F : Board d n) (k a : ℕ) (B : List (Ticket (Word n)))
    (S : List (Job (Word n))) (R : List (Row (Word n))) :
    feedback F k a B S R = true ↔ Feedback F k a B S R := by
  induction k generalizing a B S R with
  | zero => exact iff_true_intro rfl
  | succ k ih =>
    rw [feedback, Feedback]
    apply play_iff
    intro r S'
    simp only [Enum.any_iff, ticket_eq]
    exact exists_congr fun p => searchCut_iff _ _ fun b => ih b _ _ _

/-- Test the registration game. -/
def qTest (d k n : ℕ) : Bool := win d (n := n) k k [] [] []

/-- Test the feedback game, starting from the designated all-zero seed. -/
def rwTest (d k n : ℕ) : Bool :=
  (boards d n).all fun F => (policies n).any fun p =>
    feedback F k k [ticket (sectionAt F (zero n)) p] [] []

theorem qTest_iff (d k n : ℕ) : qTest d k n = true ↔ q d k n :=
  win_iff d k k [] [] []

theorem rwTest_iff (d k n : ℕ) : rwTest d k n = true ↔ RWin d k n := by
  simp only [rwTest, RWin, Enum.all_iff, Enum.any_iff, ticket_eq, feedback_iff]

def decideQ (d k n : ℕ) : Decidable (q d k n) :=
  decidable_of_bool _ (qTest_iff d k n)

def decideRW (d k n : ℕ) : Decidable (RWin d k n) :=
  decidable_of_bool _ (rwTest_iff d k n)

end Replay.Verifier
