module

public import Cardinals.Triples.NamedInitial

/-!
# Named existential decisions as transportable conditions
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

/-- A test of one new label against parameters taken from the old names.
Its rank and the rule for choosing addresses are fixed before the trial. -/
structure Ask (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s n r : V) where
  args : Args V s n
  six : 5+1 ≤ r
  test : ∀ (A : Trial V) (D _b : V), RankTest ((par A D n).prod A.L) r

namespace Ask
variable (Q : Ask V s n r) {yes : Bool} {g : Word A}

def check (A : Trial V) (D b : V) := Premises.bind (guardedWitness A D n Q.six (Q.test A D b))

/-- In the affirmative case the actual value at the specified address
must work. A rejection must hold as a command, even after transport. -/
def Answer (A : Trial V) (D b T q z : V) (yes : Bool) :=
  if yes then usable A T z ∧ (Q.test A D b).holds T ⟪q,z⟫
  else (Q.check A D b).command.holds T q

theorem send (go : Move A T U g) (small : r < A.h)
    (ok : readyAt A D T n q) (ans : Q.Answer A D b T q z yes) :
    Q.Answer A D b U ((par A D n).push g (point A.t T 0) (point A.t U 0) q)
      (A.L.push g (point A.t T 0) (point A.t U 0) z) yes := by
  cases yes with
  | false => exact go.test (Q.check A D b).command (lt_iff_succ_le.mp small) ok.1 ans
  | true =>
    change usable A T z ∧ (Q.test A D b).holds T ⟪q,z⟫ at ans
    have pairOk := ((par A D n).prod_valid A.L (point A.t T 0) q z).mpr ⟨ok.1,ans.1.1⟩
    have hit := go.test (Q.test A D b) small.le pairOk ans.2
    rw [Slots.prod_push] at hit
    exact ⟨go.label ans.1,hit⟩

theorem answer_iff (col : Column A.t A.h T) (small : r < A.h)
    (ok : readyAt A D T n q) (ans : Q.Answer A D b T q z yes) :
    yes = true ↔ ∃ u, usable A T u ∧ (Q.test A D b).holds T ⟪q,u⟫ := by
  apply result_iff A Q.six (Q.test A D b) small col ok
  cases yes with
  | false => exact ans
  | true => exact ⟨z,ans⟩

def decision (m : V) (yes : Bool) : Condition V m (s+1) where
  holds A D b F₀ := r < A.h ∧ ∃ q, readyAt A D F₀.col n q ∧ Q.args.uses D F₀.names q ∧
    Q.Answer A D b F₀.col q (zget F₀.names s) yes
  carry := by
    intro M D b F₀ F₁ g go seen
    obtain ⟨small,q,ok,read,ans⟩ := seen
    refine ⟨small,_,go.move.tuple ok,Args.send read (go.restrict le_rfl (lt_add_one s).le).names,?_⟩
    rw [go.names s (lt_add_one s)]
    exact Q.send go.move small ok ans

def add (C : Condition V m s) (yes : Bool) : Condition V m (s+1) :=
  (C.more le_rfl (lt_add_one s).le).both (Q.decision m yes)

/-- A negative answer consumes an address as well. Use the first parameter
as a filler, so subsequent requests can have the same arity in both cases. -/
theorem extract (ok : readyAt A D T n q)
    (side : (Q.check A D b).command.holds T q ∨ ∃ z, (Q.check A D b).sat T q z) :
    ∃ yes z, usable A T z ∧ Q.Answer A D b T q z yes := by
  rcases side with no | ⟨z,valid,hit,full⟩
  · have first : 0 < width D n := (_root_.zero_lt_one.trans_le le_add_self).trans_le le_self_add
    exact ⟨false,item q 0,⟨ok.1.2 0 first,ok.2 0 first⟩,no⟩
  have good : A.E.holds T (π₂ ⟪q,z⟫) := full
  rw [pi₂_pair] at good
  exact ⟨true,z,⟨valid,good⟩,⟨valid,good⟩,hit⟩

end Ask

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
