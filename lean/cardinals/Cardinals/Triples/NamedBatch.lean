module

public import Cardinals.Triples.NamedTable

/-!
# Two adaptive witnesses, one uniform record reading and an internal sign table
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

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

theorem table_of_query {args : Args V s n} {hi : i < s} {hj : j < s} {yes : Bool}
    (run : Realizes R N (withQuery N C c args hi hj u yes) A D b F₀)
    (path : Chain A.t A.h (cost A.h+1) F₀.col W) :
    ∃ S, Answers N s u (frame D b F₀.col F₀.names) S := by
  have old : Realizes R N C A D b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,
      fun i hi => run.ledger i (hi.trans (lt_add_one m)),
      fun i hi => run.below i (hi.trans (lt_add_one m)),
      fun i hi => run.names i (hi.trans (lt_add_one s)),run.seen.1.1.1⟩
  exact answers old run.seen.1.1.2 path

/-- The three distinguished answers precede all demands, including the
bound u on the other request codes. The table S is internal and can vary
with the realization. The addresses include both new command outputs. -/
theorem table_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ D, RequestsAt N s m D (P D))
    (Q : Ask V (s+1+m) i r) (next : Bool → Ask V (s+1+m+1) j l)
    (ok : allowedCode N c n) (input : Bool → Bool → Args V (s+1+m+1+1) n) :
    ∃ yes second positive,
      let prior := (next yes).add (Q.add (initial s m P req) yes) second
      let names := s+1+m
      let finalState := fun u => withQuery N prior c (input yes second)
        ((lt_add_one names).trans (lt_add_one _)) (lt_add_one (names+1)) u positive
      ∀ u h k, ∃ (A : Trial V) (D b : V) (F₀ : Page V) (W Z Y S : V),
        Realizes R N (finalState u) A D b F₀ ∧ h ≤ A.h ∧
        Chain A.t A.h (cost A.h+1) F₀.col W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
        Chain A.t A.h (blocks A.h k) Z Y ∧
        Answers N (names+1+1) u (frame D b F₀.col F₀.names) S ∧
        ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names (names+1+1))
          ⟪zget F₀.names names,zget F₀.names (names+1)⟫ positive := by
  obtain ⟨yes,second,decided⟩ := Q.twice (initial_open model R ar N s m P req) next
  have test := add_local (add_local (initial_local s m P req) Q yes) (next yes) second
  have hi := (lt_add_one (s+1+m)).trans (lt_add_one _)
  have hj := lt_add_one (s+1+m+1)
  obtain ⟨positive,all⟩ := uniform test decided ok (input yes second) hi hj
  refine ⟨yes,second,positive,?_⟩
  dsimp only
  intro u h k
  obtain ⟨M,D,b,F₀,W,Z,Y,run,high,one,two,spare⟩ := (all u).paths h k
  obtain ⟨S,table⟩ := table_of_query run one
  exact ⟨M,D,b,F₀,W,Z,Y,S,run,high,one,two,spare,table,read hi hj run one two⟩


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
