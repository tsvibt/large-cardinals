module

public import Cardinals.Triples.ClauseRecord

/-!
# Simultaneous exact traces on earlier objects, including their later named elements
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {P : V → Prop} {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
    {H₀ : V → V} {req : ∀ d, RequestsAt N s m d (H₀ d)}
def Covered (P : V → Prop) (y j : V) := j < y ∨ ∃ k < y, interp P 1 j k

def Traces (P : V → Prop) (s m D H : V) :=
  ∀ i < m, ∀ I, Parameters s D H i I → ∀ j,
    let yes := evaluate P (formulaOf H i) (depthOf H i) I j
    (interp P 1 j (s+1+i) → yes) ∧ (Covered P (s+1+i) j → yes → interp P 1 j (s+1+i))

theorem Realized.traces
    (real : Realized R ar N D ((initial s m H₀ req).both (separated s m)) P)
    (room : probesFit N) : Traces P s m D (H₀ D) := by
  intro i hi I params j
  let l := I+1+(j+1)
  let t := s+1+m+l
  have hy : s+1+i < t := (add_lt_add_right hi (s+1)).trans_le le_self_add
  have hj : j < t := (lt_add_one j).trans_le (le_add_self.trans le_add_self)
  have lo : Below t I := fun k => ((get_le I k).trans_lt (lt_add_one I)).trans_le
    (le_self_add.trans le_add_self)
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 0
  have view : Seen P N t D b F₀ := eq
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have law := ledger_read M run.ledger hi first second
  obtain ⟨eqCode,out,used⟩ := run.seen.2.1.2 i hi
  have form : formulaOf F₀.codes i = formulaOf (H₀ D) i := by unfold formulaOf; rw [eqCode]
  have dep : depthOf F₀.codes i = depthOf (H₀ D) i := by unfold depthOf; rw [eqCode]
  rw [form,dep,out] at law
  have ok := (run.ledger i hi).1
  rw [dep] at ok
  have al : Aligned D (depthOf (H₀ D) i) I F₀.names (tupleOf F₀.entries i) := by
    refine ⟨ok.1.1,?_⟩
    intro k hk
    rw [params k hk]
    exact used k hk
  have zero := run.seen.2.1.1 0 zero_le
  have read := view.record run room law first zero hj hy (req D i hi).1 lo al
  have old := run.seen.2.2.2 i hi
  refine ⟨fun hit => (read.mp hit).2,fun cov yes => read.mpr ⟨?_,yes⟩⟩
  rcases cov with small | ⟨k,hk,hit⟩
  · exact old j small
  have le := view.downward run room zero hj (hk.trans hy) hit
  have bd := ((raw M).ordered.coherent M.t law.1).1
  exact fun bad => old k hk ((M.t.2.2.2 _ bd _ (top_mem M (run.names j hj).1)
    _ (top_mem M (run.names k (hk.trans hy)).1)).2 bad le)

theorem Realized.forget_cuts
    (real : Realized R ar N D ((initial s m H₀ req).both (separated s m)) P) :
    Realized R ar N D (initial s m H₀ req) P := by
  intro i h k
  obtain ⟨M,b,F₀,Y,run,high,path,view⟩ := real i h k
  exact ⟨M,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
    run.seen.1,run.seen.2.1⟩,high,path,view⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
