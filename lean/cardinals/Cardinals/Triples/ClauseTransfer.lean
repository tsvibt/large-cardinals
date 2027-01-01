module

public import Cardinals.Triples.ClauseTemporary

/-!
# Transferring existence back to the original signed decisions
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}

theorem Active.complete_model (act : Active R ar N D C v) (pos : 0 < a) (room : probesFit N) :
    ∃ P : V → Prop, Realized R ar N D C P ∧ Compositional N P ∧
      ∀ x, Tokens.Legal N a x → (P x ↔ Tokens.sat N a v ⟪x,0⟫) := by
  obtain ⟨tc⟩ := act.2.1
  obtain ⟨f,init,p⟩ := iterate tc (schedule (instanceTask a))
    (schedule_def (instanceTask_def _)) act.1 pos act
  have dp := positive_def N a p.defined
  have real := p.realized act.1
  refine ⟨_,real,⟨dp,interp_def dp,real.atoms room,real.booleans,p.quantifiers act.1,
    fun _ _ _ _ _ op fit body chosen => p.witness act.1 op fit body chosen⟩,?_⟩
  intro x legal
  have ok : Tokens.Legal N (a+0) x := by rwa [add_zero]
  simpa only [add_zero,init] using p.positive_iff ok

/-- Add one record, build a fresh model of its signs, and forget the
record. The existential formula was already decided at the old stage. -/
theorem Active.forces_separation (act : Active R ar N D C v) (root : Rooted C)
    (room : probesFit N) (hx : x < a) (lo : Below a I)
    (hu : IsSemiformula ℒₛₑₜ 1 u) (bd : existsCode u+1 ≤ N) :
    Tokens.sat N a v ⟪⟪existsCode u,1,prepend x I⟫,0⟫ := by
  have cost := filter_bound (check_bound bd)
  have allowed : allowedCode N (filterCode u) 1 := ⟨cost,filter_form hu⟩
  obtain ⟨_,w,_,same,next⟩ := act.extend allowed (argsAtOne hx lo)
  obtain ⟨P,real,sat,agree⟩ := next.complete_model (zero_le.trans_lt (lt_add_one a)) room
  have part := real.temporary hx lo (fun M d b F₀ seen => root M d b F₀ seen.1)
    room sat hu cost
  have holds := (sat.separation_iff hu bd x I).mpr ⟨a,part⟩
  have fit : fitsAt N (existsCode u) 1 := ⟨bd,exists_form hu⟩
  have ok := fit.legal (lo.cons hx)
  have ok' := fit.legal ((lo.cons hx).enlarge (lt_add_one a).le)
  exact (same _ ok).1.mpr ((same_sat ok ok' w 0).mpr ((agree _ ok').mp holds))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
