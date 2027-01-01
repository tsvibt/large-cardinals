module

public import Cardinals.Triples.ClauseRequest

/-!
# The scheduled request cannot be rejected when its parent is selected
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
    {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}

/-- Extract the parent bit from the locked decisions on any realization.
For a nonzero sign tag, use the negative side of the lock. -/
theorem Progress.locked_bit (p : Progress tc tasks f)
    {A : Trial V} {F₀ : Page V} {Q : Condition V m (a+i)}
    (run : Realizes R N Q A D b F₀)
    (keep : (lock N m (a+i) (f i)).holds A D b F₀)
    (fit : fitsAt N c n) (lo : Below (a+i) I) (read : Aligned D n I F₀.names q)
    (chosen : Chosen (positive N a f) z c n I) : bitAt b (slot z) ⟪c,n,F₀.col,q⟫ := by
  have ok := fit.legal lo
  have both := (lock_iff run).mp keep _ ok
  rw [← on_tuple fit lo read,tag_normal]
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    exact both.1 ((p.positive_iff ok).mp (chosen.mpr hz))
  rw [ite_eq_right hz]
  exact both.2 fun hit => hz (chosen.mp ((p.positive_iff ok).mpr hit))

theorem Progress.not_rejected (p : Progress tc tasks f) (size : Enough D N)
    (op : Quant z c u) (fit : fitsAt N c n) (body : IsSemiformula ℒₛₑₜ (n+1) u)
    (lo : Below (a+i) I) (chosen : Chosen (positive N a f) z c n I) :
    ¬Rejected R ar N D C i (f i) (askAt u n I z (a+i)) := by
  rintro ⟨h,k,miss⟩
  have state := (live_iff tc size le_self_add _).mp (p.available i)
  obtain ⟨M,d,b,F₀,W,run,high,path⟩ := state.2.2.2 h (k+1+k)
  have eq : d = D := run.seen.1.1
  subst d
  obtain ⟨q,ready,read⟩ := Aligned.make D n lo run.names
  have hit := p.locked_bit run run.seen.2.2 fit lo read chosen
  obtain ⟨U,front,_⟩ := path.split_at (decision_blocks M.h k)
  obtain ⟨F₁,Y,q',x,next,rest,read',valid,answer⟩ :=
    extract_instance run op fit body front lo ready read hit
  obtain ⟨J,names,same,sat⟩ := realize_request next (fit.body op.lt body) lo read' valid answer
  exact miss M b F₁ Y J next high rest names same sat

/-- The same request is made cofinally often. Each sufficiently late
scheduled address supplies a witness, even beyond a nonstandard bound. -/
theorem Progress.witness (p : Progress tc (schedule (instanceTask a)) f)
    (size : Enough D N) (op : Quant z c u) (fit : fitsAt N c n)
    (body : IsSemiformula ℒₛₑₜ (n+1) u) (chosen : Chosen (positive N a f) z c n I)
    (l : V) : ∃ j ≥ l, Chosen (positive N a f) z u (n+1) (prepend j I) := by
  let i := ⟪⟪u,n,I,z⟫,I+1+l⟫
  have lower : I+1+l ≤ a+i := (le_pair_right _ _).trans le_add_self
  have lo : Below (a+i) I :=
    fun j => ((get_le I j).trans_lt (lt_add_one I)).trans_le (le_self_add.trans lower)
  have ans : Agreed N (a+i+1) (positive N a f) (askAt u n I z (a+i)) ∨
      Rejected R ar N D C i (f i) (askAt u n I z (a+i)) := by
    have hit := p.answer size i
    unfold i at hit
    rw [instanceTask_at] at hit
    exact hit
  exact ⟨a+i,le_add_self.trans lower,
    ask_chosen (ans.resolve_right (p.not_rejected size op fit body lo chosen))⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
