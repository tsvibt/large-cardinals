module

public import Cardinals.Triples.SelectInsert

/-!
# A single old collecting row for all ambient subsets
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

variable {P : V → Prop} {t : V}

/-- The collector is chosen before t. There is no restriction on t. -/
def OldCollectors (P : V → Prop) (a : V) :=
  ∀ x, interp P 0 x a → ∃ r, interp P 0 r a ∧ Collect P x r

namespace Profile

theorem WireData.steps (data : WireData P N s) (sat : Compositional N P)
    (rows : OldRows P (s+1)) (old : interp P 0 x (s+1)) :
    ∃ u v y, interp P 0 y (s+1) ∧ Steps P x u v y := by
  obtain ⟨u,hu,xu,nu⟩ := rows x old
  obtain ⟨v,hv,uv,nv⟩ := rows u hu
  obtain ⟨y,hy,vy,ny⟩ := rows v hv
  obtain ⟨_,D,_,real⟩ := data.selected
  have root : Rooted (cutCondition s) := fun _ _ _ _ h => h.1 0 zero_le
  exact ⟨u,v,y,hy,xu,uv,vy,real.high_row root sat data.room data.bound nu,
    real.high_row root sat data.room data.bound nv,real.high_row root sat data.room data.bound ny⟩

theorem WireData.collectors (data : WireData P N s) (sat : Compositional N P)
    (ranges : RangeRows P (s+1)) (rows : OldRows P (s+1)) (cost : lowCode+(1+1+1) ≤ N) :
    OldCollectors P (s+1) := by
  intro x old
  obtain ⟨u,v,y,hy,steps⟩ := data.steps sat rows old
  obtain ⟨r,hr,all⟩ := ranges y hy
  obtain ⟨_,D,size,real⟩ := data.selected
  refine ⟨r,hr,fun t => ?_⟩
  let l := x+1+(u+1)+(v+1)+(y+1)+(t+1)
  let a := s+1+1+1+l
  have ht : t < a := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  have iy : y < a := (lt_add_one _).trans_le (le_add_self.trans (le_self_add.trans le_add_self))
  have iv : v < a := (lt_add_one _).trans_le
    (le_add_self.trans (le_self_add.trans (le_self_add.trans le_add_self)))
  have before : x+1+(u+1) ≤ a :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_add_self))
  have ix : x < a := (lt_add_one _).trans_le (le_self_add.trans before)
  have iu : u < a := (lt_add_one _).trans_le (le_add_self.trans before)
  obtain ⟨z,low,hit⟩ := real.low_copy_at size sat data.room data.bound cost ix iu iv iy ht steps
  exact ⟨z,all _ low,hit⟩

end Profile

theorem OldCollectors.subsets (env : OldCollectors P a) (old : interp P 0 x a) :
    ∃ r, interp P 0 r a ∧ ∀ t, Subrow P t x → ∃ z, interp P 1 z r ∧ SameRow P z t := by
  obtain ⟨r,hr,all⟩ := env x old
  refine ⟨r,hr,fun t sub => ?_⟩
  obtain ⟨z,hz,meet⟩ := all t
  exact ⟨z,hz,fun j => (meet j).trans (and_iff_right_of_imp (sub j))⟩

theorem OldCollectors.restrict (env : OldCollectors P a) (reg : Regions P s a d)
    (old : interp P 0 x a) (sub : Subrow P t x) : ∃ z, interp P 0 z a ∧ SameRow P z t := by
  obtain ⟨r,hr,all⟩ := env.subsets old
  obtain ⟨z,hit,same⟩ := all t sub
  exact ⟨z,reg.closed z r hit hr,same⟩

theorem OldCollectors.filter (env : OldCollectors P a) (reg : Regions P s a d)
    {Q : V → Prop} (cut : Cuts (interp P 1) Q) (old : interp P 0 x a) :
    ∃ z, interp P 0 z a ∧ ∀ i, interp P 1 i z ↔ interp P 1 i x ∧ Q i := by
  obtain ⟨t,hit⟩ := cut x
  obtain ⟨z,hz,same⟩ := env.restrict reg old (t := t) (fun i h => ((hit i).mp h).1)
  exact ⟨z,hz,fun i => (same i).trans (hit i)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
