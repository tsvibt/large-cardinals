module

public import Cardinals.Triples.NamedPlan
public import Cardinals.Triples.BoundedPresent

/-!
# One arithmetic parameter for varying full-height trials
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

/-- o codes (height, base column, world). We restrict to H = h. -/
def worldOf (o : V) := tail 2 o
def start (o : V) := π₁ (π₂ o)
def ht (o : V) := π₁ o

instance world_def : ℒₒᵣ-function₁[V] worldOf := tail_def 2
instance start_def : ℒₒᵣ-function₁[V] start := by unfold start; definability
instance ht_def : ℒₒᵣ-function₁[V] ht := by unfold ht; infer_instance

def liveCol (o S : V) :=
  ((GroundCode.edge o (ht o) (start o) S) ∧ (¬(leq (worldOf o) (GroundCode.entry o S 0) (GroundCode.entry
    o (start o) (ht o)))))

instance liveCol_def : ℒₒᵣ-relation[V] liveCol := by
  unfold liveCol
  apply Definable.and
  · apply DefinableRel₄.comp (P := GroundCode.edge)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    · apply DefinableFunction₁.comp (F := start); infer_instance
    infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry)
  · infer_instance
  · apply DefinableFunction₁.comp (F := start); infer_instance
  apply DefinableFunction₁.comp (F := ht); infer_instance

def presentAt (o x n : V) :=
  (∃ Y, ((GroundCode.chain o ((ht o) - 1) n (start o) Y) ∧ (¬(leq (worldOf o) x (GroundCode.entry o Y ((ht
    o) - 1))))))

instance presentAt_def : ℒₒᵣ-relation₃[V] presentAt := by
  unfold presentAt
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₅.comp (P := GroundCode.chain)
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· - ·))
      · apply DefinableFunction₁.comp (F := ht); infer_instance
      infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := start); infer_instance
    infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := (· - ·))
  · apply DefinableFunction₁.comp (F := ht); infer_instance
  infer_instance

def fits (o f r S U : V) :=
  (∀ i, ((i ≤ r) → (level (worldOf o) (zget f (GroundCode.entry o S i)) (GroundCode.entry o U i))))

instance fits_def : ℒₒᵣ-relation₅[V] fits := by
  unfold fits
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))

include t in
theorem liveCol_iff (S : V) : liveCol o S ↔ Available t (ht o) (ht o) (start o) S := by
  rw [liveCol,GroundCode.edge_iff t,GroundCode.entry_eq t,GroundCode.entry_eq t]
  exact ⟨fun h => ⟨le_rfl,fun bad => h.2 ((t.rep.le _ _).mpr bad),h.1⟩,
    fun h => ⟨h.edge,fun bad => h.start ((t.rep.le _ _).mp bad)⟩⟩

include t in
theorem presentAt_iff (x n : V) : presentAt o x n ↔ Present t (ht o) (start o) x n := by
  simp only [presentAt,GroundCode.chain_iff t,GroundCode.entry_eq t]
  rfl

theorem fits_iff {b : Labels (carrier (worldOf o))} (F : Action t b) (r S U : V) :
    fits o (code (worldOf o) F.length F.code) r S U ↔ F.Sends r S U := by
  unfold fits Action.Sends
  simp only [GroundCode.entry_eq t]
  exact forall_congr' fun i => forall_congr' fun _ => by
    unfold coord
    erw [eval_action (w := worldOf o) F (point t S i)]
    exact t.rep.tied _ _

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
