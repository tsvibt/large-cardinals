module

public import Cardinals.Triples.RecordResult
public import Cardinals.Triples.OnePairSelection

/-!
# Rejection excludes all shorter visible images

An image of a prefix can use different representatives from a full
image. Transfer once by the identity action between the tied columns.
Composition identifies the resulting slot with the full image slot.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = LabelsPA.base w} {d : LabelsPA.Filter V}

theorem deny_image {L : Slots t (point t B H)} (A : RankTest L r)
    (col : Column t (r+1) S) (ok : L.valid (point t S 0) a)
    (no : A.K.holds S a) (j : Action t (point t B H))
    (vis : j.fn (point t S (r+1)) ≠ t.table.e)
    (dst : Column t r U) (send : j.Sends r S U) :
    ¬A.holds U (L.push j (point t S 0) (point t U 0) a) := by
  intro yes
  obtain ⟨Y,full,through⟩ := j.image col vis
  have tie : (Action.unit t (point t B H)).Sends r U Y := by
    intro i hi
    rw [Action.unit_apply]
    exact t.table.tie_trans (t.table.tie_symm (send i hi))
      (through i (hi.trans (lt_add_one r).le))
  have le := (send 0 zero_le).1
  have good := L.push_valid j ok le dst.start
  have uy : t.table.le (point t U 0) (point t Y 0) := by simpa using (tie 0 zero_le).1
  have step := A.image dst (full.truncate (lt_add_one r).le) good _ tie yes
  apply no
  refine ⟨j,Y,0,full,through,?_⟩
  change A.holds Y (L.push j (point t S 0) (point t Y 0) a)
  rw [← L.extend_push j ok le dst.start uy full.start]
  exact step

end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
