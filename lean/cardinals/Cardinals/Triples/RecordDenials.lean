module

public import Cardinals.Triples.RecordRollback

/-!
# A denial at a candidate uses the same failure witnesses as the header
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
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

theorem rejection {L K : Slots t (point t B H)} {R : RankTest L r} {N : RankTest K r}
    (same : ∀ (j : Action t (point t B H)) U, Column t (r+1) U → j.Sends (r+1) S U →
      (R.holds U (L.push j (point t S 0) (point t U 0) a) ↔
       N.holds U (K.push j (point t S 0) (point t U 0) p))) :
    R.K.holds S a ↔ N.K.holds S p := by
  constructor
  · rintro no ⟨j,U,b,col,send,yes⟩
    exact no ⟨j,U,b,col,send,(same j U col send).mpr yes⟩
  rintro no ⟨j,U,b,col,send,yes⟩
  exact no ⟨j,U,b,col,send,(same j U col send).mp yes⟩

theorem denials (m : M.Meaning) (ok : M.src.ok (coord t S 0) p)
    (rep : M.Represents (coord t S 0) p a)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z) :
    ((Row.reads t B H hb d).pos.K.holds S ⟪a,z⟫ ↔ M.pos.K.holds S ⟪p,z⟫) ∧
    ((Row.reads t B H hb d).neg.K.holds S ⟪a,z⟫ ↔ M.neg.K.holds S ⟪p,z⟫) := by
  let K := Cell.pairs t k B H hb d h
  have move (j : Action t (point t B H)) (U : V) (col : Column t (1+1+1) U)
      (send : j.Sends (1+1+1) S U) :=
    M.hits m (M.laws.image ok (live_of hb j (send 0 zero_le).1 col.start))
      (M.moved rep j (send 0 zero_le).1 col.start)
      (col.truncate (lt_add_one _).le) (K.push_valid j hz (send 0 zero_le).1 col.start)
  constructor
  · apply rejection
    intro j U col send
    rw [Slots.prod_push,Slots.prod_push]
    exact (move j U col send).1
  apply rejection
  intro j U col send
  rw [Slots.prod_push,Slots.prod_push]
  exact (move j U col send).2

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
