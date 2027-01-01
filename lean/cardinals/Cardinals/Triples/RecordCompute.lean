module

public import Cardinals.Triples.RecordRead

/-!
# From a raw layout to a unique positive label

The two rank-two readings and the guard are now computed. There is
no separate semantic correctness hypothesis about them.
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
namespace Layout
variable (M : Layout t k B H hb d h)

open Plan

def compile (fields : M.Fields) : Plan t k B H hb d h where
  toLayout := M
  guard := (M.rangeTest fields).both M.lowTest
  pos := M.readTest fields (.inl rfl)
  neg := M.readTest fields (.inr rfl)

theorem meaning (fields : M.Fields) : (M.compile fields).Meaning where
  prefixEq := fun _ _ ok => field_eq (fields.prefixField _ _ ok)
  literal := by
    intro S p z _ _ _
    change ((M.inRange S ⟪p,z⟫ ∧ LowPair (hb := hb) (d := d) S (π₂ ⟪p,z⟫)) ↔ _) ∧
      (M.sees 2 S ⟪p,z⟫ ↔ _) ∧ (M.sees 3 S ⟪p,z⟫ ↔ _)
    simp only [inRange,sees,pi₁_pair,pi₂_pair]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem ready (fields : M.Fields) (extra : (M.compile fields).Extra) :
    (M.compile fields).Ready := ⟨fields,M.meaning fields,extra⟩

variable (L : Layout t k B H hb (plain V) h)

theorem ready_plain (data : L.Fields) : (L.compile data).Ready :=
  plain_ready _ data (L.meaning data)

theorem unique_plain (data : L.Fields) (ok : L.src.ok x p) :
    ∃! a, (pool t k B H hb (plain V) h).valid w x a ∧ (L.compile data).Represents x p a :=
  (L.compile data).unique (L.ready_plain data) ok

end Layout
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
