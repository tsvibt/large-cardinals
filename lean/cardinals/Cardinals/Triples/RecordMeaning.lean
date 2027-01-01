module

public import Cardinals.Triples.RecordImages

/-!
# Comparison of source tests with unary and binary observations

All hypotheses concern the proposed data and valid input pairs.
No validity or qualification of the proposed record is required.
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

def query {t : Valid false (graph w) (unit w) (carrier w)} (S z : V) := ⟪coord t S 1,coord t S (1+1),π₁ z,π₂ z⟫

def LowPair {d : LabelsPA.Filter V} (S z : V) :=
  (Ground.low t hb H B d).holds S (π₁ z) ∧ (Ground.low t hb H B d).holds S (π₂ z)

structure Meaning : Prop where
  prefixEq : ∀ x p, M.src.ok x p → Cell.spine (M.template x p) = M.head.spine p
  literal : ∀ S p z, Column t (1+1) S → M.src.ok (coord t S 0) p →
    (Cell.pairs t k B H hb d h).valid (point t S 0) z →
    (M.guard.holds S ⟪p,z⟫ ↔ ¬Outside w (M.template (coord t S 0) p) z ∧ LowPair (hb := hb) (d := d) S z) ∧
    (M.pos.holds S ⟪p,z⟫ ↔ Answer w (M.template (coord t S 0) p) 2 (query (t := t) S z)) ∧
    (M.neg.holds S ⟪p,z⟫ ↔ Answer w (M.template (coord t S 0) p) 3 (query (t := t) S z))

/-- Only positions below the old boundary have to be rolled back.
On a strict cell the boundary is fixed up to ties. -/
structure Return : Prop where
  rollback : ∀ x p, M.src.ok x p → ∀ f y, Live w f x y →
    Fixes w f (coord t (M.head.spine p) 0) →
    (∀ z, (Cell.pairs t k B H hb d h).valid y z → (Outside w (M.template y (M.src.move f p)) z ↔ Outside w (M.template x p) z)) ∧
    (∀ z, (Cell.pairs t k B H hb d h).valid y z → (Outside w (M.template y (M.src.move (code w 0 0) p)) z ↔ Outside w (M.template x p) z)) ∧
    ∀ i r s u v, (i = 2 ∨ i = 3) →
      (Cell.domainAt t k B H hb d h).valid y u → (Cell.domainAt t k B H hb d h).valid y v →
      ¬Outside w (M.template x p) ⟪u,v⟫ →
      Answer w (M.template y (M.src.move f p)) i ⟪r,s,u,v⟫ →
      Answer w (M.template y (M.src.move (code w 0 0) p)) i ⟪r,s,u,v⟫

theorem hits (m : M.Meaning) (ok : M.src.ok (coord t S 0) p)
    (e : M.Shows (coord t S 0) p a) (col : Column t (1+1) S)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z) :
    ((Row.reads t B H hb d).pos.holds S ⟪a,z⟫ ↔ M.pos.holds S ⟪p,z⟫) ∧
    ((Row.reads t B H hb d).neg.holds S ⟪a,z⟫ ↔ M.neg.holds S ⟪p,z⟫) := by
  have law := m.literal S p z col ok hz
  have eq (i : V) (tag : i = 2 ∨ i = 3) :
      Answer w (π₁ ⟪a,z⟫) i (query (t := t) S (π₂ ⟪a,z⟫)) ↔
        Answer w (M.template (coord t S 0) p) i (query (t := t) S z) := by
    rw [pi₁_pair,pi₂_pair]
    exact M.response e tag _
  exact ⟨(eq 2 (.inl rfl)).trans law.2.1.symm,(eq 3 (.inr rfl)).trans law.2.2.symm⟩

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
