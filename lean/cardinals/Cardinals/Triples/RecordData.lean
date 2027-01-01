module

public import Cardinals.Triples.RecordScreen

/-!
# Field obligations on an unflagged source

The source can refer to already enumerated inputs. No requested
header index, final flags, simultaneous exclusion or admission of
the current record occurs in these requirements.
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
open Plan
variable (M : Layout t k B H hb d h)

structure Fields : Prop where
  strict : ∀ x p, M.src.ok x p → ¬leq w (π₁ (M.template x p)) (base w)
  address : ∀ x p, M.src.ok x p → boundary (M.template x p) ∈ carrier w
  lower : ∀ x p, M.src.ok x p → ¬leq w (coord t (M.head.spine p) 0) (boundary (M.template x p))
  prefixColumn : ∀ x p, M.src.ok x p → Column t k (M.head.spine p)
  prefixField : ∀ x p, M.src.ok x p → Sole (M.template x p) 6 (M.head.spine p)
  origin : ∀ x p, M.src.ok x p → Sole (M.template x p) 5 (coord t (M.head.spine p) 0)
  last : ∀ x p, M.src.ok x p →
    level w (π₁ (M.template x p)) (coord t (M.head.spine p) k)
  metadata : ∀ x p, M.src.ok x p → ∀ i, 4 ≤ π₁ i → i ∈ data (M.template x p) →
    i ≤ cap (size w ((pool t k B H hb d h).prior w x (M.template x p)))
  support : ∀ x p, M.src.ok x p → ∀ i r s u v, (i = 2 ∨ i = 3) →
    ⟪i,r,s,u,v⟫ ∈ data (M.template x p) →
    r ∈ carrier w ∧ s ∈ carrier w ∧ (pool t k B H hb d h).valid w x u ∧
      (pool t k B H hb d h).valid w x v ∧ ¬Outside w (M.template x p) ⟪u,v⟫
  boundary_move : ∀ x p, M.src.ok x p → ∀ f y, Live w f x y →
    level w (boundary (M.template y (M.src.move f p))) (zget f (boundary (M.template x p)))
  same_cell : ∀ x p, M.src.ok x p → ∀ f y, Live w f x y →
    ∀ i ∈ carrier w, (¬leq w i (π₁ (M.template x p))) → Fixes w f i →
      π₁ (M.template y (M.src.move f p)) = π₁ (M.template y (M.src.move (code w 0 0) p)) ∧
      ∀ j, 4 ≤ π₁ j →
        (j ∈ data (M.template y (M.src.move f p)) ↔ j ∈ data (M.template y (M.src.move (code w 0 0) p)))
  transport : ∀ x p, M.src.ok x p → ∀ f y, Live w f x y → level w (zget f x) y →
    ∀ i r s u v, (i = 2 ∨ i = 3) → ⟪i,r,s,u,v⟫ ∈ data (M.template x p) →
    ∀ m n, m ∈ carrier w → n ∈ carrier w → (¬n = unit w) → level w (zget f r) m →
      leq w (zget f s) n →
      Answer w (M.template y (M.src.move f p)) i ⟪m,n,jump w f x y u,jump w f x y v⟫
  increase : ∀ x p, M.src.ok x p → ∀ i r s u v, (i = 2 ∨ i = 3) →
    ⟪i,r,s,u,v⟫ ∈ data (M.template x p) → ∀ a b,
      (pool t k B H hb d h).valid w x a → (pool t k B H hb d h).valid w x b →
      Includes w x u a → Includes w x v b → ⟪i,r,s,a,b⟫ ∈ data (M.template x p)
  old : ∀ x p, M.src.ok x p → ∀ f y, Live w f x y → (¬leq w y x) →
    Fixes w f (coord t (M.head.spine p) 0) →
    ∀ i r s u v, (i = 2 ∨ i = 3) →
      (pool t k B H hb d h).valid w y u → (pool t k B H hb d h).valid w y v →
      ¬Outside w (M.template x p) ⟪u,v⟫ →
      Answer w (M.template y (M.src.move f p)) i ⟪r,s,u,v⟫ →
      Answer w (M.template y (M.src.move (code w 0 0) p)) i ⟪r,s,u,v⟫

end Layout

namespace Plan
variable (M : Plan t k B H hb d h)

abbrev Fields := M.toLayout.Fields

theorem prefix_eq (fields : M.Fields) (ok : M.src.ok x p) :
    Cell.spine (M.template x p) = M.head.spine p :=
  field_eq (fields.prefixField _ _ ok)

theorem origin_eq (fields : M.Fields) (ok : M.src.ok x p) :
    LabelsPA.fieldAt (M.template x p) 5 = coord t (M.head.spine p) 0 :=
  field_eq (fields.origin _ _ ok)

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
