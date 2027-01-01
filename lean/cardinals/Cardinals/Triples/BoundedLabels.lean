module

public import Cardinals.Triples.BoundedRecords

/-!
# Order on numerical names from the bottom labels

Only positive readings for comparisons of the actual labels are
needed. The bottom of the quotient is exactly the internal ω,
and a bottom label cannot be lost under bisimulation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {u : M}
    {U : Names M} {R : M → M → M → Prop} {p : L.rows.Naming U R}

namespace Rows.Naming

structure Numbers (p : L.rows.Naming U R) (P : Plan M) (u : M) where
  tri : ∀ i j : N, i < j ∨ i = j ∨ j < i
  nameDef : ℒₒᵣ-predicate p.bot
  value : M → M → M
  valueDef : ℒₒᵣ-function₂ value
  origin : ∀ x, p.bot x → p.label x = L.zero → P.ReadsAs u value 0 x
  next : ∀ x y, p.bot x → p.bot y → p.label y = L.next (p.label x) →
    P.Supports u (fun w => value w y = value w x + 1)
  same : ∀ x y, p.bot x → p.bot y → p.label x = p.label y →
    P.Supports u (fun w => value w x = value w y)
  lt : ∀ x y, p.bot x → p.bot y → ∀ i j, D.qnumber (p.label x) = some i →
    D.qnumber (p.label y) = some j → i < j →
    P.Supports u (fun w => value w x < value w y)

namespace Numbers
variable {P : Plan M} (n : p.Numbers P u) (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]

def tests (n : p.Numbers P u) (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭] :
    (p.presents h).BottomTests P u :=
  p.tests ind h n.tri P u n.nameDef n.value n.valueDef n.origin n.next

omit [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem bottom_value {i : M} (hi : p.bot i) :
    (p.presents h).view i = (L.bottom ind).val h (p.label i) hi.2 := by
  rw [(p.presents h).view_eq hi.1]
  exact p.value_eq h hi.1

theorem ordered : (n.tests ind h).Ordered := by
  constructor
  · intro i hi
    exact ((L.bottom ind).omega_iff h _).mpr ⟨_,hi.2,bottom_value ind h hi⟩
  · intro i j x hi hj
    apply n.same _ _ hi.1 hj.1
    apply LabelData.Cells.injective ind h n.tri hi.1.2 hj.1.2
    exact ((bottom_value ind h hi.1).symm.trans hi.2).trans
      (hj.2.symm.trans (bottom_value ind h hj.1))
  intro i j x y hi hj lt
  obtain ⟨a,ha⟩ := (D.bottom_iff (p.label i)).mp hi.1.2
  obtain ⟨b,hb⟩ := (D.bottom_iff (p.label j)).mp hj.1.2
  apply n.lt _ _ hi.1 hj.1 a b ha hb
  apply (LabelData.Cells.order ind h n.tri ha hb).mp
  have mem := (Omega.Internal.lt_iff _ _).mp lt
  rw [← hi.2,← hj.2,bottom_value ind h hi.1,bottom_value ind h hj.1] at mem
  exact mem

end Numbers
end Rows.Naming

end Cardinals.Triples.Selection
end
