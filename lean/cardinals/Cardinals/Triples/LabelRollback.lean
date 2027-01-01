module

public import Cardinals.Triples.LabelMonotone

/-!
# The old lower range

For a record action fixing strictly below the first coordinate, compare
readings only on arguments below the original boundary. This is different
from fixing the whole cell of an input. Tag five is the first coordinate
for a positive cell and the number for a bottom label.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def Old (w S x a : V) :=
  (¬π₁ a = base w) → ∀ f y, Live w f x y → (¬leq w y x) → Fixes w f (fieldAt a 5) →
    ∀ i r s u v, (i = 2 ∨ i = 3) → ⟪y,u⟫ ∈ S → ⟪y,v⟫ ∈ S → (¬Outside w a ⟪u,v⟫) →
      Answer w (jump w f x y a) i ⟪r,s,u,v⟫ →
      Answer w (jump w (code w 0 0) x y a) i ⟪r,s,u,v⟫

set_option maxHeartbeats 500000 in
instance old_def : ℒₒᵣ-relation₄[V] Old := by
  unfold Old
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Fixes)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := fieldAt) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply Definable.or
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Answer)
    · infer_instance
    · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel₄.comp (P := Answer)
  · infer_instance
  · apply DefinableFunction₅.comp (F := jump)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

namespace Filter

variable (d : Filter V)

def restricted : Filter V where
  test w S x a := Old w S x a ∧ d.test w S x a
  arith := by
    have := d.arith
    apply Definable.and
    · apply DefinableRel₄.comp (P := Old) <;> infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

variable {w x y a i u v : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)

include t in
theorem later (ha : d.valid w x a) (hu : d.valid w y u) (high : ¬leq w y x) :
    ⟪y,u⟫ ∈ d.prior w x a := by
  have lt : Earlier w (key ⟪y,u⟫) (key ⟪x,a⟫) := by
    left
    simpa only [key,pi₁_pair] using high
  exact (d.prior_iff t (d.legal_of ha) lt).mpr hu

set_option maxHeartbeats 600000 in
theorem old_range {X Y A : Labels (carrier w)} (j : Action t b)
    (ha : (d.restricted.ordered.signed.checked).valid w X a) (pos : π₁ a ≠ base w)
    (first : fieldAt a 5 = A.val) (fix : t.table.Fix j.fn A)
    (le : t.table.le (j.fn X) Y) (vy : Y ≠ t.table.e)
    (hu : (d.restricted.ordered.signed.checked).valid w Y u) (hv : (d.restricted.ordered.signed.checked).valid w Y v) (low : ¬Outside w a ⟪u,v⟫)
    (tag : i = 2 ∨ i = 3) (r s : V) :
    Answer w ((d.restricted.ordered.signed.labels t hb).push j X Y a) i ⟪r,s,u,v⟫ →
    Answer w ((d.restricted.ordered.signed.labels t hb).extend X Y a) i ⟪r,s,u,v⟫ := by
  by_cases e : leq w Y X
  · intro h
    change Answer w (jump w (code w 0 0) X Y a) i ⟪r,s,u,v⟫
    change Answer w (jump w (code w j.length j.code) X Y a) i ⟪r,s,u,v⟫ at h
    rw [jump,ite_eq_left e] at h ⊢
    exact h
  have old := ((d.restricted.ordered.signed.checked).fields t ha).2.2.2.2.1
  have fx : Fixes w (code w j.length j.code) (fieldAt a 5) := by
    rw [first]
    exact fixes_of j fix
  exact old pos _ _ (live_of hb j le vy) e fx i r s u v tag
    ((d.restricted.ordered.signed.checked).later t ha hu e) ((d.restricted.ordered.signed.checked).later t ha hv e) low

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
