module

public import Cardinals.Triples.LabelMetadata

/-!
# Signed observations on two input labels

A query is encoded as ⟪middle,last,u,v⟫. Store the two answers only
on lower inputs. The default negative answer follows separately from
the action on the left boundary and on the tops of the two inputs.
Transport checks a single present entry against the destination,
allowing an increase at the last coordinate.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def boundary (a : V) := fieldAt a 4

instance boundary_def : ℒₒᵣ-function₁[V] boundary := by
  unfold boundary
  apply DefinableFunction₂.comp (F := fieldAt) <;> infer_instance

def Outside (w a p : V) :=
  leq w (boundary a) (π₁ (π₁ p)) ∨ leq w (boundary a) (π₁ (π₂ p))

instance outside_def : ℒₒᵣ-relation₃[V] Outside := by
  unfold Outside
  apply Definable.or
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₁.comp (F := boundary); infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def Answer (w a i q : V) :=
  (Outside w a (π₂ (π₂ q)) ∧ i = 3) ∨
  (¬Outside w a (π₂ (π₂ q)) ∧ ⟪i,q⟫ ∈ data a)

instance answer_def : ℒₒᵣ-relation₄[V] Answer := by
  unfold Answer
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel₃.comp (P := Outside)
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₁.comp (F := data); infer_instance

def Coherent (w x a : V) :=
  boundary a ∈ carrier w ∧
  ∀ f y, Live w f x y →
    level w (boundary (jump w f x y a)) (zget f (boundary a)) ∧
    (level w (zget f x) y → ∀ i r s u v, (i = 2 ∨ i = 3) →
      (¬Outside w a ⟪u,v⟫) → ⟪i,r,s,u,v⟫ ∈ data a →
      ∀ m n, m ∈ carrier w → n ∈ carrier w → (¬n = unit w) →
      level w (zget f r) m → leq w (zget f s) n →
      Answer w (jump w f x y a) i ⟪m,n,jump w f x y u,jump w f x y v⟫)

set_option maxHeartbeats 900000 in
instance coherent_def : ℒₒᵣ-relation₃[V] Coherent := by
  unfold Coherent
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₁.comp (F := boundary)
      apply DefinableFunction₅.comp (F := jump) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := boundary); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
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
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := unit); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := Answer)
  · infer_instance
  · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₅.comp (F := jump) <;> infer_instance

namespace Filter

variable (d : Filter V)

/-- Subsequent filters may impose shape, monotonicity, and
qualification tests on this same enumeration. -/
def signed : Filter V where
  test w S x a := Coherent w x a ∧ d.test w S x a
  arith := by
    have := d.arith
    apply Definable.and
    · apply DefinableRel₃.comp (P := Coherent) <;> infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

variable {w a i u v : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b x y : Labels (carrier w)} (hb : b.val = base w)

include t in
theorem coherent (ha : d.signed.checked.valid w x a) : Coherent w x a :=
  (d.signed.checked.fields t ha).2.2.1

set_option maxHeartbeats 800000 in
theorem not_lower (ha : (d.signed.labels t hb).valid x a)
    (hu : (d.signed.labels t hb).valid x u) (f : Action t b)
    (le : t.table.le (f.fn x) y) (vy : y ≠ t.table.e)
    (h : leq w (boundary a) (π₁ u)) :
    leq w (boundary ((d.signed.labels t hb).push f x y a))
      (π₁ ((d.signed.labels t hb).push f x y u)) := by
  have live := live_of hb f le vy
  have left := (d.coherent t ha).1
  have right := ((d.signed.checked.valid_iff _ _ _).mp hu).2.1
  have left' := (d.coherent t ((d.signed.labels t hb).push_valid f ha le vy)).1
  have right' := ((d.signed.checked.valid_iff _ _ _).mp
    ((d.signed.labels t hb).push_valid f hu le vy)).2.1
  have l := ((d.coherent t ha).2 _ _ live).1.1
  have r := (d.signed.stable t hu _ _ live).1.2
  rw [lookup t f.allowed.1 left] at l
  rw [lookup t f.allowed.1 right] at r
  have lr := f.map.le ((t.rep.le ⟨_,left⟩ ⟨_,right⟩).mp h)
  exact (t.rep.le ⟨_,left'⟩ ⟨_,right'⟩).mpr
    (t.table.le_trans ((t.rep.le ⟨_,left'⟩ (f.fn ⟨_,left⟩)).mp l)
      (t.table.le_trans lr ((t.rep.le (f.fn ⟨_,right⟩) ⟨_,right'⟩).mp r)))

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
