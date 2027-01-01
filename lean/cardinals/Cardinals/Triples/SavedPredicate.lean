module

public import Cardinals.Triples.SavedCompose
public import Cardinals.Triples.OnePairCode

/-!
# A variable fixing cutoff in the one-pair test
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}
    {L K : Slots t b} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

def varying (R : Comparison K) (low : RankTest K 1) (N : RankTest (L.prod K) r)
    (O D p T u : V) : Prop :=
  ∃ n w, Allowed t b n w ∧
    (∀ i < n, cmp q g e (π₁ O) (zget w i)) ∧
    (∀ i ≤ 1, ties q g e (run n g w (coord t (π₂ O) i)) (coord t T i)) ∧
    (¬cmp q g e (coord t T (1+1)) (run n g w (coord t D r))) ∧
    ∀ m j k c, Allowed t b m j → Allowed t b k c →
      (∀ i ∈ s, run k g c i = run m g j (run n g w i)) →
      (¬run m g j (coord t T (1+1)) = e) →
      ∀ X, Column t r X →
        (∀ i ≤ r, ties q g e (run k g c (coord t D i)) (coord t X i)) →
        cmp q g e (run m g j (coord t T 0)) (coord t X 0) →
        ∀ z, K.valid (coord t X 0) z → low.holds X z →
          R.rel (coord t X 0) (K.send m j (coord t T 0) (coord t X 0) u) z →
          ¬N.holds X ⟪L.send k c (coord t (π₂ O) 0) (coord t X 0) p,z⟫

theorem varying_arith (dr : ℒₒᵣ-relation₃ R.rel) (low : RankTest K 1)
    (N : RankTest (L.prod K) r) :
    ℒₒᵣ-relation₅ (varying R low N) := by
  have hk := K.defined
  have ks := K.send_defined
  have ls := L.send_defined
  have dh := low.defined
  have dn := N.defined
  have d : ℒₒᵣ-relation₅ (varying R low N) := by
    unfold varying
    iterate 2 apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t)
        · apply DefinableFunction₁.comp (F := pi₂); infer_instance
        infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    iterate 4 apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₄.comp (F := run) <;> infer_instance
      apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₄.comp (F := run) <;> infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Column t) <;> infer_instance
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := K.valid)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := low.holds) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := R.rel)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₅.comp (F := K.send)
        · infer_instance
        · infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
        infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := N.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₅.comp (F := L.send)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t)
        · apply DefinableFunction₁.comp (F := pi₂); infer_instance
        infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    infer_instance
  exact d

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
