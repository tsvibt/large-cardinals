module

public import Cardinals.Triples.TupleFields

/-!
# Exactly two binary relation tables suffice

Recover the two argument positions from each internal vector.
Projection pulls the positive test, negative test and both of their
rejections back from the binary pair of labels.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection

def side (F : Signs (L.prod L) (1+1)) (j S a : V) :=
  (j = 0 ∧ F.pos.holds S a) ∨ (j = 1 ∧ F.neg.holds S a)

theorem side_def (F : Signs (L.prod L) (1+1)) : ℒₒᵣ-relation₃ (side F) := by
  have := F.pos.defined
  have := F.neg.defined
  unfold side
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel.comp (P := F.pos.holds) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply DefinableRel.comp (P := F.neg.holds) <;> infer_instance

def dispatch (F G : Signs (L.prod L) (1+1)) (R j S a : V) :=
  (R = 0 ∧ side F j S a) ∨ (R = 1 ∧ side G j S a)

theorem dispatch_def (F G : Signs (L.prod L) (1+1)) : ℒₒᵣ-relation₄ (dispatch F G) := by
  have := side_def F
  have := side_def G
  unfold dispatch
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel₃.comp (P := side F) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply DefinableRel₃.comp (P := side G) <;> infer_instance

/-- The key is ⟪depth,⟪arity,relation,vector⟫,sign⟫. -/
def answers (F G : Signs (L.prod L) (1+1)) (u S a : V) :=
  dispatch F G (π₁ (π₂ (π₁ (π₂ u)))) (π₂ (π₂ u)) S
    (argsAt (π₁ u) (π₂ (π₂ (π₁ (π₂ u)))) a)

theorem answers_def (F G : Signs (L.prod L) (1+1)) : ℒₒᵣ-relation₃ (answers F G) := by
  have := dispatch_def F G
  unfold answers
  apply DefinableRel₄.comp (P := dispatch F G)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  apply DefinableFunction₃.comp (F := argsAt)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

variable {E : RankTest L r} {le : r ≤ h}
    {F G : Signs (L.prod L) (1+1)} {R : V}

theorem decode_atom (size : Enough D N)
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (hr : (ℒₛₑₜ).IsRel k R) (hv : IsSemitermVec ℒₛₑₜ k n v) (fit : ⟪k,R,v⟫ ≤ N) :
    ∃ Y : Signs (domain L (width D n)) (1+1), Safe ((allTest E (width D n)).raise le) Y (0+1) ∧
      (∀ S a, answers F G ⟪n,⟪k,R,v⟫,0⟫ S a ↔ Y.pos.holds S a) ∧
      (∀ S a, answers F G ⟪n,⟪k,R,v⟫,1⟫ S a ↔ Y.neg.holds S a) := by
  have h0 : (0 : V) < k := by rw [(Names.rels hr).1]; simp
  have h1 : (1 : V) < k := by rw [(Names.rels hr).1]; simp
  have l := position_lt (hv.nth h0) (size k R v fit).1
  have r := position_lt (hv.nth h1) (size k R v fit).2
  rcases (Names.rels hr).2 with rfl | rfl
  · refine ⟨_,on_arguments f l r,?_,?_⟩
    · intro S a
      change _ ↔ F.pos.holds S (argsAt n v a)
      simp [answers,dispatch,side]
    intro S a
    change _ ↔ F.neg.holds S (argsAt n v a)
    simp [answers,dispatch,side]
  refine ⟨_,on_arguments g l r,?_,?_⟩
  · intro S a
    change _ ↔ G.pos.holds S (argsAt n v a)
    simp [answers,dispatch,side]
  intro S a
  change _ ↔ G.neg.holds S (argsAt n v a)
  simp [answers,dispatch,side]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
