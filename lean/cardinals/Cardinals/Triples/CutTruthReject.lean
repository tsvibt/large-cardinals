module

public import Cardinals.Triples.CutTruthTest

/-!
# Uniform arithmetic interpretation of rejection by allowed images
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

/-- Arithmetic versions of Allowed and Sends, with the table varying. -/
def allowedAt (w n a : M) :=
  ValidWord (carrier w) a n ∧ ∀ x ∈ carrier w,
    cmp false (Bounded.Store.GroundCode.graph w) (Bounded.Store.GroundCode.unit w) x (entry w (base w) (π₁ w)) →
    ties false (Bounded.Store.GroundCode.graph w) (Bounded.Store.GroundCode.unit w) (Code.Internal.run n (Bounded.Store.GroundCode.graph w) a x) x

theorem allowed_def : ℒₒᵣ-relation₃[M] allowedAt := by
  unfold allowedAt
  apply Definable.and
  · apply DefinableRel₃.comp (P := ValidWord)
    · apply DefinableFunction₁.comp (F := carrier); infer_instance
    all_goals infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := cmp false)
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.unit); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := base); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel₄.comp (P := ties false)
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.unit); infer_instance
  · apply DefinableFunction₄.comp (F := Code.Internal.run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
    all_goals infer_instance
  infer_instance

def reaches (r w n a S U : M) :=
  ∀ i ≤ r, ties false (Bounded.Store.GroundCode.graph w) (Bounded.Store.GroundCode.unit w) (Code.Internal.run n (Bounded.Store.GroundCode.graph w) a (entry w S i)) (entry w U i)

theorem reaches_def (r : M) : ℒₒᵣ-relation₅ (reaches r) := by
  unfold reaches
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := ties false)
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.unit); infer_instance
  · apply DefinableFunction₄.comp (F := Code.Internal.run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := entry) <;> infer_instance

theorem permitted (t : Good w) : allowedAt w n a ↔ Allowed t (root t) n a := by
  simp only [allowedAt,entry_eq t]
  rfl

theorem reaches_iff (t : Good w) (f : Action t (root t)) :
    reaches r w f.length f.code S U ↔ f.Sends r S U := by
  simp only [reaches,entry_eq t]
  constructor
  · exact fun v i hi => (t.rep.tied (f.fn (point t S i)) (point t U i)).mp (v i hi)
  exact fun v i hi => (t.rep.tied (f.fn (point t S i)) (point t U i)).mpr (v i hi)

namespace Test

def rejects (P : Test M) (w S x : M) :=
  ¬∃ n a U, allowedAt w n a ∧ column w (P.rank+1) U ∧
    reaches (P.rank+1) w n a S U ∧ P.eval w U x

theorem rejects_def (P : Test M) : ℒₒᵣ-relation₃ P.rejects := by
  have := P.ar
  have := allowed_def (M := M)
  have := reaches_def (P.rank+1)
  unfold rejects
  apply Definable.not
  iterate 3 apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := allowedAt) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := column) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := reaches (P.rank+1)) <;> infer_instance
  apply DefinableRel₃.comp (P := P.eval) <;> infer_instance

theorem rejects_iff (P : Test M) (t : Good w) :
    P.rejects w S x ↔ (P.view t).K.holds S x := by
  apply not_congr
  constructor
  · rintro ⟨n,a,U,ok,c,d,h⟩
    let f : Action t (root t) := ⟨n,a,(permitted t).mp ok⟩
    exact ⟨f,U,0,(column_iff t _ _).mp c,(reaches_iff t f).mp d,h⟩
  rintro ⟨f,U,_,c,d,h⟩
  exact ⟨_,_,U,(permitted t).mpr f.allowed,(column_iff t _ _).mpr c,(reaches_iff t f).mpr d,h⟩

def reject (P : Test M) : Test M where
  rank := P.rank+1
  eval := P.rejects
  ar := P.rejects_def
  image := by
    intro w S U x t c d f s h
    exact (P.rejects_iff t).mpr ((P.view t).K.image c d (a := x) trivial f s
      ((P.rejects_iff t).mp h))
  grow := by
    intro w S U x t c d r h
    exact (P.rejects_iff t).mpr ((P.view t).K.grow c d (a := x) trivial r
      ((P.rejects_iff t).mp h))

end Test

end Cardinals.Triples.Selection.CutTruth
end
