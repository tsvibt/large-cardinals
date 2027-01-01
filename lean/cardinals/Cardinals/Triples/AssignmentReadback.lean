module

public import Cardinals.Triples.AssignmentEmbedding

/-!
# Exact arithmetic and block meanings at nonstandard indices

The matrix code is already bounded by the sentence code. A witness
bounded by *any* numeral image therefore suffices for readback. The
argument uses Δ₁ absoluteness for bounded satisfaction, without
recursing externally on the matrix. The translation and the block
formula both have these meanings in Zermelo set theory.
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

/-- The witness y is the only unbounded part of partial truth. -/
def Witness (x y : M) : Prop :=
  ∃ θ ≤ x, x = qqExs θ ∧ BoundedSatisfied (y ∷ 0) θ

theorem witness_iff (x : M) : Holds syntaxTests.partialTrue x ↔ ∃ y, Witness x y := by
  rw [truth_witness]
  constructor
  · rintro ⟨θ,h,e,y,t⟩
    exact ⟨y,θ,h,e,t⟩
  rintro ⟨y,θ,h,e,t⟩
  exact ⟨θ,h,e,y,t⟩

namespace Names.Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
local notation "N" => translation.Model V

theorem image_ex (θ : M) : s.image a (qqExs θ) = qqExs (s.image a θ) :=
  Bounding.HierarchySymbol.DefinedFunction.sigmaZero_absolute_func (s.embedding a)
    qqExsists_defined qqExsists_defined ![θ]

theorem image_cons (x y : M) : s.image a (x ∷ y) = s.image a x ∷ s.image a y :=
  Bounding.HierarchySymbol.DefinedFunction.sigmaZero_absolute_func (s.embedding a)
    adjoin_defined adjoin_defined ![x,y]

theorem absolute (e θ : M) :
    BoundedSatisfied (s.image a e) (s.image a θ) ↔ BoundedSatisfied e θ :=
  (Bounding.HierarchySymbol.Defined.shigmaOne_absolute (s.embedding a)
    BoundedSatisfied.defined BoundedSatisfied.defined ![e,θ]).symm

theorem witness_absolute (x y : M) :
    Witness (s.image a x) (s.image a y) ↔ Witness x y := by
  unfold Witness
  rw [← s.image_zero a,← s.image_cons]
  constructor
  · rintro ⟨θ,h,e,t⟩
    obtain ⟨u,rfl⟩ := s.initial a h
    rw [← s.image_ex] at e
    exact ⟨u,(s.image_le a _ _).mp h,s.image_injective a e,(s.absolute a _ _).mp t⟩
  rintro ⟨θ,h,e,t⟩
  exact ⟨s.image a θ,(s.image_le a _ _).mpr h,by rw [e,s.image_ex],(s.absolute a _ _).mpr t⟩

/-- Exact criterion for a witness in the initial segment. No cofinality
or standardness assumption on either model is needed. -/
theorem bounded_readback (x : M) : Holds syntaxTests.partialTrue x ↔
    ∃ b : M, ∃ y ≤ s.image a b, Witness (s.image a x) y := by
  rw [witness_iff]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y,s.image a y,le_rfl,(s.witness_absolute a _ _).mpr h⟩
  rintro ⟨b,y,h,t⟩
  obtain ⟨u,rfl⟩ := s.initial a h
  exact ⟨u,(s.witness_absolute a _ _).mp t⟩

theorem assertion_iff (x e : M) :
    A.sat e (application assertion x) ↔ ∃ y : N, Witness (s.image a x) y := by
  rw [s.application_iff a,← witness_iff]
  have h := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := syntaxTests.partialTrue.val) (x := s.image a x)
  rw [Triples.Internal.same] at h
  exact h

/-- A failed block supplies a particular ordinal above which no suitable
inaccessible exists. Its block count is the actual interpreted numeral. -/
theorem block_iff (n e : M) :
    A.sat e (application blockFormula n) ↔
      ∀ z : V, IsOrdinal z → ∃ k : V, z ∈ k ∧ Iteration.Inaccessible k ∧
        k ∈ Iteration.blocks (s.number a n) k := by
  rw [s.application_iff a]
  simp [blockFormula,Locality.unbounded,Iteration.Good,s.number_mem a]
  constructor
  · intro h z hz
    obtain ⟨k,hk,_,ik,t⟩ := h z hz
    exact ⟨k,hk,ik,t⟩
  intro h z hz
  obtain ⟨k,hk,ik,t⟩ := h z hz
  exact ⟨k,hk,ik.1,ik,t⟩

end Names.Presents

end Cardinals.Triples.Selection
end
