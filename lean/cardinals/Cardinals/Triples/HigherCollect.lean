module

public import Cardinals.Triples.AmbientSize

/-! Collection for relations defined using arbitrary ambient quantifiers. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

namespace Higher

/-- R has the four arguments (region, parameter, input, output).
Quantifiers in R can range over the entire ambient structure. -/
def collects (R : SetTheorySemisentence 4) : SetTheorySemisentence 1 :=
  “a. ∀ p ∈ a, ∀ b ∈ a, (∀ x ∈ b, ∃ y ∈ a, !R a p x y) →
                        ∃ z ∈ a, ∀ x ∈ b, ∃ y ∈ z, !R a p x y”

def Collection (A : V) (R : SetTheorySemisentence 4) :=
  ∀ p ∈ A, ∀ b ∈ A, (∀ x ∈ b, ∃ y ∈ A, V ⊧/![A,p,x,y] R) →
    ∃ z ∈ A, ∀ x ∈ b, ∃ y ∈ z, V ⊧/![A,p,x,y] R

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem collects_iff (R : SetTheorySemisentence 4) (A : V) :
    (V ⊧/![A] (collects R)) ↔ Collection A R := by simp [collects,Collection]

/-- Move the bound assertion from D back to A, after moving the
individual witnesses forward with their old parameters fixed. -/
theorem collect {A D : V} (h : TwinRegions A D) (R : SetTheorySemisentence 4) :
    Collection A R := by
  intro p hp b hb total
  have test := h.twins “a p b. ∃ z ∈ a, ∀ x ∈ b, ∃ y ∈ z, !R a p x y”
    ![p,b] (Fin.cases hp (Fin.cases hb (fun i => Fin.elim0 i)))
  simp at test
  refine test.mpr ⟨A,h.below,?_⟩
  intro x hx
  obtain ⟨y,hy,hit⟩ := total x hx
  have ox := h.transitive.transitive _ hb x hx
  exact ⟨y,hy,(h.twins.three R hp ox hy).mp hit⟩
end Higher

end Cardinals.Triples
end
