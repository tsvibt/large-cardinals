module

public import Cardinals.Triples.SequenceReflectionGraph
public import Cardinals.Triples.SequenceReflection

/-! From certified obstructions to strong inaccessibility and Mahlo cardinals inside the class. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

/-- All clubs are quantified over in the membership universe in which
this predicate is evaluated. -/
def Mahlo {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (κ : V) : Prop :=
  Inaccessible κ ∧ ∀ D : V, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ Inaccessible y

def mahloDef : SetTheorySemisentence 1 :=
  “k. !Inaccessible.dfn k ∧ ∀ D, !Club.dfn k D →
    ∀ a ∈ k, ∃ y ∈ D, a ∈ y ∧ !Inaccessible.dfn y”

@[simp] theorem mahlo_iff {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (κ : V) :
    (V ⊧/![κ] mahloDef) ↔ Mahlo κ := by simp [mahloDef,Mahlo]

namespace InnerClub

variable {V : Type} [SetStructure V] {C : V → Prop} (c : InnerClub C)

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {L : Twins.ClassOrder V} {κ : World C}
  (cert : ∀ x : V, C x → L.Certified x)

include c cert

/-- Inaccessibility inside the class. Choice is used there for
comparability with the power set in the class. -/
theorem inaccessible (good : L.Good κ.val) : Inaccessible κ := by
  have o := (c.ordinal_iff κ).mp good.1
  refine ⟨o,?_,?_,?_⟩
  · change (ω : World C).val ∈ κ.val
    rw [c.val_omega]
    exact good.2.1
  · intro b hb f hf
    have reg := (good.2.2 b.val hb f.val (cert _ f.property)).1
    have bound : ∃ d ∈ κ.val, ∀ i ∈ b.val, f.val ‘ i ∈ d :=
      Classical.byContradiction fun fail => reg ⟨c.val_function hf,fail⟩
    obtain ⟨d,hd,bd⟩ := bound
    obtain ⟨u,hu,rfl⟩ := c.mem_val.mp hd
    refine ⟨u,hu,?_⟩
    intro i hi
    change (f ‘ i).val ∈ u.val
    rw [← c.val_apply hf hi]
    exact bd _ hi
  intro b hb
  apply (Positive.ordinal_comparison (k := κ) (℘ b)).resolve_left
  rintro ⟨f,hf,inj⟩
  exact (good.2.2 b.val hb f.val (cert _ f.property)).2
    ⟨mem_function_of_mem_function_of_subset (c.val_function hf) (c.val_power b),
      c.val_injective hf inj⟩

theorem inaccessible_of_through {α : V} (hit : L.Through κ.val α) : Inaccessible κ := by
  obtain ⟨R,p,s⟩ := hit
  exact c.inaccessible cert (s _ _ p).1

/-- Every club in the class has arbitrarily large strongly inaccessible
points. Certification is only needed for elements of the class. -/
theorem mahlo (hit : L.Through κ.val κ.val)
    (diagonal : ∀ D : V, L.Certified D → Club κ.val D →
      ∀ a ∈ κ.val, ∃ y ∈ D, a ∈ y ∧ L.Through y y) : Mahlo κ := by
  refine ⟨c.inaccessible_of_through cert hit,?_⟩
  intro D club a ha
  obtain ⟨y,hy,ay,h⟩ := diagonal D.val (cert _ D.property) ((c.club_iff _ _).mpr club) a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.inaccessible_of_through cert h⟩

end InnerClub
end Cardinals.Triples.Construct
end
