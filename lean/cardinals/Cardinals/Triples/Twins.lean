module

public import Cardinals.Triples.Positive

/-!
# Indiscernible ordinal heights in an ambient membership structure

The comparison uses only parameters below the first height. It does not
supply a map of the ambient universe or require external well-foundedness.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals

variable {V : Type*} [SetStructure V]

def Twins (κ μ : V) : Prop :=
  ∀ ⦃n⦄ (φ : SetTheorySemisentence (n+1)) (e : Fin n → V),
    (∀ i, e i ∈ κ) → ((V ⊧/(κ :> e) φ) ↔ (V ⊧/(μ :> e) φ))

namespace Twins

open Triples.Iteration
variable {κ μ α p f C : V}

/-- A unique object of the ambient structure specified by the height and one
ordinal parameter. The definition can depend on the object. -/
def Chosen (κ p f : V) :=
  ∃ φ : SetTheorySemisentence 3, ∀ g : V, (V ⊧/![κ,p,g] φ) ↔ g = f

theorem one (h : Twins κ μ) (φ : SetTheorySemisentence 2) (hp : p ∈ κ) :
    (V ⊧/![κ,p] φ) ↔ (V ⊧/![μ,p] φ) :=
  h φ ![p] (Fin.cases hp (fun z => Fin.elim0 z))

theorem two (h : Twins κ μ) (φ : SetTheorySemisentence 3) (hp : p ∈ κ) (ha : α ∈ κ) :
    (V ⊧/![κ,p,α] φ) ↔ (V ⊧/![μ,p,α] φ) :=
  h φ ![p,α] (Fin.cases hp (Fin.cases ha (fun z => Fin.elim0 z)))

theorem three (h : Twins κ μ) (φ : SetTheorySemisentence 4)
    (hp : p ∈ κ) (ha : α ∈ κ) (hf : f ∈ κ) :
    (V ⊧/![κ,p,α,f] φ) ↔ (V ⊧/![μ,p,α,f] φ) :=
  h φ ![p,α,f] (Fin.cases hp (Fin.cases ha (Fin.cases hf (fun z => Fin.elim0 z))))

section Z
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem bounded [ord : IsOrdinal κ] (h : Twins κ μ) (hm : κ ∈ μ)
    (hp : p ∈ κ) (ha : α ∈ κ) (cf : Chosen κ p f) (map : f ∈ κ ^ α) :
    ∃ d ∈ κ, ∀ i ∈ α, f ‘ i ∈ d := by
  obtain ⟨φ,defn⟩ := cf
  by_contra bad
  have step := h.two
    f“k p a. ∃ g, !φ k p g ∧ g ∈ !function.dfn k a ∧
      ¬ (∃ d ∈ k, ∀ i ∈ a, !value.dfn g i ∈ d)” hp ha
  simp at step
  obtain ⟨g,hg,_,ng⟩ := step.mp ⟨f,(defn f).mpr rfl,map,by simpa using bad⟩
  have ne (i : V) (hi : i ∈ α) : g ‘ i ∈ κ := by
    have fi := (Triples.Positive.at_argument map hi).2
    have t := h.three f“k p i y. ∀ g, !φ k p g → !value.dfn g i = y”
      hp (ord.transitive α ha i hi) fi
    simp at t
    have eq := t.mp (fun u hu => by rw [(defn u).mp hu]) g hg
    exact eq.symm ▸ fi
  obtain ⟨i,hi,ni⟩ := ng κ hm
  exact ni (ne i hi)

/-- A club chosen with the height and a smaller parameter meets every
parameter-free definable class that contains the height. -/
theorem club_meets (h : Twins κ μ) (hm : κ ∈ μ) (hp : p ∈ κ)
    (chosen : Chosen κ p C) (club : Club κ C)
    (χ : SetTheorySemisentence 1) (hχ : V ⊧/![κ] χ) :
    ∃ i ∈ C, V ⊧/![i] χ := by
  obtain ⟨φ,defn⟩ := chosen
  by_contra bad
  have step := h.one “k p. ∃ D, !φ k p D ∧ !Club.dfn k D ∧ ∀ i ∈ D, ¬ !χ i” hp
  simp at step
  obtain ⟨D,hd,cd,no⟩ := step.mp
    ⟨C,(defn C).mpr rfl,club,fun i hi yes => bad ⟨i,hi,yes⟩⟩
  have cof : Cofinal κ D := by
    intro i hi
    obtain ⟨j,hj,ij,jc⟩ := club.2.1 i hi
    have point := h.two “k p j. ∀ D, !φ k p D → j ∈ D” hp hj
    simp at point
    exact ⟨j,hj,ij,point.mp (fun u hu => (defn u).mp hu ▸ jc) D hd⟩
  exact no κ (cd.2.2 κ hm ⟨p,hp⟩ cof) hχ

end Z
end Twins
end Cardinals
end
