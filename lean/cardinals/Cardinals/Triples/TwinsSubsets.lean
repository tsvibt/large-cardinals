module

public import Cardinals.Triples.Twins

/-!
# Indiscernibility with bounded subsets as parameters
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Twins
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

/-- The extra instances beyond ordinal parameters used to rule out an
injection into a power set. All these parameters live in the smaller
region when it is closed under ambient subsets. -/
def WithSubsets (κ μ : V) :=
  ∀ α ∈ κ, ∀ y ⊆ α, ∀ φ : SetTheorySemisentence 3,
    ((V ⊧/![κ,α,y] φ) ↔ (V ⊧/![μ,α,y] φ))

/-- Compare membership in the chosen range at a *set* parameter. To
compare the values, it suffices to test one ordinal bit at a time. -/
theorem no_injection [ord : IsOrdinal κ] (h : Twins κ μ)
    (sub : WithSubsets κ μ) (hm : κ ∈ μ) (ha : α ∈ κ)
    (cf : Chosen κ α f) (map : f ∈ ℘ α ^ κ) (inj : Injective f) : False := by
  obtain ⟨φ,defn⟩ := cf
  have step := h.one
    f“k a. ∃ g, !φ k a g ∧ g ∈ !function.dfn (!power.dfn a) k ∧ !Injective.dfn g” ha
  simp at step
  obtain ⟨g,hg,G,injG⟩ := step.mp ⟨f,(defn f).mpr rfl,map,inj⟩
  have muord : IsOrdinal μ := by
    have same := h IsOrdinal.dfn ![] (fun j => Fin.elim0 j)
    simpa using same.mp (by simpa)
  have agree (i : V) (hi : i ∈ κ) : f ‘ i = g ‘ i := by
    have fsub := mem_power_iff.mp (Triples.Positive.at_argument map hi).2
    have im := muord.transitive κ hm i hi
    have gsub := mem_power_iff.mp (Triples.Positive.at_argument G im).2
    have bit (x : V) (hx : x ∈ α) : x ∈ f ‘ i ↔ x ∈ g ‘ i := by
      have t := h.three f“k a i x. ∃ g, !φ k a g ∧ x ∈ !value.dfn g i”
        ha hi (ord.transitive α ha x hx)
      have u := h.three f“k a i x. ∀ g, !φ k a g → x ∈ !value.dfn g i”
        ha hi (ord.transitive α ha x hx)
      simp at t u
      constructor
      · exact fun fx => u.mp (fun v hv => (defn v).mp hv ▸ fx) g hg
      intro gx
      obtain ⟨v,hv,hx⟩ := t.mpr ⟨g,hg,gx⟩
      exact (defn v).mp hv ▸ hx
    exact mem_ext_iff.mpr (fun x => ⟨fun hx => (bit x (fsub x hx)).mp hx,
      fun hx => (bit x (gsub x hx)).mpr hx⟩)
  obtain ⟨hit,sy⟩ := Triples.Positive.at_argument G hm
  have point := sub α ha (g ‘ κ) (mem_power_iff.mp sy)
    f“k a y. ∃ g, !φ k a g ∧ ∃ i ∈ k, !value.dfn g i = y”
  simp at point
  obtain ⟨v,hv,i,hi,he⟩ := point.mpr ⟨g,hg,κ,hm,rfl⟩
  rw [(defn v).mp hv,agree i hi] at he
  have atI := (Triples.Positive.at_argument G (muord.transitive κ hm i hi)).1
  rw [he] at atI
  exact ne_of_mem hi (injG i κ _ atI hit)

end Cardinals.Twins
end
