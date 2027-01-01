module

public import Cardinals.Triples.Twins

/-!
# Selection in a definable class with well-ordered initial segments
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Twins
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

/-- Each certified object lies in some certified set-sized initial
segment. Only internal subsets of the segment need have minima.
Neither a class well-order of V nor ambient Replacement is required. -/
structure ClassOrder (V : Type*) [SetStructure V] where
  cert : SetTheorySemisentence 1
  lt : SetTheorySemisentence 2
  connected : ∀ x y : V, (V ⊧/![x] cert) → (V ⊧/![y] cert) →
    (V ⊧/![x,y] lt) ∨ x = y ∨ (V ⊧/![y,x] lt)
  initial : ∀ x : V, (V ⊧/![x] cert) → ∃ I : V, x ∈ I ∧
    (∀ y ∈ I, V ⊧/![y] cert) ∧
    (∀ y ∈ I, ∀ z : V, (V ⊧/![z] cert) → (V ⊧/![z,y] lt) → z ∈ I) ∧
    ∀ A ⊆ I, IsNonempty A → ∃ y ∈ A, ∀ z ∈ A, ¬ (V ⊧/![z,y] lt)

namespace ClassOrder

variable (L : ClassOrder V)

def Certified (f : V) := V ⊧/![f] L.cert

def first (ψ : SetTheorySemisentence 3) : SetTheorySemisentence 3 :=
  “k p y. !L.cert y ∧ !ψ k p y ∧
    ∀ z, !L.cert z → !ψ k p z → ¬ !L.lt z y”

theorem select (ψ : SetTheorySemisentence 3)
    (ex : ∃ x : V, L.Certified x ∧ (V ⊧/![κ,p,x] ψ)) :
    ∃ y : V, L.Certified y ∧ (V ⊧/![κ,p,y] ψ) ∧ Chosen κ p y := by
  obtain ⟨x,cx,hx⟩ := ex
  obtain ⟨I,xi,ci,closed,minI⟩ := L.initial x cx
  have defn : ℒₛₑₜ-predicate (fun z : V => V ⊧/![κ,p,z] ψ) := by
    use (Rew.embSubsts ![&κ,&p,#0]) ▹ ψ
    intro v
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
  obtain ⟨A,mem⟩ := separation_exists I _ defn
  obtain ⟨y,hy,minimal⟩ := minI A (fun z hz => ((mem z).mp hz).1) ⟨x,(mem x).mpr ⟨xi,hx⟩⟩
  obtain ⟨yi,good⟩ := (mem y).mp hy
  have cy := ci y yi
  have firstY (z : V) (cz : V ⊧/![z] L.cert) (hz : V ⊧/![κ,p,z] ψ) (lt : V ⊧/![z,y] L.lt) :
      False := minimal z ((mem z).mpr ⟨closed y yi z cz lt,hz⟩) lt
  refine ⟨y,cy,good,L.first ψ,fun z => ?_⟩
  simp [first]
  constructor
  · rintro ⟨cz,hz,firstZ⟩
    rcases L.connected z y cz cy with lt | eq | gt
    · exact (firstY z cz hz lt).elim
    · exact eq
    · exact (firstZ y cy good gt).elim
  rintro rfl
  exact ⟨cy,good,firstY⟩

end ClassOrder

end Cardinals.Twins
end
