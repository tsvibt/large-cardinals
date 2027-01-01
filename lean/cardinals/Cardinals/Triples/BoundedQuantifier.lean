module

public import Cardinals.Triples.BoundedTerms

/-!
# A common trial for a bounded quantifier

When the interpreted existential fails, first select one name
for the search output. Apply the induction hypothesis to that
one name. On each trial every actual witness would make this
output a witness too. No intersection over an unbounded family
of supports is needed.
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

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace Names.Presents.BottomTests
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} {P : Plan M} {u : M} {d : s.BottomTests P u}
local notation "N" => translation.Model V

open FFL.FirstOrder.Semiterm

variable {n : ℕ} {ρ : Fin n → M} {σ : Fin n → translation.Model V}
open Bounded

/-- The finite test is entirely in M. The search code is fixed. -/
def Picks (d : s.BottomTests P u) (pos : Bool) (φ : ArithmeticSemisentence (n+1)) :=
  ∀ b (ρ : Fin n → M), d.bot b → (∀ j, d.bot (ρ j)) →
    ∃ i, d.bot i ∧ P.Supports u (fun w =>
      pick pos ⌜φ⌝ (d.value w b) (matrixToVec (d.value w ∘ ρ)) (d.value w i))

def Agrees (d : s.BottomTests P u) (φ : ArithmeticSemisentence n) :=
  ∀ (ρ : Fin n → M) (σ : Fin n → N), d.Matches ρ σ →
    P.Supports u (fun w => (M ⊧/(d.value w ∘ ρ) φ ↔ N ⊧/σ φ))

variable {φ : ArithmeticSemisentence (n+1)} {b : M} {t : ClosedSemiterm ℒₒᵣ n}

theorem Arithmetic.instance_iff (a : d.Arithmetic) (h : d.Matches ρ σ) (pos : Bool)
    (ih : d.Agrees φ) (hb : d.Rep b (valb σ t))
    {i : M} {x : translation.Model V} (hi : d.Rep i x) :
    P.Supports u (fun w =>
      (d.value w i < d.value w b ∧ signed pos (M ⊧/(d.value w i :> d.value w ∘ ρ) φ)) ↔
      (x < valb σ t ∧ signed pos (N ⊧/(x :> σ) φ))) := by
  refine ((a.compare hi hb).and (ih _ _ (h.cons hi))).imp fun w r => ?_
  have eq : d.value w ∘ (i :> ρ) = (d.value w i :> d.value w ∘ ρ) :=
    Matrix.comp_vecCons _ _ _
  have child := r.2
  rw [eq] at child
  exact and_congr r.1.2 (by rw [child])

theorem Arithmetic.quantifier (a : d.Arithmetic) (h : d.Matches ρ σ)
    (pos : Bool) (t : ClosedSemiterm ℒₒᵣ n) (hφ : ℬ[<, ℒₒᵣ].Closure φ)
    (ih : d.Agrees φ) (ask : d.Picks pos φ) :
    P.Supports u (fun w =>
      (∃ i < valb (d.value w ∘ ρ) t, signed pos (M ⊧/(i :> d.value w ∘ ρ) φ)) ↔
      (∃ x < valb σ t, signed pos (N ⊧/(x :> σ) φ))) := by
  obtain ⟨b,hb⟩ : ∃ b, d.Rep b (valb σ t) := d.cover _
  have term := a.term h t hb
  by_cases yes : ∃ x < valb σ t, signed pos (N ⊧/(x :> σ) φ)
  · obtain ⟨x,hx⟩ := yes
    obtain ⟨i,hi⟩ : ∃ i, d.Rep i x := d.cover x
    refine (term.and (a.instance_iff h pos ih hb hi)).imp fun w r => ?_
    rw [← r.1]
    exact iff_of_true ⟨_,r.2.mpr hx⟩ ⟨_,hx⟩
  obtain ⟨i,ok,selected⟩ := ask b ρ hb.1 (fun j => (h j).1)
  obtain ⟨x,hi⟩ := a.rep ok
  refine ((term.and selected).and (a.instance_iff h pos ih hb hi)).imp fun w r =>
    iff_of_false ?_ yes
  rw [← r.1.1]
  rintro ⟨j,hj,tj⟩
  have actual := r.1.2.2 ⟨j,hj,(hit_iff pos hφ _ _).mpr tj⟩
  exact yes ⟨x,r.2.mp ⟨actual.1,(hit_iff pos hφ _ _).mp actual.2⟩⟩

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
