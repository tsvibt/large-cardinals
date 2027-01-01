module

public import Cardinals.Triples.BoundedGraphs

/-!
# Evaluation of terms on simultaneous numerical trials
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

theorem Arithmetic.term (a : d.Arithmetic) (h : d.Matches ρ σ)
    (t : ClosedSemiterm ℒₒᵣ n) {i : M} (hi : d.Rep i (valb σ t)) :
    P.Supports u (fun w => d.value w i = valb (d.value w ∘ ρ) t) := by
  induction t generalizing i with
  | bvar j => exact a.same hi (h j)
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero => exact Rep.zero hi
    | one => exact Rep.one hi
    | add =>
      obtain ⟨j,hj⟩ : ∃ j, d.Rep j (valb σ (v 0)) := d.cover _
      obtain ⟨k,hk⟩ : ∃ k, d.Rep k (valb σ (v 1)) := d.cover _
      have sum := a.add hj hk hi
      refine (((ih 0 hj).and (ih 1 hk)).and sum).imp fun w t => ?_
      exact t.2.trans (congrArg₂ (· + ·) t.1.1 t.1.2)
    | mul =>
      obtain ⟨j,hj⟩ : ∃ j, d.Rep j (valb σ (v 0)) := d.cover _
      obtain ⟨k,hk⟩ : ∃ k, d.Rep k (valb σ (v 1)) := d.cover _
      have prod := a.mul hj hk hi
      refine (((ih 0 hj).and (ih 1 hk)).and prod).imp fun w t => ?_
      exact t.2.trans (congrArg₂ (· * ·) t.1.1 t.1.2)

theorem Arithmetic.atomic (a : d.Arithmetic) (h : d.Matches ρ σ)
    (t r : ClosedSemiterm ℒₒᵣ n) :
    P.Supports u (fun w =>
      (valb (d.value w ∘ ρ) t = valb (d.value w ∘ ρ) r ↔ valb σ t = valb σ r) ∧
      (valb (d.value w ∘ ρ) t < valb (d.value w ∘ ρ) r ↔ valb σ t < valb σ r)) := by
  obtain ⟨i,hi⟩ : ∃ i, d.Rep i (valb σ t) := d.cover _
  obtain ⟨j,hj⟩ : ∃ j, d.Rep j (valb σ r) := d.cover _
  refine (((a.term h t hi).and (a.term h r hj)).and (a.compare hi hj)).imp fun w e => ?_
  rw [← e.1.1,← e.1.2]
  exact e.2

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
