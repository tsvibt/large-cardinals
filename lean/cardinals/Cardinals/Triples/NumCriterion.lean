module

public import Cardinals.Triples.NumVector

/-!
# A single ternary numerical test suffices for reflection
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}

open FFL.FirstOrder.Semiterm Selection.Bounded
variable {n : ℕ}

theorem vacant_iff (pos : Bool) {φ : ArithmeticSemisentence (n+1)}
    (hp : ℬ[<, ℒₒᵣ].Closure φ) (v : Fin n → V) (b : V) :
    vacant ⟪if pos then 0 else 1,⟪⌜φ⌝,matrixToVec v⟫⟫ b ↔
      ¬∃ i < b, Selection.Bounded.signed pos (V ⊧/(i :> v) φ) := by
  unfold vacant
  apply not_congr
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases pos
  · simpa using Selection.Bounded.hit_iff false hp v i
  · simpa using Selection.Bounded.hit_iff true hp v i

variable (wide : Along P s L) (sections : A.Sections L)
include wide sections

theorem searches_of_sections (pos : Bool) {φ : ArithmeticSemisentence (n+1)}
    (hp : ℬ[<, ℒₒᵣ].Closure φ) : A.SearchTrace L pos φ := by
  intro σ
  let tag : V := if pos then 0 else 1
  let y := ⟪A.image tag,⟪A.image ⌜φ⌝,matrixToVec σ⟫⟫
  obtain ⟨R,d,h⟩ := sections y
  refine A.coded_of_def (fun b => R 0 b) (by definability) ?_
  intro b
  have t := h 0 b
  rw [Omega.Internal.val_zero] at t
  refine t.trans (eventually_congr ?_)
  have g := A.graphs_of_sections wide sections
  refine ((A.packed wide g ⌜φ⌝ tag σ).and (A.project_zero wide)).mono ?_
  rintro G ⟨e,k⟩
  change A.project G y = _ at e
  rw [e,k,query_zero]
  exact vacant_iff pos hp _ _

theorem traces_of_sections [L.NeBot] (φ : Reflection.Predicate) : A.Traces φ :=
  ⟨L,inferInstance,wide,A.graphs_of_sections wide sections,
    fun _ h => A.searches_of_sections wide sections _ h⟩

end ArithmeticModel

/-- The numerical predicate is fixed before selecting a model or a filter. -/
def SectionSupply (m : V) :=
  ∃ N ≥ m, ∃ s ≥ m, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
    ∃ A : ArithmeticModel N s a P S, ∃ _ : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
      ∃ L : Filter (Page V), L.NeBot ∧ ArithmeticModel.Along P s L ∧ A.Sections L

theorem lower_of_sections
    (sections : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      Large k → B↓[ℒₒᵣ] ⊧ F → ∀ m : B, SectionSupply m) : 𝗣𝗔 ⊢ F 🡒 zReflection := by
  apply lower_of_traces
  intro B _ _ k big f m
  obtain ⟨N,hN,s,hs,a,P,S,A,_,L,_,wide,h⟩ := sections B k big f m
  exact ⟨N,hN,s,hs,a,P,S,A,inferInstance,A.traces_of_sections wide h _⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
