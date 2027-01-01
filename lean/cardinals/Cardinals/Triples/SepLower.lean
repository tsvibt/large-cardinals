module

public import Cardinals.Triples.SepExchange

/-!
# Uniform Separation for every internal matrix on the quotient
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

namespace Profile.Matrix

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

open FFL.FirstOrder.SetTheory

/-- The input matrix is in the set language. There is no translation or
representative-invariance hypothesis on the matrix, or bound on I. -/
def Separates (N : V) (E : V → V → Prop) (S : V → V → V → Prop) :=
  ∀ c, IsSemiformula ℒₛₑₜ 1 c → c+1 ≤ N → ∀ I x, Good E x →
    ∃ y, Good E y ∧ ∀ i, Member E i y ↔ Member E i x ∧ S c 1 (prepend i I)

theorem separates_of_cuts (w : Profile.World E) (dE : ℒₒᵣ-relation E) (truth : Truth N E S)
    (cuts : ∀ c, IsSemiformula ℒₛₑₜ 1 c → c+1 ≤ N → ∀ I, Cuts E (fun i => S c 1 (prepend i I))) :
    Separates N E S := by
  intro c sf bd I x hx
  obtain ⟨y,hy⟩ := cuts c sf bd I x
  have gy := good_of_down (x := y) (E := E) fun j hj => w.down hx ((hy j).mp hj).1
  have same : Equivalent E I I := fun i => w.refl _
  refine ⟨y,gy,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj,ij⟩
    obtain ⟨jx,yes⟩ := (hy j).mp hj
    exact ⟨⟨j,jx,ij⟩,(truth.exchange dE w sf bd (same.cons ij)).mpr yes⟩
  rintro ⟨⟨j,jx,ij⟩,yes⟩
  exact ⟨j,(hy j).mpr ⟨jx,(truth.exchange dE w sf bd (same.cons ij)).mp yes⟩,ij⟩

theorem Separates.quotient (sep : Separates N E S) (w : Profile.World E)
    (sf : IsSemiformula ℒₛₑₜ 1 c) (bd : c+1 ≤ N) (I : V) (X : w.Sets) :
    ∃ Y : w.Sets, ∀ i (hi : Good E i),
      w.obj i hi ∈ Y ↔ w.obj i hi ∈ X ∧ S c 1 (prepend i I) := by
  obtain ⟨x,hx,rfl⟩ := w.onto X
  obtain ⟨y,hy,hit⟩ := sep c sf bd I x hx
  exact ⟨w.obj y hy,fun i _ => hit i⟩

structure Model (N : V) (E : V → V → Prop) (S : V → V → V → Prop) : Prop where
  arithmetic : ℒₒᵣ-relation E
  world : Profile.World E
  basic : world.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧
  base : Good E 0
  truth : Truth N E S
  separation : Separates N E S

theorem separation_in_model (model : V↓[ℒₒᵣ] ⊧ F) (N : V) :
    ∃ E : V → V → Prop, ∃ S : V → V → V → Prop, Model N E S := by
  obtain ⟨K⟩ := templates_exist (V := V)
  obtain ⟨T,tab⟩ := K.table N
  obtain ⟨M,P,frag,w,bst⟩ := Profile.bst_in_model model (T+N) N
  have d : ℒₒᵣ-relation (interp P 1) := by
    have := frag.truth.relations
    apply DefinableRel₃.comp (P := interp P) <;> infer_instance
  have truth := tab.truth frag.truth ((lt_add_one _).le.trans frag.large)
  have base : Good (interp P 1) 0 := good_of_down fun j h => (frag.empty j h).elim
  exact ⟨_,_,d,w,bst,base,truth,separates_of_cuts w d truth
    (fun _ sf bd I => tab.cuts frag.separation sf bd I)⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
