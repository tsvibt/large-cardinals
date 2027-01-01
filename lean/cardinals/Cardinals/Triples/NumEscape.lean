module

public import Cardinals.Triples.NumAbsolute
public import Cardinals.Triples.NumUnbounded

/-!
# A necessary obstruction to provable reflection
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

/-- A fixed numerical address diverges in every sufficiently wide trial,
with the threshold independent of height and required chain length. -/
def Diverges (P : V → Prop) (s j : V) : Prop :=
  ∀ m : V, ∃ r, j < r ∧ ∀ u ≥ r, ∀ h l,
    (∃ T G, Sample P s u h l T G) ∧
    ∀ T G, Sample P s u h l T G → m < amount G j

def Escape (k : V) (small : n ≤ s) : Prop :=
  ∃ N ≥ k, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
    ∃ A : ArithmeticModel N s a P S, ∃ _ : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
      ∃ y : translation.Model A.system.world.Sets, Selection.Witness (A.input n small) y ∧
        (∀ m : V, A.image m < y) ∧
        ∃ j, ∃ hj : Good (interp P 1) j, Tagged P j ∧
          A.system.world.obj j hj = y.val ∧ Diverges P s j

theorem obstruction (f : V↓[ℒₒᵣ] ⊧ F) (pr : Proof 𝗭 D (application assertion n))
    (bad : ¬ Holds syntaxTests.partialTrue n) (small : n ≤ s) (k : V) (big : Large k) :
    Escape k small := by
  obtain ⟨N,b,a,P,S,A,_,y,wit,j,hj,nj,eq⟩ := interpreted_witness f pr small k big
  have large : Large N := fun i => (big i).trans b
  have up := A.escape large small bad wit
  refine ⟨N,b,a,P,S,A,inferInstance,y,wit,up,j,hj,nj,eq,?_⟩
  intro m
  obtain ⟨r,jr,room⟩ := A.wide m j
  refine ⟨r,jr,fun u hu h l => ⟨A.sample u h l,?_⟩⟩
  intro T G sm
  have wide : ∀ i ≤ m, address P i < u := fun i hi => (room i hi).trans_le hu
  have lt : A.number m ∈ y.val := (Omega.Internal.lt_iff _ _).mp (up m)
  rw [← eq] at lt
  have q := (A.comparison sm (wide m le_rfl) (jr.trans_le hu)
    (A.marked m).1 nj (A.marked m).2 hj).2.mp lt
  rwa [A.track sm wide le_rfl] at q

/-- A single nonstandard source and a single coded proof suffice.
The reserved segment can be enlarged arbitrarily in that source. -/
theorem failure (bad : ¬ (𝗣𝗔 ⊢ F 🡒 zReflection)) :
    ∃ (B : Type) (_ : ORingStructure B) (_ : B↓[ℒₒᵣ] ⊧* 𝗣𝗔), B↓[ℒₒᵣ] ⊧ F ∧
      ∃ n D k : B, Large k ∧ (ℒₒᵣ).IsSentence n ∧ IsPrenexHierarchy 𝚺 1 n ∧
        Proof 𝗭 D (application assertion n) ∧ ¬ Holds syntaxTests.partialTrue n ∧
        ∀ s (small : n ≤ s), Escape k small := by
  by_contra no
  apply bad
  apply Unbounded.complete
  intro B _ _ k big
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro x ⟨hc,hp,hd⟩
  obtain ⟨D,pr⟩ := (proofTest_iff 𝗭 x).mp hd
  by_contra fail
  exact no ⟨B,inferInstance,inferInstance,f,x,D,k,big,(Reflection.closed_iff x).mp hc,
    (prenex_iff x).mp hp,pr,fail,fun _ h => obstruction f pr fail h k big⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
