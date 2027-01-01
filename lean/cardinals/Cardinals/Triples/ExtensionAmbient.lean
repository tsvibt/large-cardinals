module

public import Cardinals.Triples.AmbientPair
public import Cardinals.Triples.ExtensionRelativize

/-!
# Relativized assertions on a coded range in the ambient Z model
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- The coding set can live in the ambient Z model, and need not
lie in a second ZF model. No elementarity in that ambient model is
used. -/
theorem Interior.within_iff {P : V → Prop} (K : Interior P s a d b)
    (w : K.system.world.Sets) (code : ∀ v, v ∈ w ↔ K.Holds v)
    (σ : SetTheorySentence) :
    (K.Sets↓[ℒₛₑₜ] ⊧ σ) ↔ (K.system.world.Sets ⊧/![w] (CodedPair.within σ)) := by
  let j : K.Sets → K.system.world.Sets := fun u => u.val
  have inj : Function.Injective j := fun _ _ eq => Subtype.ext eq
  apply CodedPair.range_sentence inj (fun _ _ => Iff.rfl)
  intro v
  rw [code]
  exact ⟨fun yes => ⟨⟨v,yes⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩

/-- A version of the criterion using only relativized first-order
assertions in the ambient model. -/
theorem extension_of_ambient (S : Finset SetTheorySentence)
    (models : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      Large k → B↓[ℒₒᵣ] ⊧ F → ∀ N s : B, ∃ M ≥ N, ∃ b, ∃ P : B → Prop,
      ∃ G H : B → B → B → Prop, ArithmeticModel M s b P G ∧
      ∃ K : Interior P s (s+1) (s+1+1) b, K.Interpretation N H ∧
        ∃ w : K.system.world.Sets, (∀ v, v ∈ w ↔ K.Holds v) ∧
        ∀ σ ∈ S, K.system.world.Sets ⊧/![w] (CodedPair.within σ)) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S := by
  apply extension_criterion
  intro B _ _ k big f N s
  obtain ⟨M,bm,b,P,G,H,A,K,R,w,code,extra⟩ := models B k big f N s
  exact ⟨M,bm,b,P,G,H,A,K,R,fun σ hσ => (K.within_iff w code σ).mpr (extra σ hσ)⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
    [Nonempty U] [Nonempty W] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : U → W} {i : W → Q} {w : W} {D : Q}

omit [Nonempty U] in
theorem AmbientPair.larger_iff (p : AmbientPair j i w D) (σ : SetTheorySentence) :
    (W↓[ℒₛₑₜ] ⊧ σ) ↔ (Q ⊧/![D] (CodedPair.within σ)) :=
  CodedPair.range_sentence p.injective (fun x y => (p.membership x y).symm) p.code σ

omit [Nonempty U] in
theorem AmbientPair.smaller_iff (p : AmbientPair j i w D) (σ : SetTheorySentence) :
    (W↓[ℒₛₑₜ] ⊧ σ) ↔ (Q ⊧/![i w] (CodedPair.within σ)) :=
  (p.larger_iff σ).trans
    (p.regions.twins (CodedPair.within σ) ![] (fun z => Fin.elim0 z)).symm

/-- Prove the relativized sentence entirely in the ambient Z model.
It suffices to evaluate at the smaller marker. -/
theorem ambient_of_relativized (σ : SetTheorySentence)
    (h : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (A B : V),
      TwinRegions A B → V ⊧/![A] (CodedPair.within σ)) : AmbientConsequence σ := by
  intro U W V _ _ _ _ _ _ _ _ _ j i w D p
  exact (p.smaller_iff σ).mpr (h V (i w) D p.regions)

end Cardinals.Triples
end
