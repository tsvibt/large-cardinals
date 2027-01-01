module

public import Cardinals.Triples.PowerInductive
public import Cardinals.Triples.RowBottom

/-!
# Infinity on the quotient from a successor-closed row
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
open FFL.FirstOrder.SetTheory

namespace Profile.World

variable {P : V → Prop} (w : World (interp P 1))

theorem infinity (ha : InductiveRow (interp P 1) a) :
    ∃ I : w.Sets, (∀ e : w.Sets, SetTheory.IsEmpty e → e ∈ I) ∧
      (∀ x ∈ I, ∀ y : w.Sets, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I) := by
  obtain ⟨ga,empty,zero,closed⟩ := ha
  refine ⟨w.obj a ga,?_,?_⟩
  · intro e he
    have gz := w.down ga zero
    have eq : e = w.obj 0 gz := by
      refine (w.extensionality _ _).mpr fun t => iff_of_false (he t) ?_
      obtain ⟨i,hi,rfl⟩ := w.onto t
      intro hit
      obtain ⟨j,hj,_⟩ := w.obj_mem.mp hit
      exact empty j hj
    rw [eq]
    exact w.obj_mem.mpr (w.literal zero)
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := w.onto u
  obtain ⟨x,hx,ix⟩ := w.obj_mem.mp hu
  obtain ⟨y,hy,next⟩ := closed x hx
  have eq : v = w.obj y (w.down ga hy) := by
    refine (w.extensionality _ _).mpr fun t => (hv t).trans ?_
    obtain ⟨j,hj,rfl⟩ := w.onto t
    rw [w.obj_eq,w.obj_mem,w.obj_mem,next]
    exact or_congr ⟨fun ji => w.trans ji ix,fun jx => w.trans jx ix.symm⟩
      (w.congr (w.refl j) ix)
  rw [eq]
  exact w.obj_mem.mpr (w.literal hy)

theorem bst (ha : InductiveRow (interp P 1) a) : w.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro φ ax
  cases ax with
  | equality σ hs =>
    have he : w.Sets↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
    simpa using models_theory_iff.mp he _ hs
  | empty_set => simpa [SetTheory.IsEmpty] using w.emptySet
  | extensionality => simpa using w.extensionality
  | pairing => simpa using w.pairing
  | union => simpa using w.unions
  | power_set => simpa using w.powerSet
  | infinity => simpa [val_isSucc_iff] using w.infinity ha
  | foundation => simpa [isNonempty_def] using w.foundation

end Profile.World

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
