module

public import Cardinals.Triples.NumInduction

/-!
# The least inductive set on the quotient, before invoking Zermelo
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

variable {P : V → Prop} {M : V}

open FFL.FirstOrder.SetTheory

def Closed {α : Type*} [SetStructure α] (I : α) :=
  (∀ e : α, SetTheory.IsEmpty e → e ∈ I) ∧
    ∀ u ∈ I, ∀ v : α, (∀ t, t ∈ v ↔ t = u ∨ t ∈ u) → v ∈ I

namespace System

variable (A : System P a)

def naturals := A.world.obj a A.good

theorem represented (u : A.world.Sets) :
    u ∈ A.naturals ↔ ∃ i, ∃ hi : interp P 1 i a, A.world.obj i (A.world.down A.good hi) = u := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := A.world.onto u
    intro h
    obtain ⟨i,hi,xi⟩ := A.world.obj_mem.mp h
    exact ⟨i,hi,A.world.obj_eq.mpr xi.symm⟩
  rintro ⟨i,hi,rfl⟩
  exact A.world.obj_mem.mpr (A.world.literal hi)

theorem is_zero : SetTheory.IsEmpty (A.world.obj 0 (A.world.down A.good A.base)) := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := A.world.onto u
  obtain ⟨j,hj,_⟩ := A.world.obj_mem.mp hu
  exact A.empty j hj

theorem is_succ (hx : interp P 1 x a) (hy : interp P 1 y a) (h : Hop P y x)
    (u : A.world.Sets) :
    u ∈ A.world.obj y (A.world.down A.good hy) ↔
    u = A.world.obj x (A.world.down A.good hx) ∨ u ∈ A.world.obj x (A.world.down A.good hx) := by
  obtain ⟨i,hi,rfl⟩ := A.world.onto u
  rw [A.world.obj_mem,A.world.obj_eq,A.world.obj_mem,A.successor h]

theorem closed : Closed A.naturals := by
  refine ⟨fun e he => ?_,fun u hu v hv => ?_⟩
  · apply (A.represented e).mpr
    exact ⟨0,A.base,(A.world.extensionality _ _).mpr fun z =>
      iff_of_false (A.is_zero z) (he z)⟩
  obtain ⟨x,hx,rfl⟩ := (A.represented u).mp hu
  obtain ⟨y,step⟩ := ((A.row x).mp hx).1
  have hy := A.advance hx step
  exact (A.represented v).mpr ⟨y,hy,(A.world.extensionality _ _).mpr fun z =>
    (A.is_succ hx hy step z).trans (hv z).symm⟩

theorem least_closed (I : A.world.Sets) (h : Closed I) : A.naturals ⊆ I := by
  obtain ⟨b,hb,rfl⟩ := A.world.onto I
  intro u hu
  obtain ⟨i,hi,rfl⟩ := (A.represented u).mp hu
  refine A.world.obj_mem.mpr (A.least (A.world.obj_mem.mp (h.1 _ A.is_zero)) ?_ hi)
  intro x y hx hy step base
  exact A.world.obj_mem.mp (h.2 _ (A.world.obj_mem.mpr base) _ (A.is_succ hx hy step))

end System

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
