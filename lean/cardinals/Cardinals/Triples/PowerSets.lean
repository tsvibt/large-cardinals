module

public import Cardinals.Triples.PowerFoundation

/-!
# Pairing, Union and Power Set on internally well-founded representatives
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
namespace Profile

variable {α : Type*} {E H : α → α → Prop} {x y z i j b r t : α}

theorem World.pair (w : World E) (hx : Good E x) (hy : Good E y) :
    ∃ z, Good E z ∧ ∀ i, Member E i z ↔ Related E i x ∨ Related E i y := by
  obtain ⟨b,_,xb,yb⟩ := w.bound x y
  obtain ⟨z,hz⟩ := w.basis.2.2.2.2.2.2 x y b
  refine ⟨z,good_of_down ?_,fun i => ⟨?_,?_⟩⟩
  · intro j hj
    rcases ((hz j).mp hj).2 with jx|jy
    · exact w.respects hx jx.symm
    exact w.respects hy jy.symm
  · rintro ⟨j,hj,ij⟩
    exact Or.imp (w.trans ij) (w.trans ij) ((hz j).mp hj).2
  rintro (ix|iy)
  · exact ⟨x,(hz x).mpr ⟨xb,.inl (w.refl x)⟩,ix⟩
  exact ⟨y,(hz y).mpr ⟨yb,.inr (w.refl y)⟩,iy⟩

theorem World.join (w : World E) (hx : Good E x) :
    ∃ y, Good E y ∧ ∀ i, Member E i y ↔ ∃ t, Member E i t ∧ Member E t x := by
  obtain ⟨y,hy⟩ := w.union x
  refine ⟨y,good_of_down ?_,fun i => ⟨?_,?_⟩⟩
  · intro j hj
    obtain ⟨t,jt,tx⟩ := (hy j).mp hj
    exact w.down (w.down hx tx) jt
  · rintro ⟨j,hj,ij⟩
    obtain ⟨t,jt,tx⟩ := (hy j).mp hj
    exact ⟨t,⟨j,jt,ij⟩,w.literal tx⟩
  rintro ⟨t,it,d,dx,td⟩
  obtain ⟨j,jd,ij⟩ := w.transport (w.refl i) td it
  exact ⟨j,(hy j).mpr ⟨d,jd,dx⟩,ij⟩

/-- Pull the subset back to literal members of x. This cut depends on u
but the enclosing power row does not. -/
theorem World.pullback (w : World E) (sub : ∀ i, Member E i y → Member E i x) :
    ∃ t, (∀ j, E j t → E j x) ∧ Related E y t := by
  obtain ⟨t,ht⟩ := w.basis.2.2.2.2.2.1 y x
  refine ⟨t,fun j hj => ((ht j).mp hj).1,w.ext ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,jx,ij⟩ := sub i (w.literal hi)
    exact ⟨j,(ht j).mpr ⟨jx,i,hi,ij.symm⟩,ij⟩
  intro j hj
  obtain ⟨i,hi,ji⟩ := ((ht j).mp hj).2
  exact ⟨i,hi,ji.symm⟩

theorem World.powerset (w : World E) (hx : Good E x) :
    ∃ p, Good E p ∧ ∀ y, Member E y p ↔ ∀ i, Member E i y → Member E i x := by
  obtain ⟨p,inside,cover⟩ := w.power x
  refine ⟨p,good_of_down (fun t ht => good_of_down (fun j hj => w.down hx (inside t ht j hj))),
    fun y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,yz⟩ i hi
    obtain ⟨j,hj,ij⟩ := w.transport (w.refl i) yz hi
    exact ⟨j,inside z hz j hj,ij⟩
  intro sub
  obtain ⟨t,tx,yt⟩ := w.pullback sub
  obtain ⟨u,hu,ut⟩ := cover t tx
  exact ⟨u,hu,w.trans yt (w.twins ut).symm⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
