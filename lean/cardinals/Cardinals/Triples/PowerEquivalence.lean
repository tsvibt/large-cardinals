module

public import Cardinals.Triples.PowerCoinduction

/-!
# Agreement up to matching is an equivalence and respects membership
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

theorem World.twins (w : World E) (h : Twins E x y) : Related E x y := by
  refine w.coinduct w.basis.2.1 ?_ h
  intro a d eq
  exact ⟨fun i hi => ⟨i,(eq i).mp hi,fun _ => Iff.rfl⟩,
    fun i hi => ⟨i,(eq i).mpr hi,fun _ => Iff.rfl⟩⟩

theorem World.refl (w : World E) (x : α) : Related E x x := w.twins (fun _ => Iff.rfl)

theorem World.trans (w : World E) (h : Related E x y) (q : Related E y z) :
    Related E x z := by
  refine w.coinduct w.basis.2.2.1 ?_ ⟨y,h,q⟩
  rintro a d ⟨c,ac,cd⟩
  constructor
  · intro i hi
    obtain ⟨l,hl,il⟩ := ac.matching.1 i hi
    obtain ⟨j,hj,lj⟩ := cd.matching.1 l hl
    exact ⟨j,hj,l,il,lj⟩
  intro j hj
  obtain ⟨l,hl,lj⟩ := cd.matching.2 j hj
  obtain ⟨i,hi,il⟩ := ac.matching.2 l hl
  exact ⟨i,hi,l,il,lj⟩

theorem World.ext (w : World E) (h : Match E (Related E) x y) : Related E x y := by
  refine w.coinduct w.basis.2.2.2.1 ?_ h
  intro a d m
  constructor
  · intro i hi
    obtain ⟨j,hj,ij⟩ := m.1 i hi
    exact ⟨j,hj,ij.matching⟩
  intro j hj
  obtain ⟨i,hi,ij⟩ := m.2 j hj
  exact ⟨i,hi,ij.matching⟩

theorem World.literal (w : World E) (h : E x y) : Member E x y := ⟨x,h,w.refl x⟩

theorem World.transport (w : World E) (h : Related E x y) (k : Related E i j)
    (m : Member E x i) : Member E y j := by
  obtain ⟨a,ha,xa⟩ := m
  obtain ⟨d,hd,ad⟩ := k.matching.1 a ha
  exact ⟨d,hd,w.trans h.symm (w.trans xa ad)⟩

theorem World.congr (w : World E) (h : Related E x y) (k : Related E i j) :
    Member E x i ↔ Member E y j :=
  ⟨w.transport h k,w.transport h.symm k.symm⟩

theorem World.equality (w : World E) :
    Related E x y ↔ ∀ i, Member E i x ↔ Member E i y := by
  refine ⟨fun h i => w.congr (w.refl i) h,fun eq => w.ext ⟨?_,?_⟩⟩
  · exact fun i hi => (eq i).mp (w.literal hi)
  intro j hj
  obtain ⟨i,hi,ji⟩ := (eq j).mpr (w.literal hj)
  exact ⟨i,hi,ji.symm⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
