module

public import Cardinals.Triples.PowerEquivalence

/-!
# Internal well-foundedness descends to equivalence classes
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

theorem World.down (w : World E) (hx : Good E x) (hi : E i x) : Good E i := by
  intro t it
  obtain ⟨b,reg,xb,_⟩ := w.bound x x
  obtain ⟨u,hu⟩ := w.basis.2.2.2.2.1 t x b
  have xu : E x u := (hu x).mpr ⟨xb,.inr (fun _ => Iff.rfl)⟩
  obtain ⟨j,hj,minimal⟩ := hx u xu
  obtain ⟨jb,jt|jx⟩ := (hu j).mp hj
  · exact ⟨j,jt,fun k kj kt => minimal k kj ((hu k).mpr ⟨reg j k jb kj,.inl kt⟩)⟩
  exact (minimal i ((jx i).mpr hi) ((hu i).mpr ⟨reg x i xb hi,.inl it⟩)).elim

theorem good_of_down (h : ∀ i, E i x → Good E i) : Good E x := by
  intro t xt
  by_cases step : ∃ i, E i x ∧ E i t
  · obtain ⟨i,ix,it⟩ := step
    exact h i ix t it
  exact ⟨x,xt,fun i ix it => step ⟨i,ix,it⟩⟩

theorem World.respects (w : World E) (hx : Good E x) (eq : Related E x y) : Good E y := by
  intro t yt
  obtain ⟨b,reg,xb,_⟩ := w.bound x x
  obtain ⟨u,hu⟩ := w.basis.2.2.2.2.2.1 t b
  have xu : E x u := (hu x).mpr ⟨xb,y,yt,eq⟩
  obtain ⟨j,hj,minimal⟩ := hx u xu
  obtain ⟨jb,d,dt,jd⟩ := (hu j).mp hj
  refine ⟨d,dt,fun k kd kt => ?_⟩
  obtain ⟨l,lj,lk⟩ := jd.matching.2 k kd
  exact minimal l lj ((hu l).mpr ⟨reg j l jb lj,k,kt,lk⟩)

theorem World.subgood (w : World E) (hx : Good E x) (m : Member E i x) : Good E i := by
  obtain ⟨j,hj,ij⟩ := m
  exact w.respects (w.down hx hj) ij.symm

theorem World.regular (w : World E) (hx : Good E x) (m : Member E i x) :
    ∃ y, Good E y ∧ Member E y x ∧ ∀ z, Member E z y → ¬Member E z x := by
  obtain ⟨j,hj,_⟩ := m
  obtain ⟨b,reg,xb,_⟩ := w.bound x x
  obtain ⟨u,hu⟩ := w.basis.2.2.2.2.2.1 x b
  have ju : E j u := (hu j).mpr ⟨reg x j xb hj,w.literal hj⟩
  obtain ⟨y,hy,minimal⟩ := w.down hx hj u ju
  obtain ⟨yb,yx⟩ := (hu y).mp hy
  refine ⟨y,w.subgood hx yx,yx,?_⟩
  rintro z ⟨d,dy,zd⟩ zx
  exact minimal d dy ((hu d).mpr ⟨reg y d yb dy,w.transport zd (w.refl x) zx⟩)

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
