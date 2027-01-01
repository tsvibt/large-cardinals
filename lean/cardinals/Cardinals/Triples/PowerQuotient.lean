module

public import Cardinals.Triples.PowerSets
public import Cardinals.Triples.RowQuotient

/-!
# The quotient of internally well-founded names by matching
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

variable {α : Type*} {E : α → α → Prop} (w : World E) {x y z : α}

def equivalence : Setoid {x // Good E x} where
  r x y := Related E x.val y.val
  iseqv := ⟨fun x => w.refl x.val,fun h => Related.symm h,fun a b => w.trans a b⟩

def Sets := Quotient w.equivalence

def obj (x : α) (hx : Good E x) : w.Sets := Quotient.mk w.equivalence ⟨x,hx⟩

theorem onto (u : w.Sets) : ∃ x, ∃ hx : Good E x, w.obj x hx = u := by
  obtain ⟨⟨x,hx⟩,e⟩ := Quotient.exists_rep (s := w.equivalence) u
  exact ⟨x,hx,e⟩

theorem obj_eq {hx : Good E x} {hy : Good E y} :
    w.obj x hx = w.obj y hy ↔ Related E x y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

instance setStructure : SetStructure w.Sets where
  mem u v := Quotient.lift₂ (s₁ := w.equivalence) (s₂ := w.equivalence)
    (fun a b => Member E a.val b.val) (fun _ _ _ _ p q => propext (w.congr p q)) v u

theorem obj_mem {hx : Good E x} {hy : Good E y} :
    w.obj x hx ∈ w.obj y hy ↔ Member E x y := Iff.rfl

theorem emptySet : ∃ u : w.Sets, ∀ v, v ∉ u := by
  obtain ⟨x,hx⟩ := w.empty
  refine ⟨w.obj x (good_of_down fun i hi => (hx i hi).elim),fun v => ?_⟩
  obtain ⟨y,hy,rfl⟩ := w.onto v
  intro h
  obtain ⟨j,hj,_⟩ := w.obj_mem.mp h
  exact hx j hj

instance inhabitedSets : Nonempty w.Sets := by
  obtain ⟨u,_⟩ := w.emptySet
  exact ⟨u⟩

theorem extensionality (u v : w.Sets) : u = v ↔ ∀ t, t ∈ u ↔ t ∈ v := by
  constructor
  · rintro rfl t
    rfl
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨y,hy,rfl⟩ := w.onto v
  intro eq
  refine w.obj_eq.mpr (w.equality.mpr fun i => ⟨fun hi => ?_,fun hi => ?_⟩)
  · exact (eq (w.obj i (w.subgood hx hi))).mp hi
  exact (eq (w.obj i (w.subgood hy hi))).mpr hi

theorem foundation (u : w.Sets) (ne : ∃ v, v ∈ u) :
    ∃ v ∈ u, ∀ t ∈ u, t ∉ v := by
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨v,hv⟩ := ne
  obtain ⟨y,hy,rfl⟩ := w.onto v
  obtain ⟨z,hz,zx,minimal⟩ := w.regular hx (w.obj_mem.mp hv)
  refine ⟨w.obj z hz,w.obj_mem.mpr zx,fun t => ?_⟩
  obtain ⟨i,hi,rfl⟩ := w.onto t
  exact fun ix iz => minimal i iz ix

theorem pairing (u v : w.Sets) :
    ∃ s : w.Sets, ∀ t, t ∈ s ↔ t = u ∨ t = v := by
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨y,hy,rfl⟩ := w.onto v
  obtain ⟨z,hz,p⟩ := w.pair hx hy
  refine ⟨w.obj z hz,fun t => ?_⟩
  obtain ⟨i,hi,rfl⟩ := w.onto t
  rw [w.obj_mem,w.obj_eq,w.obj_eq,p]

theorem unions (u : w.Sets) : ∃ s : w.Sets, ∀ t, t ∈ s ↔ ∃ v ∈ u, t ∈ v := by
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨y,hy,p⟩ := w.join hx
  refine ⟨w.obj y hy,fun t => ?_⟩
  obtain ⟨i,hi,rfl⟩ := w.onto t
  rw [w.obj_mem,p]
  constructor
  · rintro ⟨j,ij,jx⟩
    exact ⟨w.obj j (w.subgood hx jx),jx,ij⟩
  rintro ⟨v,vx,iv⟩
  obtain ⟨j,hj,rfl⟩ := w.onto v
  exact ⟨j,iv,vx⟩

theorem powerSet (u : w.Sets) : ∃ s : w.Sets, ∀ v, v ∈ s ↔ v ⊆ u := by
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨y,hy,p⟩ := w.powerset hx
  refine ⟨w.obj y hy,fun v => ?_⟩
  obtain ⟨i,hi,rfl⟩ := w.onto v
  rw [w.obj_mem,p]
  constructor
  · intro h t
    obtain ⟨j,hj,rfl⟩ := w.onto t
    exact h j
  exact fun h j hj => h (w.obj j (w.subgood hi hj)) hj

end Profile.World

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
