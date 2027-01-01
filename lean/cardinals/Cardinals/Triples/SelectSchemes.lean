module

public import Cardinals.Triples.SelectStrong

/-!
# Strong Collection and Replacement on the inner quotient for represented graphs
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

namespace Profile.Bottom.Interior

variable {P : V → Prop} (K : Interior P s a d b)

/-- The code sees the region marker. On old inputs and old prospective
outputs it tests goodness of the output and the graph on quotient objects.
No comparison with the graph in the larger region is assumed. -/
def Represents (k : V) (R : K.Sets → K.Sets → Prop) : Prop :=
  ∃ u ≤ k, IsSemiformula ℒₛₑₜ (1+1+1) u ∧ ∃ I, OldArgs P a I ∧
    ∀ x (ox : interp P 0 x a) (gx : Good (interp P 1) x) y (oy : interp P 0 y a),
      AtMarker P u I a x y ↔ ∃ gy : Good (interp P 1) y, R (K.obj x ox gx) (K.obj y oy gy)

def Collects (k : V) : Prop :=
  ∀ R : K.Sets → K.Sets → Prop, K.Represents k R → ∀ X : K.Sets,
    (∀ x ∈ X, ∃ y, R x y) →
    ∃ Y : K.Sets, (∀ x ∈ X, ∃ y ∈ Y, R x y) ∧ ∀ y ∈ Y, ∃ x ∈ X, R x y

def Replaces (k : V) : Prop :=
  ∀ R : K.Sets → K.Sets → Prop, K.Represents k R → ∀ X : K.Sets,
    (∀ x ∈ X, ∃! y, R x y) →
    ∃ Y : K.Sets, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y

theorem collect (strong : StrongCollection k P a) : K.Collects k := by
  intro R hR X total
  obtain ⟨u,hu,sf,I,args,read⟩ := hR
  obtain ⟨X,ox,gx,rfl⟩ := K.onto X
  have w := K.system.world
  have input (x) (hx : interp P 1 x X) :
      ∃ y, interp P 0 y a ∧ AtMarker P u I a x y := by
    have hx' := K.region.closed _ _ hx ox
    have g := w.down gx hx
    obtain ⟨z,hit⟩ := total (K.obj x hx' g) (K.obj_mem.mpr (w.literal hx))
    obtain ⟨y,oy,gy,rfl⟩ := K.onto z
    exact ⟨y,oy,(read x hx' g y oy).mpr ⟨gy,hit⟩⟩
  obtain ⟨Y,oy,forward,back⟩ := strong u hu sf I X args ox input
  have good : Good (interp P 1) Y := by
    apply good_of_down
    intro y hy
    obtain ⟨x,hx,hit⟩ := back y hy
    obtain ⟨gy,_⟩ := (read x (K.region.closed _ _ hx ox) (w.down gx hx)
      y (K.region.closed _ _ hy oy)).mp hit
    exact gy
  refine ⟨K.obj Y oy good,?_,?_⟩
  · intro t ht
    obtain ⟨i,oi,gi,rfl⟩ := K.onto t
    obtain ⟨x,hx,ix⟩ := K.obj_mem.mp ht
    obtain ⟨y,hy,hit⟩ := forward x hx
    have low := K.region.closed _ _ hy oy
    obtain ⟨gy,h⟩ := (read x (K.region.closed _ _ hx ox) (w.down gx hx) y low).mp hit
    refine ⟨K.obj y low gy,K.obj_mem.mpr (w.literal hy),?_⟩
    rw [(K.obj_eq (ox := oi) (oy := K.region.closed _ _ hx ox) (gx := gi)
      (gy := w.down gx hx)).mpr ix]
    exact h
  intro t ht
  obtain ⟨i,oi,gi,rfl⟩ := K.onto t
  obtain ⟨y,hy,iy⟩ := K.obj_mem.mp ht
  obtain ⟨x,hx,hit⟩ := back y hy
  have low := K.region.closed _ _ hx ox
  have g := w.down gx hx
  obtain ⟨gy,h⟩ := (read x low g y (K.region.closed _ _ hy oy)).mp hit
  refine ⟨K.obj x low g,K.obj_mem.mpr (w.literal hx),?_⟩
  rw [(K.obj_eq (ox := oi) (oy := K.region.closed _ _ hy oy) (gx := gi) (gy := gy)).mpr iy]
  exact h

theorem replacement (collects : K.Collects k) : K.Replaces k := by
  intro R hR X fn
  obtain ⟨Y,hY,only⟩ := collects R hR X (fun x hx => (fn x hx).exists)
  refine ⟨Y,fun y => ⟨only y,?_⟩⟩
  rintro ⟨x,hx,hit⟩
  obtain ⟨z,hz,xz⟩ := hY x hx
  rw [(fn x hx).unique hit xz]
  exact hz

/-- A unary test can have arbitrary ambient parameters. -/
def Separates (k : V) : Prop :=
  ∀ R : K.Sets → Prop,
    (∃ u ≤ k, IsSemiformula ℒₛₑₜ 1 u ∧ ∃ I, ∀ x (ox : interp P 0 x a)
      (gx : Good (interp P 1) x), P ⟪u,1,prepend x I⟫ ↔ R (K.obj x ox gx)) →
    ∀ X : K.Sets, ∃ Y : K.Sets, ∀ y, y ∈ Y ↔ y ∈ X ∧ R y

theorem separate (sep : Separation k P) : K.Separates k := by
  intro R hR X
  obtain ⟨u,hu,sf,I,read⟩ := hR
  obtain ⟨X,ox,gx,rfl⟩ := K.onto X
  have w := K.system.world
  have cut : Cuts (interp P 1) (fun i => P ⟪u,1,prepend i I⟫) := by
    intro b
    obtain ⟨t,_,hit⟩ := sep u hu sf b I 0
    exact ⟨t,hit⟩
  obtain ⟨Y,oy,mem⟩ := K.copies.filter K.region cut ox
  have gy := good_of_down (E := interp P 1) (x := Y) (fun i hi => w.down gx ((mem i).mp hi).1)
  refine ⟨K.obj Y oy gy,fun y => ?_⟩
  obtain ⟨i,oi,gi,rfl⟩ := K.onto y
  rw [K.obj_mem,K.obj_mem]
  constructor
  · rintro ⟨j,hj,ij⟩
    obtain ⟨jx,hit⟩ := (mem j).mp hj
    refine ⟨⟨j,jx,ij⟩,?_⟩
    rw [(K.obj_eq (ox := oi) (oy := K.region.closed _ _ jx ox) (gx := gi) (gy := w.down gx jx)).mpr ij]
    exact (read j _ _).mp hit
  rintro ⟨⟨j,jx,ij⟩,hit⟩
  rw [(K.obj_eq (ox := oi) (oy := K.region.closed _ _ jx ox) (gx := gi) (gy := w.down gx jx)).mpr ij] at hit
  exact ⟨j,(mem j).mpr ⟨jx,(read j _ _).mpr hit⟩,ij⟩

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
