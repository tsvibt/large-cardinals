module

public import Cardinals.Triples.PowerBasis

/-!
# Bisimulation by invariant subrows of a transitive region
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

structure World (E : α → α → Prop) : Prop where
  basis : Basis E
  empty : ∃ x, ∀ j, ¬E j x
  bound : ∀ x y, ∃ b, Region E b ∧ E x b ∧ E y b
  union : ∀ x, ∃ y, ∀ j, E j y ↔ ∃ t, E j t ∧ E t x
  power : ∀ b, ∃ p, (∀ t, E t p → ∀ j, E j t → E j b) ∧
    ∀ t, (∀ j, E j t → E j b) → ∃ u, E u p ∧ Twins E u t

theorem Agree.refl (E : α → α → Prop) (r i : α) : Agree E r i i :=
  fun _ _ => Iff.rfl

theorem Agree.symm (h : Agree E r x y) : Agree E r y x :=
  fun t ht => (h t ht).symm

theorem Agree.trans (h : Agree E r x y) (l : Agree E r y z) : Agree E r x z :=
  fun t ht => (h t ht).trans (l t ht)

/-- A relation progressing into itself induces a stable family. Collect all
its invariant subrows, then test whether a point has a member of a given
profile. This last test is itself invariant. -/
theorem World.coinduct (w : World E) (cuts : ∀ b, Cuts E (Invariant E H b))
    (step : ∀ x y, H x y → Match E H x y) (hit : H x y) : Related E x y := by
  obtain ⟨b,reg,hx,hy⟩ := w.bound x y
  obtain ⟨p,_,cover⟩ := w.power b
  obtain ⟨r,hr⟩ := cuts b p
  have inside {u v} (hu : E u b) (hv : E v b) (h : H u v) : Agree E r u v :=
    fun t ht => ((hr t).mp ht).2 u v hu hv h
  have test (i : α) : ∃ t, E t r ∧ ∀ u, E u b → (E u t ↔ Diamond E r i u) := by
    obtain ⟨s,hs⟩ := w.basis.1 r i b
    obtain ⟨t,ht,eq⟩ := cover s (fun j hj => ((hs j).mp hj).1)
    have read (u : α) (hu : E u b) : E u t ↔ Diamond E r i u :=
      ((eq u).trans (hs u)).trans (and_iff_right hu)
    refine ⟨t,(hr t).mpr ⟨ht,?_⟩,read⟩
    intro u v hu hv h
    rw [read u hu,read v hv]
    constructor
    · rintro ⟨a,ha,ea⟩
      obtain ⟨d,hd,ad⟩ := (step u v h).1 a ha
      exact ⟨d,hd,ea.trans (inside (reg u a hu ha) (reg v d hv hd) ad)⟩
    rintro ⟨d,hd,ed⟩
    obtain ⟨a,ha,ad⟩ := (step u v h).2 d hd
    exact ⟨a,ha,ed.trans (inside (reg u a hu ha) (reg v d hv hd) ad).symm⟩
  refine ⟨b,r,reg,hx,hy,?_,inside hx hy hit⟩
  intro u v hu hv h
  constructor
  · intro i hi
    obtain ⟨t,ht,read⟩ := test i
    exact (read v hv).mp ((h t ht).mp ((read u hu).mpr ⟨i,hi,Agree.refl E r i⟩))
  intro j hj
  obtain ⟨t,ht,read⟩ := test j
  obtain ⟨i,hi,e⟩ := (read u hu).mp ((h t ht).mpr ((read v hv).mpr ⟨j,hj,Agree.refl E r j⟩))
  exact ⟨i,hi,e.symm⟩

theorem Related.symm (h : Related E x y) : Related E y x := by
  obtain ⟨b,r,reg,hx,hy,st,eq⟩ := h
  exact ⟨b,r,reg,hy,hx,st,eq.symm⟩

theorem Related.matching (h : Related E x y) : Match E (Related E) x y := by
  obtain ⟨b,r,reg,hx,hy,st,eq⟩ := h
  obtain ⟨l,q⟩ := st x y hx hy eq
  constructor
  · intro i hi
    obtain ⟨j,hj,e⟩ := l i hi
    exact ⟨j,hj,b,r,reg,reg x i hx hi,reg y j hy hj,st,e⟩
  intro j hj
  obtain ⟨i,hi,e⟩ := q j hj
  exact ⟨i,hi,b,r,reg,reg x i hx hi,reg y j hy hj,st,e⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
