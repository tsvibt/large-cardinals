module

public import Cardinals.Triples.NumValues

/-!
# Equality, order and successor of numbers in common trials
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

variable {T : Trial V} {G : Page V}

theorem Sample.reading (sm : Sample P s r h l T G) (hi : i < r) (hj : j < r)
    (ni : Tagged P i) (nj : Tagged P j) :
    (interp P 0 i j ↔ Wire.rel (amount G i) (amount G j)) ∧
      (interp P 1 i j ↔ amount G i < amount G j) := by
  obtain ⟨M,D,b,m,u,C,ru,room,view,run⟩ := sm.source
  have p := raw_numerals (A := T) (F₀ := G) (sm.numbered i hi ni) (sm.numbered j hj nj)
  rw [run.rel] at p
  exact ⟨(view.read_pair run room (binary_rel (.inl rfl)) (hi.trans_le ru) (hj.trans_le ru)).trans p.1,
    (view.read_pair run room (binary_rel (.inr rfl)) (hi.trans_le ru) (hj.trans_le ru)).trans p.2⟩

theorem Sample.compare (sm : Sample P s r h l T G) (hi : i < r) (hj : j < r)
    (ni : Tagged P i) (nj : Tagged P j) :
    (Hop P i j ↔ amount G i = amount G j+1) ∧
      (interp P 1 i j ↔ amount G i < amount G j) := by
  have f := sm.reading hi hj ni nj
  have b := sm.reading hj hi nj ni
  exact ⟨(and_congr f.1 b.2).trans (Wire.step _ _),f.2⟩

namespace ArithmeticModel

include A

/-- Enlarge the sample separately for each possible member. The two
comparisons stay false and force equality of values in the larger trial. -/
theorem twins_of_tie (ni : Tagged P i) (nj : Tagged P j)
    (ij : ¬interp P 1 i j) (ji : ¬interp P 1 j i) : Twins (interp P 1) i j := by
  intro x
  let k := i+1+(j+1)+(x+1)
  have hi : i < k := (lt_add_one _).trans_le (le_self_add.trans le_self_add)
  have hj : j < k := (lt_add_one _).trans_le (le_add_self.trans le_self_add)
  have hx : x < k := (lt_add_one _).trans_le le_add_self
  obtain ⟨T,G,sm⟩ := A.sample k 0 0
  have eq : amount G i = amount G j :=
    le_antisymm (le_of_not_gt fun h => ji ((sm.compare hj hi nj ni).2.mpr h))
      (le_of_not_gt fun h => ij ((sm.compare hi hj ni nj).2.mpr h))
  obtain ⟨M,D,b,m,u,C,ku,room,view,run⟩ := sm.source
  rw [view.wired_below run room (hx.trans_le ku) (hi.trans_le ku) (sm.numbered i hi ni),
    view.wired_below run room (hx.trans_le ku) (hj.trans_le ku) (sm.numbered j hj nj),eq]

variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

theorem comparison (sm : Sample P s r h l T G) (hi : i < r) (hj : j < r)
    (ni : Tagged P i) (nj : Tagged P j)
    (gi : Good (interp P 1) i) (gj : Good (interp P 1) j) :
    (A.system.world.obj i gi = A.system.world.obj j gj ↔ amount G i = amount G j) ∧
    (A.system.world.obj i gi ∈ A.system.world.obj j gj ↔ amount G i < amount G j) := by
  have left (h : amount G i < amount G j) : A.system.world.obj i gi ∈ A.system.world.obj j gj :=
    A.system.world.obj_mem.mpr (A.system.world.literal ((sm.compare hi hj ni nj).2.mpr h))
  have right (h : amount G j < amount G i) : A.system.world.obj j gj ∈ A.system.world.obj i gi :=
    A.system.world.obj_mem.mpr (A.system.world.literal ((sm.compare hj hi nj ni).2.mpr h))
  have same (e : amount G i = amount G j) : A.system.world.obj i gi = A.system.world.obj j gj := by
    apply A.system.world.obj_eq.mpr
    apply A.system.world.twins
    exact A.twins_of_tie ni nj (fun h => (ne_of_lt ((sm.compare hi hj ni nj).2.mp h)) e)
      (fun h => (ne_of_lt ((sm.compare hj hi nj ni).2.mp h)) e.symm)
  refine ⟨⟨?_,same⟩,⟨?_,left⟩⟩
  · intro eq
    exact le_antisymm (le_of_not_gt fun h => mem_irrefl _ (eq ▸ right h))
      (le_of_not_gt fun h => mem_irrefl _ (eq ▸ left h))
  intro hit
  rcases lt_trichotomy (amount G i) (amount G j) with lt|eq|gt
  · exact lt
  · exact (mem_irrefl _ (same eq ▸ hit)).elim
  exact (mem_asymm hit (right gt)).elim

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
