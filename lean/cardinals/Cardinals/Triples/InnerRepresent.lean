module

public import Cardinals.Triples.InnerCodes
public import Cardinals.Triples.SelectSchemeModel

/-!
# Representing every internally bounded unary predicate and binary graph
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

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable {P : V → Prop} {G : V → V → V → Prop} {t g : V}
variable (K : Interior P s a d b)

def presentation : Matrix.Presentation (interp P 1) (Inside P a) K.Sets where
  obj x hx := K.obj x hx.1 hx.2
  onto u := by
    obtain ⟨x,o,g,e⟩ := K.onto u
    exact ⟨x,⟨o,g⟩,e⟩
  obj_eq := K.obj_eq
  obj_mem := K.obj_mem

def name (u : K.Sets) := Classical.choose (K.presentation.onto u)

theorem represents_name (u : K.Sets) :
    ∃ hx : Inside P a (K.name u), K.presentation.obj _ hx = u :=
  Classical.choose_spec (K.presentation.onto u)

theorem name_eq (hx : Inside P a x) :
    Related (interp P 1) (K.name (K.presentation.obj x hx)) x := by
  obtain ⟨_,e⟩ := K.represents_name (K.presentation.obj x hx)
  exact K.presentation.obj_eq.mp e

def unary (G : V → V → V → Prop) (c I : V) (u : K.Sets) :=
  G c 1 (prepend (K.name u) I)

def binary (G : V → V → V → Prop) (c I : V) (u v : K.Sets) :=
  Matrix.Graph G c I (K.name u) (K.name v)

include K in
theorem arithmetic : ℒₒᵣ-relation (interp P 1) := by
  have := K.system.arithmetic
  apply DefinableRel₃.comp (P := interp P) <;> infer_instance

theorem unary_obj (truth : Truth N (interp P 1) G (Inside P a))
    (sf : IsSemiformula ℒₛₑₜ 1 c) (bd : c+1 ≤ N) (I : V) (hx : Inside P a x) :
    K.unary G c I (K.presentation.obj x hx) ↔ G c 1 (prepend x I) := by
  have same : Equivalent (interp P 1) I I := fun _ => K.system.world.refl _
  exact truth.exchange K.arithmetic K.system.world sf bd (same.cons (K.name_eq hx))

theorem binary_obj (truth : Truth N (interp P 1) G (Inside P a))
    (sf : IsSemiformula ℒₛₑₜ 2 c) (bd : c+2 ≤ N) (I : V)
    (hx : Inside P a x) (hy : Inside P a y) :
    K.binary G c I (K.presentation.obj x hx) (K.presentation.obj y hy) ↔ Matrix.Graph G c I x y := by
  have same : Equivalent (interp P 1) I I := fun _ => K.system.world.refl _
  exact truth.exchange K.arithmetic K.system.world sf bd
    ((same.cons (K.name_eq hy)).cons (K.name_eq hx))

/-- These are representation conclusions, not assumptions on the source formulas. -/
theorem represents {C : Templates V} (tab : InnerTable C N T)
    (sat : Compositional B P) (big : T+(N+1) ≤ B)
    (hg : TestsOutput g) (room : CodeRoom T g k) (kb : k ≤ B)
    (sf : IsSemiformula ℒₛₑₜ 2 c) (bd : c+2 ≤ N) (args : Matrix.Allowed (Inside P a) I) :
    K.Represents k (K.binary (innerSat T P a) c I) := by
  have f := tab.form sf bd
  have u := (room (Matrix.lookup T c (2+1)) ((get_le (zget T c) (2+1)).trans (get_le T c))).2.2
  refine ⟨_,le_self_add.trans u,binary_form hg f,I,fun i => (args i).1,?_⟩
  intro x ox gx y oy
  have h := ((Marked.start a I).push y).push x
  rw [zero_add,one_add_one_eq_two] at h
  rw [binary_iff sat hg f (InnerTable.cost T bd big) (u.trans kb),
    ← tab.read sat big h sf bd]
  have e := K.binary_obj (tab.truth sat big a) sf bd I (x := x) (y := y) ⟨ox,gx⟩
  exact ⟨fun z => ⟨z.1,(e ⟨oy,z.1⟩).mpr z.2⟩,
    fun ⟨gy,z⟩ => ⟨gy,(e ⟨oy,gy⟩).mp z⟩⟩

theorem unary_rep {C : Templates V} (tab : InnerTable C N T)
    (sat : Compositional B P) (big : T+(N+1) ≤ B) (room : CodeRoom T g k) (kb : k ≤ B)
    (sf : IsSemiformula ℒₛₑₜ 1 c) (bd : c+1 ≤ N) (I : V) :
    ∃ u ≤ k, IsSemiformula ℒₛₑₜ 1 u ∧ ∃ J, ∀ x (ox : interp P 0 x a) (gx : Good (interp P 1) x),
      P ⟪u,1,prepend x J⟫ ↔ K.unary (innerSat T P a) c I (K.obj x ox gx) := by
  have f := tab.form sf bd
  obtain ⟨r,u,_⟩ := room _ ((get_le (zget T c) (1+1)).trans (get_le T c))
  refine ⟨_,le_self_add.trans u,f.shift.subst unary_vec,prepend a I,?_⟩
  intro x ox gx
  have h := (Marked.start a I).push x
  rw [zero_add] at h
  exact (unary_iff sat f (InnerTable.cost T bd big) (r.trans kb) (u.trans kb) x a I).trans
    ((tab.read sat big h sf bd).symm.trans
      (K.unary_obj (tab.truth sat big a) sf bd I (x := x) ⟨ox,gx⟩).symm)

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
