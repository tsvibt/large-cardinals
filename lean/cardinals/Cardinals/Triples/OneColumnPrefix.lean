module

public import Cardinals.Triples.OneColumnMoves

/-!
# Shortening a one-column certificate inside PA

Truncating S changes the initial bound. Replay the original moves
from the smaller starting point. The new bound after each step stays
below the corresponding original one by monotonicity.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s S n B k m : V}

def shorter (g e s S n A k : V) :=
  ∃ B, play g e s S n B k ∧ zget B k ∈ s ∧
    cmp false g e (zget B k) (zget A k)

theorem shorter_arith (g e s S n A : V) : ℒₒᵣ-predicate (shorter g e s S n A) := by
  unfold shorter
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := play g e s S n) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := cmp false)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

namespace certificate
variable (d : certificate g e s S m B)

include d in
theorem replay (nm : n ≤ m) : ∀ i, i ≤ m → shorter g e s S n B i := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    exact shorter_arith _ _ _ _ _ _
  · intro _
    obtain ⟨A,ha⟩ := constant_array (zget S n) 1
    have eq := ha 0 _root_.zero_lt_one
    refine ⟨A,⟨eq,by simp⟩,?_,?_⟩
    · rw [eq]
      exact d.column.mem nm
    have le := (d.1.rep.le _ _).mpr (d.first nm)
    rw [eq,← d.column.val nm,← point_val d.1 (d.bounds 0 zero_le).1]
    exact le
  intro i ih hi
  have lt := lt_iff_succ_le.mpr hi
  obtain ⟨A,old,mem,le⟩ := ih lt.le
  obtain ⟨x,hx,mv,eq⟩ := d.2.2.2 i lt
  let p : Labels s := ⟨x,hx⟩
  let b : Labels s := ⟨zget A i,mem⟩
  let c : Labels s := ⟨zget B i,(d.bounds i lt.le).1⟩
  have low := (d.1.rep.le b c).mp le
  have small := (d.1.table.left_end p).le ((d.1.table.left_end p).le low)
  have ok : move g e s S n x (zget A i) := by
    refine ⟨mv.1,fun h => mv.2.1 ?_,fun h => mv.2.2.1 ?_,
      fun j hj => mv.2.2.2 j (hj.trans_le nm)⟩
    · let a := d.1.table.op p ⟨zget S 0,d.column.mem zero_le⟩
      exact (d.1.rep.le a c).mpr (d.1.table.le_trans ((d.1.rep.le a b).mp h) low)
    exact (d.1.rep.le d.1.table.e (d.1.table.op p (d.1.table.op p c))).mpr
      (d.1.table.le_trans ((d.1.rep.le d.1.table.e (d.1.table.op p (d.1.table.op p b))).mp h) small)
  obtain ⟨D,next,last⟩ := append old hx ok
  refine ⟨D,next,?_,?_⟩
  · rw [last]
    exact (d.1.table.op p (d.1.table.op p b)).property
  rw [last,eq]
  exact (d.1.rep.le (d.1.table.op p (d.1.table.op p b))
    (d.1.table.op p (d.1.table.op p c))).mpr small

include d in
theorem truncate (nm : n ≤ m) : ∃ A, certificate g e s S n A := by
  obtain ⟨A,h,_⟩ := d.replay nm n nm
  have size := add_le_add_left nm 1
  exact ⟨A,d.1,⟨fun i hi => d.2.1.1 i (hi.trans_le size),
    fun i hi j hj => d.2.1.2 i (hi.trans_le size) j (hj.trans_le size)⟩,h⟩

end certificate

theorem check_of_certificate (d : certificate g e s S n B) : ∃ w, check n w := by
  let w := ⟪⟪g,e⟫,⟪s,S⟫,B⟫
  have top := lt_add_one w
  have a := (le_pair_left ⟪g,e⟫ ⟪⟪s,S⟫,B⟫).trans_lt top
  have b := (le_pair_right ⟪g,e⟫ ⟪⟪s,S⟫,B⟫).trans_lt top
  have c := (le_pair_left ⟪s,S⟫ B).trans_lt b
  exact ⟨w+1,.inr ⟨g,(le_pair_left _ _).trans_lt a,e,(le_pair_right _ _).trans_lt a,
    s,(le_pair_left _ _).trans_lt c,S,(le_pair_right _ _).trans_lt c,
    B,(le_pair_right _ _).trans_lt b,d⟩⟩

end Cardinals.Triples.OneColumn
end
