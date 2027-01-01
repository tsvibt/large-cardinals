module

public import Cardinals.Triples.SepLower

/-!
# Moving the first free slot in combined assignments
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

namespace Profile.Matrix

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

def Move (n I J : V) := (∀ i < n, zget J i = zget I i) ∧
  ∀ i, zget J (i+1+n) = zget I (i+n)

theorem move_def : ℒₒᵣ-relation₃[V] Move := by
  unfold Move
  definability

theorem Move.insert (x I : V) : Move 0 I (prepend x I) := by
  simp [Move,tl_addr]

theorem Move.lift (m : Move n I J) (x : V) :
    Move (n+1) (prepend x I) (prepend x J) := by
  refine ⟨?_,fun i => by rw [← add_assoc,← add_assoc,tl_addr,tl_addr,m.2 i]⟩
  intro i hi
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [hd_addr,hd_addr]
  rw [tl_addr,tl_addr,m.1 i (by simpa using hi)]

theorem Move.on_term {t : V} (m : Move n I J) (ht : IsSemiterm ℒₛₑₜ n t) :
    addrVal n J (termShift ℒₛₑₜ t) = addrVal n I t := by
  rcases Selection.Names.vars ht with ⟨i,hi,rfl⟩|⟨i,rfl⟩
  · simpa [addrVal,bound_position] using m.1 i hi
  simpa [addrVal,free_position] using m.2 i

theorem Move.on_arg (m : Move n I J) (hv : IsSemitermVec ℒₛₑₜ k n v) (hi : i < k) :
    addrVal n J (termShiftVec ℒₛₑₜ k v).[i] = addrVal n I v.[i] := by
  rw [nth_termShiftVec hv.isUTerm hi,m.on_term (hv.nth hi)]

theorem remove_head (I : V) : ∃ J, ∀ i, zget J i = zget I (i+1) := by
  have ar : ℒₒᵣ-predicate[V] (fun p => π₁ p < I ∧ π₂ p = zget I (π₁ p+1)) := by
    definability
  obtain ⟨J,mem⟩ := finite_part ar (⟪I,I⟫+1)
  have get (i y : V) : ⟪i,y⟫ ∈ J ↔ i < I ∧ y = zget I (i+1) := by
    rw [mem,pi₁_pair,pi₂_pair]
    exact ⟨And.right,fun h => ⟨lt_succ_iff_le.mpr
      (pair_le_pair h.1.le (h.2.le.trans (get_le I _))),h⟩⟩
  have mapping : IsMapping J := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_domain_iff.mp hx
    exact ⟨a,ha,fun b hb => ((get x b).mp hb).2.trans ((get x a).mp ha).2.symm⟩
  refine ⟨J,fun i => ?_⟩
  rcases lt_or_ge i I with hi|hi
  · exact mapping.zget_eq_of_mem ((get i _).mpr ⟨hi,rfl⟩)
  have ne : i ∉ FFL.FirstOrder.Arithmetic.domain J :=
    fun h => (not_lt_of_ge hi) ((get i _).mp (mapping.zget_mem h)).1
  rw [zget_prop_not (.inr ne),zget_far (hi.trans le_self_add)]

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
