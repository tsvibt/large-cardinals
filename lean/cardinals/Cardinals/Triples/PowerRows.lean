module

public import Cardinals.Triples.PowerOuter

/-!
# Restrict the collector to subrows and bound every separation instance at once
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
variable {P : V → Prop}


def subsetBody : V := qqOr (missingAt 0 1) (qqRel 2 1 ?[qqBvar 0,qqFvar 0])
def subsetCode : V := qqAll subsetBody

theorem subset_form : IsSemiformula ℒₛₑₜ (1+1 : V) subsetBody := by
  simp [subsetBody,missingAt,binary_rel (V := V) (r := 1) (.inr rfl)]

theorem Compositional.subset_iff (sat : Compositional N P) (bd : subsetCode+1 ≤ N) (j x : V) :
    P ⟪subsetCode,1,prepend j (prepend x 0)⟫ ↔ ∀ t, interp P 1 t j → interp P 1 t x := by
  have b : subsetBody+(1+1) ≤ N := bindBudget bd (by simp [subsetCode])
  refine (sat.quantifiers.all _ _ _ bd subset_form).trans (forall_congr' fun t => ?_)
  have h1 := lt_add_one (1 : V)
  have h0 := _root_.zero_lt_one.trans h1
  have rel := binary_rel (V := V) (r := 1) (.inr rfl)
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) (1+1) ?[qqBvar 0,qqFvar 0] := by simp
  have atom := sat.atoms.rel _ _ _ _ (prepend t (prepend j (prepend x 0))) rel vec
    (subBudget b (by simp [subsetBody]))
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,free_position,zero_add,
    tl_addr,hd_addr] at atom
  have eqx : zget (prepend t (prepend j (prepend x 0))) (1+1) = x := by
    rw [tl_addr,addr1]
  have h := sat.booleans.disj _ _ _ (prepend t (prepend j (prepend x 0))) b
    (missing_form h0 h1) (IsSemiformula.rel.mpr ⟨rel,vec⟩)
  rw [sat.missing h0 h1 (subBudget b (by simp [subsetBody])),addr1,hd_addr] at h
  refine h.trans ?_
  have a : P ⟪qqRel 2 1 ?[qqBvar 0,qqFvar 0],1+1,prepend t (prepend j (prepend x 0))⟫ ↔
      interp P 1 t x := by simpa only [tl_addr,addr1,eqx] using atom
  rw [a]
  tauto

def Subrow (P : V → Prop) (z x : V) := ∀ j, interp P 1 j z → interp P 1 j x
def SameRow (P : V → Prop) (z t : V) := ∀ j, interp P 1 j z ↔ interp P 1 j t

structure PowerRow (P : V → Prop) (x y : V) : Prop where
  sound : ∀ z, interp P 1 z y → Subrow P z x
  covers : ∀ t, Subrow P t x → ∃ z, interp P 1 z y ∧ SameRow P z t

def PowerRows (P : V → Prop) := ∀ x l, ∃ y ≥ l, PowerRow P x y

theorem powers_of_collectors (sat : Compositional N P) (sep : Separation k P)
    (env : Collectors P) (small : subsetCode ≤ k) (bd : subsetCode+1 ≤ N) :
    PowerRows P := by
  intro x l
  obtain ⟨w,_,all⟩ := env x 0
  have sf : IsSemiformula ℒₛₑₜ (1 : V) subsetCode := by
    simpa [subsetCode] using (subset_form (V := V))
  obtain ⟨y,high,hy⟩ := sep subsetCode small sf w (prepend x 0) l
  have mem (z : V) : interp P 1 z y ↔ interp P 1 z w ∧ Subrow P z x :=
    (hy z).trans (and_congr Iff.rfl (sat.subset_iff bd z x))
  refine ⟨y,high,fun z h => ((mem z).mp h).2,fun t sub => ?_⟩
  obtain ⟨z,hz,h⟩ := all t
  exact ⟨z,(mem z).mpr ⟨hz,fun j hj => ((h j).mp hj).1⟩,
    fun j => (h j).trans (and_iff_right_of_imp (sub j))⟩

def CollectedSeparation (N : V) (P : V → Prop) :=
  ∀ x l, ∃ y ≥ l, PowerRow P x y ∧
    ∀ u ≤ N, IsSemiformula ℒₛₑₜ 1 u → ∀ I, ∃ z, interp P 1 z y ∧ SubsetAt P u x I z

theorem PowerRows.collected (power : PowerRows P) (sep : Separation N P) :
    CollectedSeparation N P := by
  intro x l
  obtain ⟨y,high,hy⟩ := power x l
  refine ⟨y,high,hy,fun u hu sf I => ?_⟩
  obtain ⟨t,_,ht⟩ := sep u hu sf x I 0
  obtain ⟨z,hz,eq⟩ := hy.covers t (fun j hj => ((ht j).mp hj).1)
  exact ⟨z,hz,fun j => (eq j).trans (ht j)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
