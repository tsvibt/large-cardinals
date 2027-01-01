module

public import Cardinals.Triples.InnerTruth
public import Cardinals.Triples.SelectShift

/-!
# Raw codes for unary predicates and binary graphs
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

variable {P : V → Prop} {K : Templates V} {g : V}

/-- The last bound variable of the unary translation becomes the
first free parameter. Shift the other parameters before substitution. -/
def unarySlots : V := ?[qqBvar 0,qqFvar 0]
def unaryCode (u : V) := subst ℒₛₑₜ unarySlots (Bootstrapping.shift ℒₛₑₜ u)

theorem unary_vec : IsSemitermVec ℒₛₑₜ (1+1 : V) 1 unarySlots := by simp [unarySlots]

theorem unary_iff (sat : Compositional B P) (sf : IsSemiformula ℒₛₑₜ (1+1) u)
    (bd : u+(1+1) ≤ B) (b : Bootstrapping.shift ℒₛₑₜ u+(1+1) ≤ B) (d : unaryCode u+1 ≤ B)
    (x a I : V) :
    P ⟪unaryCode u,1,prepend x (prepend a I)⟫ ↔ P ⟪u,1+1,prepend x (prepend a I)⟫ := by
  have mv := ((Move.insert a I).lift a).lift x
  rw [zero_add] at mv
  refine Iff.trans ?_ (raw_shift sat mv sf bd b)
  apply raw_substitute sat _ _ unary_vec sf.shift b d
  · intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with h|rfl
    · have eq : j = 0 := by simpa using h
      rw [eq,unarySlots,nth_adjoin_zero,addrVal,bound_position,hd_addr,hd_addr]
    rw [unarySlots,nth_adjoin_one,nth_adjoin_zero,addrVal,free_position,zero_add,addr1,addr1]
  intro i
  rw [← add_assoc,tl_addr,tl_addr,tl_addr]

/-- The collection test expects [marker,y,x]. The translated graph
expects [x,y,marker]. The output must also be a good name. -/
def reverseSlots : V := ?[qqBvar 2,qqBvar 1,qqBvar 0]
def binaryCode (g u : V) := qqAnd g (subst ℒₛₑₜ reverseSlots u)
def TestsOutput (g : V) := Reads (1+1+1) g (fun E I => Good E (zget I 1))

theorem output_test : ∃ g : V, TestsOutput g := by
  obtain ⟨f,_,hf⟩ := (Uniform.good (V := V) ()) (fun _ => 1+1+1) (fun _ _ => 1)
    (by infer_instance) (fun _ => by infer_instance)
  exact ⟨f 0,hf 0⟩

theorem reverse_vec : IsSemitermVec ℒₛₑₜ (2+1 : V) (1+1+1) reverseSlots := by
  simp [reverseSlots]
  rw [one_add_one_eq_two]

theorem binary_form (hg : TestsOutput g) (sf : IsSemiformula ℒₛₑₜ (2+1) u) :
    IsSemiformula ℒₛₑₜ (1+1+1) (binaryCode g u) :=
  IsSemiformula.and.mpr ⟨hg.1,sf.subst reverse_vec⟩

theorem binary_iff (sat : Compositional B P) (hg : TestsOutput g)
    (sf : IsSemiformula ℒₛₑₜ (2+1) u) (bd : u+(2+1) ≤ B)
    (b : binaryCode g u+(1+1+1) ≤ B) (x y a I : V) :
    AtMarker P (binaryCode g u) I a x y ↔ Good (interp P 1) y ∧
      P ⟪u,2+1,prepend x (prepend y (prepend a I))⟫ := by
  unfold AtMarker binaryCode
  rw [sat.booleans.conj _ _ _ _ b hg.1 (sf.subst reverse_vec),
    hg.2 _ _ sat (subBudget b (by simp [binaryCode]))]
  refine and_congr (by simp only [addr1]) ?_
  apply raw_substitute sat _ _ reverse_vec sf bd (subBudget b (by simp [binaryCode]))
  · intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with h|rfl
    · rw [← one_add_one_eq_two] at h
      rcases (lt_succ_iff_le.mp h).lt_or_eq with h|rfl
      · have eq : i = 0 := by simpa using h
        rw [eq,reverseSlots,nth_adjoin_zero,addrVal,bound_position,hd_addr,addr2]
      rw [reverseSlots,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,addr1,addr1]
    rw [← one_add_one_eq_two,reverseSlots,nth_adjoin_succ,nth_adjoin_one,nth_adjoin_zero,
      addrVal,bound_position,hd_addr,one_add_one_eq_two,addr2]
  intro i
  rw [← one_add_one_eq_two]
  simp only [← add_assoc,tl_addr]

def CodeRoom (T g k : V) :=
  ∀ u ≤ T, Bootstrapping.shift ℒₛₑₜ u+(1+1) ≤ k ∧ unaryCode u+1 ≤ k ∧ binaryCode g u+(1+1+1) ≤ k

theorem code_room (T g : V) : ∃ k, CodeRoom T g k := by
  let cost (u : V) := Bootstrapping.shift ℒₛₑₜ u+(1+1)+(unaryCode u+1)+(binaryCode g u+(1+1+1))
  have ar : ℒₒᵣ-relation[V] (fun u b => b = cost u) := by
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold cost unaryCode binaryCode
    definability
  obtain ⟨k,bound⟩ := bounded_image ar (T+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k,fun u hu => ?_⟩
  obtain ⟨_,h,rfl⟩ := bound u (lt_succ_iff_le.mpr hu)
  unfold cost at h
  exact ⟨le_self_add.trans (le_self_add.trans h.le),le_add_self.trans (le_self_add.trans h.le),
    le_add_self.trans h.le⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
