module

public import Cardinals.Triples.SepLower

/-!
# Substitution of bound variables with an independent free-variable block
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
variable {t : V}

def Inst (n m v I J : V) :=
  ∀ i < n, addrVal m J v.[i] = zget I i

def Free (n m I J : V) := ∀ i, zget J (i+m) = zget I (i+n)

def Compatible (n m I J c : V) := Free n m I J ∨ (ℒₛₑₜ).IsSemisentence n c

theorem inst_def : ℒₒᵣ-relation₅[V] Inst := by
  have : ℒₒᵣ-function₂[V] nth := FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
  unfold Inst addrVal
  definability

theorem compat_def : ℒₒᵣ-relation₅[V] Compatible := by
  have : ℒₒᵣ-relation[V] (ℒₛₑₜ).IsSemisentence :=
    FFL.FirstOrder.Defined.to_definable ⟨(Language.IsSemisentence.defined (L := ℒₛₑₜ) (V := V)).defined.2⟩
  unfold Compatible Free
  definability

theorem Free.lift (h : Free n m I J) (x : V) : Free (n+1) (m+1) (prepend x I) (prepend x J) := by
  intro i
  rw [← add_assoc,← add_assoc,tl_addr,tl_addr,h i]

theorem bound_shift (ht : IsSemiterm ℒₛₑₜ n t) (x I : V) :
    addrVal (n+1) (prepend x I) (termBShift ℒₛₑₜ t) = addrVal n I t := by
  rcases Selection.Names.vars ht with ⟨i,_,rfl⟩|⟨i,rfl⟩ <;>
    simp [addrVal,bound_position,free_position,← add_assoc,tl_addr]

theorem Inst.lift (h : Inst n m v I J) (hv : IsSemitermVec ℒₛₑₜ n m v) (x : V) :
    Inst (n+1) (m+1) (qVec ℒₛₑₜ v) (prepend x I) (prepend x J) := by
  intro i hi
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · simp [qVec,addrVal,bound_position,hd_addr]
  have lt : i < n := by simpa using hi
  rw [qVec,hv.lh,nth_adjoin_succ,nth_termBShiftVec hv.isUTerm lt,
    bound_shift (hv.nth lt),tl_addr,h i lt]

theorem Inst.on_term (h : Inst n m v I J) (ht : IsSemiterm ℒₛₑₜ n t)
    (old : Free n m I J ∨ termShift ℒₛₑₜ t = t) :
    addrVal m J (termSubst ℒₛₑₜ v t) = addrVal n I t := by
  rcases Selection.Names.vars ht with ⟨i,hi,rfl⟩|⟨i,rfl⟩
  · simpa [addrVal,bound_position] using h i hi
  have agree : Free n m I J := old.resolve_right (by simp)
  simpa [addrVal,free_position] using agree i

theorem Inst.on_arg (h : Inst n m v I J) (hv : IsSemitermVec ℒₛₑₜ k n u) (hi : i < k)
    (old : Free n m I J ∨ termShiftVec ℒₛₑₜ k u = u) :
    addrVal m J (termSubstVec ℒₛₑₜ k v u).[i] = addrVal n I u.[i] := by
  rw [nth_termSubstVec hv.isUTerm hi]
  apply h.on_term (hv.nth hi)
  exact old.imp_right fun eq => by rw [← nth_termShiftVec hv.isUTerm hi,eq]

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
