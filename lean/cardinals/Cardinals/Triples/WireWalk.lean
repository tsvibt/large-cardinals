module

public import Cardinals.Triples.WireSpacing

/-!
# Successor of a square pairing index needs only order, zero and successor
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

namespace Wire

theorem pair_inj {u v : V} (e : ⟪x,y⟫ = ⟪u,v⟫) : x = u ∧ y = v :=
  ⟨by simpa using congrArg pi₁ e,by simpa using congrArg pi₂ e⟩

theorem across (h : x+1 < y) : ⟪x+1,y⟫ = ⟪x,y⟫+1 := by
  rw [pair,ite_eq_left h,pair,ite_eq_left ((lt_add_one x).trans h),add_assoc]

theorem turn (x : V) : ⟪x+1,0⟫ = ⟪x,x+1⟫+1 := by
  rw [pair,ite_eq_right (not_lt_of_ge zero_le),pair,ite_eq_left (lt_add_one x),add_zero,add_assoc]

theorem down (h : y < x) : ⟪x,y+1⟫ = ⟪x,y⟫+1 := by
  rw [pair,ite_eq_right (not_lt_of_ge (lt_iff_succ_le.mp h)),pair,ite_eq_right (not_lt_of_ge h.le)]
  ac_rfl

theorem diagonal (x : V) : ⟪0,x+1⟫ = ⟪x,x⟫+1 := by
  rw [pair,ite_eq_left (zero_le.trans_lt (lt_add_one x)),pair,
    ite_eq_right (_root_.lt_irrefl x),add_zero]
  rw [mul_add,mul_one,add_mul,one_mul]
  ac_rfl

/-- This proof is internal to either arithmetic structure. It never
applies the projection to an arbitrary sum or product. -/
theorem step_pair {U : Type*} [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (f : V → U) (fz : f 0 = 0) (fx : f (x+1) = f x+1) (fy : f (y+1) = f y+1)
    (hxy : x+1 < y → f (x+1) < f y) (hyx : y < x → f y < f x)
    (e : ⟪u,v⟫ = ⟪x,y⟫+1) : ⟪f u,f v⟫ = ⟪f x,f y⟫+1 := by
  rcases lt_trichotomy x y with h|rfl|h
  · rcases (lt_iff_succ_le.mp h).eq_or_lt with rfl|lt
    · obtain ⟨rfl,rfl⟩ := pair_inj (e.trans (turn x).symm)
      rw [fx,fz,turn]
    obtain ⟨rfl,rfl⟩ := pair_inj (e.trans (across lt).symm)
    have less := hxy lt
    rw [fx] at less ⊢
    exact across less
  · obtain ⟨rfl,rfl⟩ := pair_inj (e.trans (diagonal x).symm)
    rw [fz,fx,diagonal]
  obtain ⟨rfl,rfl⟩ := pair_inj (e.trans (down h).symm)
  rw [fy,down (hyx h)]

end Wire

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
