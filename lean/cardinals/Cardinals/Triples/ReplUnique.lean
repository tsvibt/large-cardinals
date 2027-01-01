module

public import Cardinals.Triples.ReplCodes

/-!
# Uniqueness for a binary matrix refers to equality in the quotient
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

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

def Graph (S : V → V → V → Prop) (t I x y : V) := S t 2 (prepend x (prepend y I))

def IsFunction (E : V → V → Prop) (S : V → V → V → Prop) (t I : V)
    (Dom : V → Prop := Good E) :=
  ∀ x, Dom x → ∃ y, Dom y ∧ Graph S t I x y ∧
    ∀ z, Dom z → Graph S t I x z → Related E z y

theorem a0 : (0 : V) < 2 := Syntax.lt0.trans Syntax.lt1
theorem a1 : (1 : V) < 2 := Syntax.lt1

theorem flip_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ 2 (flipArgs t) := sf.subst (terms_at a1 a0)

theorem other_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ (2+1) (checkOther t) :=
  IsSemiformula.or.mpr ⟨((flip_form sf).subst
    (terms_at (a0.trans (lt_add_one 2)) (lt_add_one 2))).neg,
    IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),
      terms_at (a0.trans (lt_add_one 2)) (a1.trans (lt_add_one 2))⟩⟩

theorem check_form_one (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ 2 (checkOne t) :=
  IsSemiformula.and.mpr ⟨(flip_form sf).subst (terms_at a0 a1),
    IsSemiformula.all.mpr (other_form sf)⟩

theorem unique_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ 0 (uniqueCode t) := by
  rw [one_eq]
  exact IsSemiformula.all.mpr (IsSemiformula.exs.mpr (by
    rw [show (0 : V)+1+1 = 2 by norm_num]; exact check_form_one sf))

theorem free_two (x y I k : V) :
    zget (prepend x (prepend y I)) (k+2) = zget I k := by
  rw [show (2 : V) = 1+1 by norm_num,← add_assoc,tl_addr,tl_addr]

theorem Truth.flip (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : flipArgs t+2 ≤ N) (x y I : V) :
    S (flipArgs t) 2 (prepend y (prepend x I)) ↔ Graph S t I x y := by
  simpa only [flipArgs,atArgs,Graph,addr1,hd_addr] using sat.atArgs_iff sf a a1 a0 b (free_two y x I)

theorem Truth.check_other (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (f : flipArgs t+2 ≤ N) (d : atArgs (flipArgs t) 0 2+(2+1) ≤ N)
    (b : checkOther t+(2+1) ≤ N) (x y z I : V) :
    S (checkOther t) (2+1) (prepend z (prepend y (prepend x I))) ↔
      (Graph S t I x z → Related E z y) := by
  have h := lt_add_one (2 : V)
  have g := a0.trans h
  have k := a1.trans h
  have eq : IsSemiformula ℒₛₑₜ (2+1 : V) sameOut :=
    IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),terms_at g k⟩
  have free (j : V) : zget (prepend z (prepend y (prepend x I))) (j+(2+1)) = zget I j := by
    rw [← add_assoc,tl_addr,free_two]
  unfold checkOther at b ⊢
  rw [sat.implies (show IsSemiformula ℒₛₑₜ (2+1) (atArgs (flipArgs t) 0 2) from
      (flip_form sf).subst (terms_at g h)) eq d b,
    sat.atArgs_iff (flip_form sf) f g h d free,hd_addr,addr2,sat.flip sf a f]
  have eb : sameOut+(2+1) ≤ N := subBudget b (by simp [imp])
  have he := sat.rel _ _ _ _ (prepend z (prepend y (prepend x I)))
    (binary_rel (.inl rfl)) (terms_at g k) eb
  refine imp_congr Iff.rfl ?_
  simpa [addrVal,bound_position,sameOut,Interpreted,hd_addr,addr1] using he

theorem Truth.unique_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (f : flipArgs t+2 ≤ N) (d : atArgs (flipArgs t) 0 2+(2+1) ≤ N)
    (b : uniqueCode t+0 ≤ N) (I : V) :
    S (uniqueCode t) 0 I ↔ IsFunction E S t I Dom := by
  rw [one_eq] at b ⊢
  have eq : (0 : V)+1+1 = 2 := by norm_num
  have one : IsSemiformula ℒₛₑₜ (0+1+1) (checkOne t) := eq.symm ▸ check_form_one sf
  have e : qqExs (checkOne t)+(0+1) ≤ N := bindBudget b (by simp)
  have c : checkOne t+(0+1+1) ≤ N := bindBudget e (by simp)
  rw [sat.all _ _ _ b (IsSemiformula.exs.mpr one)]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [sat.exs _ _ _ e one,eq]
  rw [eq] at c
  have r : qqAll (checkOther t)+2 ≤ N := subBudget c (by simp [checkOne])
  have l : atArgs (flipArgs t) 0 1+2 ≤ N := subBudget c (by simp [checkOne])
  have u : IsSemiformula ℒₛₑₜ 2 (atArgs (flipArgs t) 0 1) := (flip_form sf).subst (terms_at a0 a1)
  refine exists_congr fun y => and_congr Iff.rfl ?_
  unfold checkOne at c ⊢
  rw [sat.conj _ _ _ _ c u (IsSemiformula.all.mpr (other_form sf)),
    sat.atArgs_iff (flip_form sf) f a0 a1 l (free_two y x I),hd_addr,addr1,sat.flip sf a f,
    sat.all _ _ _ r (other_form sf)]
  exact and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun _ =>
    sat.check_other sf a f d (bindBudget r (by simp)) x y z I)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
