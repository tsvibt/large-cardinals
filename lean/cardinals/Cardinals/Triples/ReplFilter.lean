module

public import Cardinals.Triples.ReplRange

/-!
# Use Separation at a shifted formula to cut the image from any bound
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

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

/-- With y bound and X in the first free slot, ask whether some x ∈ X
satisfies the original graph with y. The old free variables start at slot 1. -/
def inDomain : V := qqRel 2 1 ?[qqBvar 0,qqFvar 0]
def imageCode (t : V) := qqExs (qqAnd inDomain (Bootstrapping.shift ℒₛₑₜ t))

theorem domain_vec : IsSemitermVec ℒₛₑₜ (2 : V) 2 ?[qqBvar 0,qqFvar 0] := by
  simp

theorem domain_form : IsSemiformula ℒₛₑₜ (2 : V) inDomain :=
  IsSemiformula.rel.mpr ⟨binary_rel (.inr rfl),domain_vec⟩

theorem image_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ 1 (imageCode t) := by
  apply IsSemiformula.exs.mpr
  rw [show (1 : V)+1 = 2 by norm_num]
  exact IsSemiformula.and.mpr ⟨domain_form,sf.shift⟩

theorem Truth.domain (sat : Truth N E S) (b : inDomain+2 ≤ N) (x y X I : V) :
    S inDomain 2 (prepend x (prepend y (prepend X I))) ↔ Member E x X := by
  have h := sat.rel _ _ _ _ (prepend x (prepend y (prepend X I)))
    (binary_rel (.inr rfl)) domain_vec b
  simpa [addrVal,free_position,bound_position,Interpreted,hd_addr,addr2,inDomain] using h

theorem Truth.image_iff (sat : Truth N E S) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : imageCode t+1 ≤ N) (I X y : V) :
    S (imageCode t) 1 (prepend y (prepend X I)) ↔ Output E S t I X y := by
  have eq : (1 : V)+1 = 2 := by norm_num
  let u := qqAnd (inDomain : V) (Bootstrapping.shift ℒₛₑₜ t)
  have f : IsSemiformula ℒₛₑₜ (1+1) u := by
    rw [eq]
    exact IsSemiformula.and.mpr ⟨domain_form,sf.shift⟩
  have d : u+(1+1) ≤ N := bindBudget b (by simp [imageCode,u])
  unfold imageCode
  rw [sat.exs _ _ _ b f,eq]
  rw [eq] at d
  refine exists_congr fun x => and_congr Iff.rfl ?_
  have mv : Move 2 (prepend x (prepend y I)) (prepend x (prepend y (prepend X I))) := by
    simpa only [zero_add,eq] using ((Move.insert X I).lift y).lift x
  unfold u at d
  rw [sat.conj _ _ _ _ d domain_form sf.shift,sat.domain (subBudget d (by simp)),
    sat.move mv sf a (subBudget d (by simp))]
  rfl

/-- One witness for each literal input is enough. The bounding row may
contain bad names, duplicates and values outside the image. -/
def Covers (E : V → V → Prop) (S : V → V → V → Prop) (t I X b : V) :=
  ∀ x, E x X → ∃ y, E y b ∧ Good E y ∧ Graph S t I x y

theorem Model.contains_output (A : Model N E S) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (fn : IsFunction E S t I) (cov : Covers E S t I X b)
    (hy : Good E y) (o : Output E S t I X y) : Member E y b := by
  obtain ⟨x,hx,⟨j,hj,rel⟩,xy⟩ := o
  obtain ⟨z,hz,gz,jz⟩ := cov j hj
  have eq : Equivalent E I I := fun i => A.world.refl _
  have xz := (A.truth.exchange A.arithmetic A.world sf a
    ((eq.cons (A.world.refl z)).cons rel)).mpr jz
  obtain ⟨w,_,_,uniq⟩ := fn x hx
  exact ⟨z,hz,A.world.trans (uniq y hy xy) (uniq z gz xz).symm⟩

theorem Model.filter_image (A : Model N E S) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : imageCode t+1 ≤ N) (fn : IsFunction E S t I)
    (cut : Cuts E (Good E)) {r : V} (cov : Covers E S t I X r) :
    HasImage E S t I X := by
  obtain ⟨B,keep⟩ := cut r
  have good : Good E B := good_of_down fun j hj => ((keep j).mp hj).2
  obtain ⟨Y,hy,mem⟩ := A.separation _ (image_form sf) b (prepend X I) B good
  refine ⟨Y,hy,fun y gy => ?_⟩
  rw [mem,A.truth.image_iff sf a b]
  refine and_iff_right_of_imp fun out => ?_
  obtain ⟨j,hj,eq⟩ := A.contains_output sf a fn cov gy out
  exact ⟨j,(keep j).mpr ⟨hj,A.world.respects gy eq⟩,eq⟩

theorem Model.image_covers (A : Model N E S) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (fn : IsFunction E S t I) (hx : Good E X)
    (img : HasImage E S t I X) : ∃ b, Covers E S t I X b := by
  obtain ⟨Y,gY,h⟩ := img
  refine ⟨Y,fun x hX => ?_⟩
  have gx := A.world.down hx hX
  obtain ⟨y,gy,xy,_⟩ := fn x gx
  obtain ⟨j,jY,eq⟩ := (h y gy).mpr ⟨x,gx,A.world.literal hX,xy⟩
  have same : Equivalent E I I := fun i => A.world.refl _
  exact ⟨j,jY,A.world.down gY jY,(A.truth.exchange A.arithmetic A.world sf a
    ((same.cons eq).cons (A.world.refl x))).mp xy⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
