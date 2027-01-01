module

public import Cardinals.Triples.PriorBits

/-!
# Monotonicity at literal leaves, including repeated variables
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

variable {F G : Signs (L.prod L) (1+1)}

theorem dispatch_up (f : F.Increasing (pairs R)) (g : G.Increasing (pairs R))
    (col : Column t (1+1) S) (ha : (L.prod L).valid (point t S 0) a)
    (hd : (L.prod L).valid (point t S 0) d) (rel : (pairs R).rel (point t S 0) a d)
    (hit : dispatch F G u i S a) : dispatch F G u i S d := by
  have move {A : Signs (L.prod L) (1+1)} (inc : A.Increasing (pairs R)) :
      side A i S a → side A i S d :=
    fun h => h.imp (fun p => ⟨p.1,inc.1 col ha hd rel p.2⟩)
      (fun p => ⟨p.1,inc.2 col ha hd rel p.2⟩)
  exact hit.imp (fun h => ⟨h.1,move f h.2⟩) (fun h => ⟨h.1,move g h.2⟩)

theorem leaf (f : F.Increasing (pairs R)) (g : G.Increasing (pairs R))
    (size : Enough D (limit b)) (fit : Fit b c n)
    (hr : (ℒₛₑₜ).IsRel k u) (hv : IsSemitermVec ℒₛₑₜ k n v) (small : ⟪k,u,v⟫ ≤ c)
    (read : Sees F G D b c n u v i j) : Grows L R D b 11 12 c n := by
  have h0 : (0 : V) < k := by rw [(Names.rels hr).1]; simp
  have h1 : (1 : V) < k := by rw [(Names.rels hr).1]; simp
  have l := position_lt (hv.nth h0) (size k u v (small.trans fit.code)).1
  have rgt := position_lt (hv.nth h1) (size k u v (small.trans fit.code)).2
  have rise (S a d : V) (col : Column t (rankAt b c) S)
      (ha : Accepts L (width D n) (point t S 0) a)
      (hd : Accepts L (width D n) (point t S 0) d)
      (rel : across R (width D n) (point t S 0) a d) (y : V) :
      dispatch F G u y S (argsAt n v a) → dispatch F G u y S (argsAt n v d) := by
    apply dispatch_up f g (col.truncate (two_le b c))
      ((arguments L D n v l rgt).valid _ _ ha) ((arguments L D n v l rgt).valid _ _ hd)
    simp only [pairs,arguments,argsAt,pi₁_pair,pi₂_pair]
    exact ⟨rel _ l,rel _ rgt⟩
  unfold Sees bitAt at read
  simp only [pi₁_pair,pi₂_pair] at read
  exact ⟨fun S a d col ha hd rel hit =>
    (read S d col hd).1.mpr (rise S a d col ha hd rel i ((read S a col ha).1.mp hit)),
    fun S a d col ha hd rel hit =>
    (read S d col hd).2.mpr (rise S a d col ha hd rel j ((read S a col ha).2.mp hit))⟩

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
