module

public import Cardinals.Triples.PriorUniform

/-!
# Both sign exclusions at the saved parameters and the actual query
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

namespace TrialOrder
variable (A : Trial V)

def ConsistentAt (b c n T q z : V) :=
  (¬(bit b 11 c n T q z ∧ bit b 12 c n T q z)) ∧
  (¬(bit b 13 c n T q z ∧ bit b 14 c n T q z))

theorem four (all : OnTrial A N D b U T W)
    (small : c+(n+1+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1+1) c)
    (hq : (par A D n).valid (point A.t U 0) q) (held : (qual A D n).holds U q)
    (hz : A.K.valid (point A.t T 0) z)
    (l : A.E.holds T (π₁ z)) (rgt : A.E.holds T (π₂ z)) :
    ConsistentAt b c n T ((par A D n).extend (point A.t U 0) (point A.t T 0) q) z := by
  obtain ⟨bank,past,now,_,edge,path,_,_⟩ := all
  have fit : Fit b c (n+1+1) := small.trans bank.1.2.1.ge
  have cheap := (budget A bank fit sf).2.2.2
  have hi : A.h ≤ cost A.h+1 := by
    unfold cost unary
    calc
      A.h ≤ 0+1+A.h := le_add_self
      _ ≤ 0+1+(0+1+A.h) := le_add_self
      _ ≤ 0+1+(0+1+A.h)+1 := le_self_add
      _ ≤ 0+1+(0+1+A.h)+1+1 := le_self_add
  obtain ⟨X,short,_⟩ := path.split_at (cheap.le.trans hi)
  let p := (par A D n).extend (point A.t U 0) (point A.t T 0) q
  have ok : (par A D n).valid (point A.t T 0) p :=
    (par A D n).extend_valid hq (A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target.start
  have good : (qual A D n).holds T p := (qual A D n).pass edge A.high past.start hq held
  have both := ((par A D n).prod_valid A.K _ _ _).mpr ⟨ok,hz⟩
  have valid := (appendSlots A.L D n).valid _ _ both
  have qualAll : Every A.E (width D (n+1+1)) T (appendPair ⟪p,z⟫) := by
    apply append_all (A.E.holds T) (a := ⟪p,z⟫) (D := D) (n := n)
    · rw [pi₁_pair]; exact good
    · rw [pi₂_pair]; exact l
    rw [pi₂_pair]; exact rgt
  exact (bank.1.2.2.2.2.2.2 c _ small sf).2 T X _ now short valid qualAll

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
