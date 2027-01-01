module

public import Cardinals.Triples.PriorFour

/-!
# Reading the chosen array at a numerical query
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

theorem lookup (all : OnTrial A N D b U T W)
    (cat : Catalog A N D b U T r) (nums : ∀ j ≤ m, A.Number T j (zget d j))
    (small : c+(n+1+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1+1) c)
    (hq : (par A D n).valid (point A.t U 0) q) (held : (qual A D n).holds U q)
    (hi : i ≤ m) (hj : j ≤ m) :
    let p := (par A D n).extend (point A.t U 0) (point A.t T 0) q
    let a := zget r ⟪c,n,q⟫
    let z := ⟪zget d i,zget d j⟫
    ConsistentAt b c n T p z ∧
    Job.Agrees (bit b 11 c n T p z) (bit b 12 c n T p z)
      (A.rows.pos.holds W (later A T W a z)) (A.rows.neg.holds W (later A T W a z)) := by
  have u := nums i hi
  have v := nums j hj
  have h := cat c n small sf q hq held
  obtain ⟨Z,tail⟩ := all.2.2.2.2.2.2.1
  have recT := h W Z all.2.2.2.2.2.1 tail
  refine ⟨four A all small sf hq held ?_ ?_ ?_,numerical A recT u v⟩
  · exact (A.L.prod_valid A.L _ _ _).mpr ⟨u.1,v.1⟩
  · rw [pi₁_pair]; exact u.2.1
  rw [pi₂_pair]; exact v.2.1

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
