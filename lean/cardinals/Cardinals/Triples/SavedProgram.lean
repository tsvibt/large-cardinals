module

public import Cardinals.Triples.SavedBinder

/-!
# Monotonicity and safety of the common witness program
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

namespace Common
open Signs
variable (D : Trial V)

theorem better (col : Column D.t (1+1) S)
    (inc : Includes D.w (coord D.t S 0) u v) : Better (coord D.t S 0) u v := by
  let X := point D.t S 0
  have live := live_of D.hb (.unit D.t (point D.t D.B D.H)) (x := X) (y := X)
    (by rw [Action.unit_apply]; exact D.t.table.le_refl _) col.start
  have eq : leq D.w (coord D.t S 0) (coord D.t S 0) := (D.t.2.1 _ X.property).2.2
  have law := inc _ (coord D.t S 0) live
  rw [jump,ite_eq_left eq,jump,ite_eq_left eq] at law
  exact law

abbrev order := OnePair.right D.L (job D).R

theorem unchanged (col : Column D.t (1+1) S)
    (rel : ((order D).lift D.L).rel (point D.t S 0) a b) :
    matrix D a ↔ matrix D b := by
  let X := point D.t S 0
  have l := better D col (((job D).filter.includes_iff D.t D.hb (x := X)).mpr rel.1.2.1)
  have rgt := better D col (((job D).filter.includes_iff D.t D.hb (x := X)).mpr rel.1.2.2)
  simp only [matrix,Trial.truth,Cell.arithmetic,pi₁_pair,pi₂_pair,rel.1.1,rel.2,
    l.1,rgt.1,l.field Syntax.lt4.le,rgt.field Syntax.lt4.le]

theorem increasing : (tests D).Increasing ((order D).lift D.L) := by
  constructor
  · intro S a b col _ _ rel yes
    exact (unchanged D col rel).mp yes
  intro S a b col _ _ rel no
  exact (not_congr (unchanged D col rel)).mp no

def program (start : Column D.t D.H D.B) : (job D).Program (unary 0) where
  start := start
  params := anyInput D.L _
  C := anyInput (env D) _
  safe := safe D start
  context := by intros; rfl
  inc := (increasing D).existential (G := guardW D) (by intro _ _ _ _ _ _ _ _; rfl) (by intro _ _ _ _ _ _ _ _; rfl)

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
