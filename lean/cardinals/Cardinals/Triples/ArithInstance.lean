module

public import Cardinals.Triples.ArithQuery

/-!
# From a chain of three edges to one fully qualified, positive formula label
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

def Realized (T a : V) : Prop :=
  Available D.t D.H D.h D.B T ∧ D.L.valid (point D.t T 0) a ∧
  D.E.holds T a ∧ ¬leq D.w (π₁ a) (base D.w) ∧ ¬leq D.w (boundary a) (base D.w) ∧
  D.Exact T a ∧
  ∀ (j : Action D.t (point D.t D.B D.H)) (U : V), Column D.t (1+1) U →
    D.t.table.le (j.fn (point D.t T 0)) (point D.t U 0) →
      D.Exact U (D.L.push j (point D.t T 0) (point D.t U 0) a)

theorem two_lt : (1+1 : V) < D.h := by
  rw [show (1+1 : V) = 2 by norm_num]
  exact (((Syntax.lt2.trans Syntax.lt3).trans Syntax.lt4).trans (lt_add_one _)).trans_le D.high

theorem realize (av : Available D.t D.H D.h D.B X) (first : Edge D.t D.h X A)
    (into : Edge D.t D.h A S) (step : Edge D.t D.h S T) : ∃ a, D.Realized T a := by
  obtain ⟨ok,full⟩ := D.planted (point D.t X 0) av.start (first.sep zero_le zero_le) into step
  have got := D.admit ok
  have enough : (1+1 : V) ≤ D.h := D.two_lt.le
  refine ⟨_,((av.next first).next into).next step,got.1,full,got.2.2,?_,
    D.exact_index ok (step.target.truncate enough),fun j _ col le => D.exact_image ok j col le⟩
  rw [D.plan.addr (D.plan.here got.2.1)]
  change ¬leq D.w (boundary (D.layout.template _ _)) _
  rw [D.address]
  exact ok.1.1.2.2.1

def Number (T n u : V) :=
  D.L.valid (point D.t T 0) u ∧ D.E.holds T u ∧ π₁ u = base D.w ∧ LabelsPA.fieldAt u 5 = n

theorem number {n m : V} (seen : Present D.t D.H D.B (coord D.t T 0) n)
    (small : m ≤ n) : ∃ u, D.Number T m u := by
  have seen' := Present.down (y := point D.t T 0) seen small
  obtain ⟨u,hu⟩ := Ground.number D.t (b := point D.t D.B D.H) D.hb D.H D.B
    (Cell.policy D.t 5 D.B D.H D.hb (plain V) D.h) (point D.t T 0).property seen'
  exact ⟨u,hu.1,Cell.automatic D.t 5 D.B D.H D.hb (plain V) D.h (S := T) hu.1 hu.2.1,hu.2⟩

theorem evaluate {m n : V} (recT : D.Realized T a) (hu : D.Number T m u) (hv : D.Number T n v) :
    (D.rows.pos.holds T ⟪a,u,v⟫ ↔ D.rel m n) ∧
    (D.rows.neg.holds T ⟪a,u,v⟫ ↔ ¬D.rel m n) := by
  have z := (D.L.prod_valid D.L _ u v).mpr ⟨hu.1,hv.1⟩
  have ans := recT.2.2.2.2.2.1 ⟪u,v⟫ z
  have eq : D.truth ⟪u,v⟫ ↔ D.rel m n := by
    simp only [truth,Cell.arithmetic,pi₁_pair,pi₂_pair,hu.2.2.1,hv.2.2.1,hu.2.2.2,
      hv.2.2.2,true_and]
  exact ⟨ans.1.trans eq,ans.2.1.trans (not_congr eq)⟩


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
