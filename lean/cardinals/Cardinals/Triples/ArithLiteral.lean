module

public import Cardinals.Triples.ArithProgram

/-!
# Comparing a qualified record with both signs of a compiled arithmetic literal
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

open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {N m n k : V}

theorem at_args (recT : D.Realized T a) (bank : D.Bank N m b)
    (hr : (ℒₛₑₜ).IsRel k 0) (hv : IsSemitermVec ℒₛₑₜ k n v) (fit : Fit b c n)
    (shape : c = qqRel k 0 v ∨ c = qqNRel k 0 v)
    (ha : Accepts D.L (width m n) (point D.t T 0) u) :
    (D.rows.pos.holds T ⟪a,argsAt n v u⟫ ↔ D.signs.pos.holds T (argsAt n v u)) ∧
    (D.rows.neg.holds T ⟪a,argsAt n v u⟫ ↔ D.signs.neg.holds T (argsAt n v u)) := by
  have small : ⟪k,(0 : V),v⟫ ≤ N := by
    rw [← bank.2.1]
    rcases shape with rfl|rfl
    · exact (le_pair_right 0 _).trans ((lt_add_one _).le.trans fit.code)
    exact (le_pair_right 1 _).trans ((lt_add_one _).le.trans fit.code)
  have h0 : (0 : V) < k := by rw [(Names.rels hr).1]; simp
  have h1 : (1 : V) < k := by rw [(Names.rels hr).1]; simp
  have l := position_lt (hv.nth h0) (bank.1 k 0 v small).1
  have r := position_lt (hv.nth h1) (bank.1 k 0 v small).2
  have valid : D.K.valid (point D.t T 0) (argsAt n v u) :=
    (D.L.prod_valid D.L _ _ _).mpr ⟨ha.2 _ l,ha.2 _ r⟩
  have ans := recT.2.2.2.2.2.1 _ valid
  exact ⟨ans.1,ans.2.1⟩

theorem column (recT : D.Realized T a) (bank : D.Bank N m b) (fit : Fit b c n) :
    Column D.t (rankAt b c) T := by
  apply recT.1.edge.target.truncate
  exact (bank.2.2.2.2.1.high fit.code).le.trans bank.2.2.1.le

theorem literal (recT : D.Realized T a) (bank : D.Bank N m b)
    (hr : (ℒₛₑₜ).IsRel k 0) (hv : IsSemitermVec ℒₛₑₜ k n v) (fit : Fit b (qqRel k 0 v) n)
    (ha : Accepts D.L (width m n) (point D.t T 0) u) :
    (bitAt b 11 ⟪qqRel k 0 v,n,T,u⟫ ↔ D.rows.pos.holds T ⟪a,argsAt n v u⟫) ∧
    (bitAt b 12 ⟪qqRel k 0 v,n,T,u⟫ ↔ D.rows.neg.holds T ⟪a,argsAt n v u⟫) := by
  have read := D.at_args recT bank hr hv fit (.inl rfl) ha
  have law := (bank.2.2.2.2.2.1 n k 0 v hr hv).1 fit T u (D.column recT bank fit) ha
  simp [dispatch,Tuples.side] at law
  exact ⟨law.1.trans read.1.symm,law.2.trans read.2.symm⟩

theorem negative_literal (recT : D.Realized T a) (bank : D.Bank N m b)
    (hr : (ℒₛₑₜ).IsRel k 0) (hv : IsSemitermVec ℒₛₑₜ k n v) (fit : Fit b (qqNRel k 0 v) n)
    (ha : Accepts D.L (width m n) (point D.t T 0) u) :
    (bitAt b 11 ⟪qqNRel k 0 v,n,T,u⟫ ↔ D.rows.neg.holds T ⟪a,argsAt n v u⟫) ∧
    (bitAt b 12 ⟪qqNRel k 0 v,n,T,u⟫ ↔ D.rows.pos.holds T ⟪a,argsAt n v u⟫) := by
  have read := D.at_args recT bank hr hv fit (.inr rfl) ha
  have law := (bank.2.2.2.2.2.1 n k 0 v hr hv).2 fit T u (D.column recT bank fit) ha
  simp [dispatch,Tuples.side] at law
  exact ⟨law.1.trans read.2.symm,law.2.trans read.1.symm⟩

end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
