module

public import Cardinals.Triples.SignProgram

/-!
# The sign calculation on internally long programs

Use the arithmetic induction pattern of Hu's LTF/TOP3/MatrixClash.lean.
An entry may use a different product of slots at each index. Only
numeric fields appear in the predicate on which PA induction is run.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Signs
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h i r m k T W a : V} {t : Valid q g e s}
    {L K : Slots t (point t B H)} {D X : RankTest L h}
    {A C : Signs L r} {P : RankTest L r} {N : RankTest L (r+1)}

/-- Uniform arithmetic inspection of the computed entries. The
types of the slot systems need not be encoded in arithmetic. -/
structure Program (t : Valid q g e s) (B H h : V) where
  row : V → Entry t B H h
  costDef : ℒₒᵣ-function₁ (fun j => (row j).cost)
  allowed : ℒₒᵣ-relation₃ (fun j U u =>
    (row j).domain.valid (point t U 0) u ∧ (row j).context.holds U u)
  yes : ℒₒᵣ-relation₃ (fun j => (row j).answer.pos.holds)
  no : ℒₒᵣ-relation₃ (fun j => (row j).answer.neg.holds)
  rejectYes : ℒₒᵣ-relation₃ (fun j => (row j).answer.pos.K.holds)
  rejectNo : ℒₒᵣ-relation₃ (fun j => (row j).answer.neg.K.holds)

namespace Program
variable (P : Program t B H h)

/-- The arithmetic formula does not quantify over Lean tests. -/
def good (j : V) : Prop :=
  ∀ U W u, Available t H h B U → Chain t h (P.row j).cost U W →
    ((P.row j).domain.valid (point t U 0) u ∧ (P.row j).context.holds U u) →
    (¬((P.row j).answer.pos.holds U u ∧ (P.row j).answer.neg.holds U u)) ∧
    (¬((P.row j).answer.pos.K.holds U u ∧ (P.row j).answer.neg.K.holds U u))

theorem good_iff (j : V) : P.good j ↔ (P.row j).correct := by
  constructor
  · intro f
    exact ⟨fun _ _ _ av path hu old => (f _ _ _ av path ⟨hu,old⟩).1,
      fun _ _ _ av path hu old => (f _ _ _ av path ⟨hu,old⟩).2⟩
  intro ok U W u av path held
  exact ⟨ok.direct av path held.1 held.2,ok.dual av path held.1 held.2⟩

theorem good_def : ℒₒᵣ-predicate P.good := by
  have cost := P.costDef
  have allowed := P.allowed
  have yes := P.yes
  have no := P.no
  have y := P.rejectYes
  have n := P.rejectNo
  unfold good
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Chain t)
    · infer_instance
    · apply DefinableFunction₁.comp (F := fun j => (P.row j).cost)
      infer_instance
    all_goals infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := fun j U u =>
      (P.row j).domain.valid (point t U 0) u ∧ (P.row j).context.holds U u) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply Definable.and
    · apply DefinableRel₃.comp (P := fun j => (P.row j).answer.pos.holds) <;> infer_instance
    apply DefinableRel₃.comp (P := fun j => (P.row j).answer.neg.holds) <;> infer_instance
  apply Definable.not
  apply Definable.and
  · apply DefinableRel₃.comp (P := fun j => (P.row j).answer.pos.K.holds) <;> infer_instance
  apply DefinableRel₃.comp (P := fun j => (P.row j).answer.neg.K.holds) <;> infer_instance

def Checked (n : V) : Prop :=
  ∀ j < n, Instruction (fun u => ∃ i < j, P.row i = u) (P.row j)

/-- All computations with locally checked instructions have both
exclusions at every internal row, including nonstandard ones. -/
theorem correct {n j : V} (base : Column t H B) (code : P.Checked n) (small : j < n) :
    (P.row j).correct := by
  have gd := P.good_def
  have ar : ℒₒᵣ-predicate[V] (fun i => i < n → P.good i) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    exact gd
  apply (P.good_iff _).mp
  refine Selection.strong ar ?_ j small
  intro i ih low
  apply (P.good_iff _).mpr
  apply (code i low).check base
  rintro _ ⟨v,lt,rfl⟩
  exact (P.good_iff _).mp (ih v lt (lt.trans low))

theorem output {n j : V} (base : Column t H B) (code : P.Checked n) (small : j < n)
    (out : P.row j = entry D A m) : Safe D A m := by
  have ok := P.correct base code small
  rw [out] at ok
  exact ok

end Program

end Cardinals.Triples.Code.Internal.Signs
end
