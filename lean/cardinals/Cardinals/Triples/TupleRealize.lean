module

public import Cardinals.Triples.TupleNumeric
public import Cardinals.Triples.TupleFill

/-!
# Realizing all the numerical parameters at one column

The bounds range over the actual bound and free blocks, which can
both be nonstandard. The tuple is unique as a tuple of label indices
and every one of its coordinates satisfies the genuine low guard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open Signs
namespace Numeric
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    {x a n h S : V}

include hb in
theorem indices (hx : x ∈ carrier w) :
    ∃ R, ∀ i, Present t H B x i → Ground.CodeAt t H B d x i (zget R i) := by
  have ar : ℒₒᵣ-relation[V] (fun i a => Present t H B x i → Ground.CodeAt t H B d x i a) := by
    have := (Ground.pool t H B d).valid_def
    unfold Ground.CodeAt
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := (Ground.pool t H B d).valid) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
    infer_instance
  obtain ⟨R,get⟩ := array_choice (n := carrier w+1) ar (by
    intro i _
    by_cases hi : Present t H B x i
    · obtain ⟨a,ha⟩ := Ground.number t hb H B d hx hi
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hi h).elim⟩)
  exact ⟨R,fun i p => get i (le_iff_lt_succ.mp (Ground.present_bound t p hx)) p⟩

def Represents (A : Names V) (η : V → V) (D n e S a : V) :=
  Accepts (baseSlots t B H hb d) (width D n) (point t S 0) a ∧
  Every (guard t B H hb d) (width D n) S a ∧
  (∀ i < n, LabelsPA.fieldAt (item a i) 5 = η (A.bound e i)) ∧
  (∀ i ≤ D, LabelsPA.fieldAt (item a (i+n)) 5 = η (A.param e i))

theorem realize (A : Names V) {η : V → V} (ar : ℒₒᵣ-function₁[V] η) (D n e S : V)
    (bv : ∀ i < n, Present t H B (point t S 0) (η (A.bound e i)))
    (fv : ∀ i ≤ D, Present t H B (point t S 0) (η (A.param e i))) :
    ∃! a, Represents t B H hb d A η D n e S a := by
  obtain ⟨R,codes⟩ := indices t B H hb d (point t S 0).property
  let ρ := fun i => zget R (η i)
  have dr : ℒₒᵣ-function₁ ρ := by
    unfold ρ
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := η); infer_instance
  obtain ⟨a,last,ok⟩ := populate A dr D n e
  have valid : ∀ i < width D n, (baseSlots t B H hb d).valid (point t S 0) (item a i) := by
    apply ok.everywhere (P := (baseSlots t B H hb d).valid (point t S 0))
    · exact fun i hi => ⟨(codes _ (bv i hi)).1,(codes _ (bv i hi)).2.1⟩
    exact fun i hi => ⟨(codes _ (fv i hi)).1,(codes _ (fv i hi)).2.1⟩
  refine ⟨a,⟨⟨last,valid⟩,fun i hi => guard_holds t B H hb d (valid _ hi),?_,?_⟩,?_⟩
  · intro i hi
    rw [ok.1 i hi]
    exact (codes _ (bv i hi)).2.2
  · intro i hi
    rw [ok.2 i hi]
    exact (codes _ (fv i hi)).2.2
  intro a' other
  have eq : Matches A ρ D n e a' := by
    constructor
    · intro i hi
      have low : n ≤ width D n := by unfold width; rw [add_comm]; exact le_self_add
      have va := other.1.2 i (hi.trans_le low)
      exact Ground.unique t hb H B d (a := item a' i)
        ⟨va.1,va.2,other.2.2.1 i hi⟩ (codes _ (bv i hi))
    intro i hi
    have va := other.1.2 (i+n) (add_lt_add_left (le_iff_lt_succ.mp hi) n)
    exact Ground.unique t hb H B d (a := item a' (i+n))
      ⟨va.1,va.2,other.2.2.2 i hi⟩ (codes _ (fv i hi))
  apply Tuples.unique _ _ _ other.1.1 last
  intro i hi
  rcases lt_or_ge i n with lt | ge
  · rw [eq.1 i lt,ok.1 i lt]
  obtain ⟨j,e'⟩ := le_iff_exists_add.mp ge
  rw [add_comm] at e'
  rw [e'] at hi ⊢
  have hj : j ≤ D := by
    by_contra no
    exact hi.not_ge (add_le_add_left (lt_iff_succ_le.mp (lt_of_not_ge no)) n)
  rw [eq.2 _ hj,ok.2 _ hj]

end Numeric

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
