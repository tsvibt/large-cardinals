module

public import Cardinals.Triples.SelectedLabels
public import Cardinals.Triples.SelectionSchedule

/-!
# Canonical representatives of the selected names

Minimize over the named representatives of the same label. Arbitrary raw
codes are allowed as inputs. On a code outside the domain this function
returns the input. The graph is arithmetic in the predicates for the
domain, cells, bottom numbers and the ternary relation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace LabelData
variable (D : LabelData M M M) (P : M → Prop)

def candidate (x y : M) : Prop :=
  (P x → P y ∧ D.sameOn P x y) ∧ (¬P x → y = x)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem candidate_self (x : M) : D.candidate P x x := by
  refine ⟨fun h => ⟨h,?_⟩,fun _ => rfl⟩
  exact (D.sameOn_iff P ⟨x,h⟩ ⟨x,h⟩).mpr rfl

def rep (x : M) := Classical.epsilon (Least (D.candidate P x))

variable (dp : ℒₒᵣ-predicate P) (ds : ℒₒᵣ-relation (D.sameOn P))

include dp ds in
theorem candidate_def : ℒₒᵣ-relation (D.candidate P) := by
  unfold candidate
  definability

include dp ds in
theorem rep_least (x : M) : Least (D.candidate P x) (D.rep P x) := by
  apply Classical.epsilon_spec
  apply least_arith _ ⟨x,D.candidate_self P x⟩
  have := D.candidate_def P dp ds
  apply DefinableRel.comp (P := D.candidate P) <;> infer_instance

include dp ds in
theorem rep_def : ℒₒᵣ-function₁ (D.rep P) := by
  have := D.candidate_def P dp ds
  have g : ℒₒᵣ-relation[M] (fun y x => Least (D.candidate P x) y) := by
    unfold Least
    definability
  exact g.of_iff (fun v => show v 0 = D.rep P (v 1) ↔ _ from
    ⟨fun eq => eq.symm ▸ D.rep_least P dp ds (v 1),
      fun h => h.unique (D.rep_least P dp ds _)⟩)

include dp ds in
theorem rep_named {x : M} (hx : P x) : P (D.rep P x) ∧ D.sameOn P x (D.rep P x) :=
  (D.rep_least P dp ds x).1.1 hx

include dp ds in
theorem rep_eq (x y : Subtype P) :
    D.rep P x = D.rep P y ↔ (D.restrict P).mk x = (D.restrict P).mk y := by
  constructor
  · intro h
    obtain ⟨hx,ax⟩ := D.rep_named P dp ds x.2
    obtain ⟨hy,ay⟩ := D.rep_named P dp ds y.2
    rw [(D.sameOn_iff P x ⟨_,hx⟩).mp ax,(D.sameOn_iff P y ⟨_,hy⟩).mp ay]
    exact congrArg _ (Subtype.ext h)
  intro h
  have same : D.candidate P x = D.candidate P y := by
    funext z
    apply propext
    simp only [candidate,x.2,y.2,true_implies,not_true,false_implies,and_true]
    exact and_congr_right fun hz => by
      rw [D.sameOn_iff P x ⟨z,hz⟩,D.sameOn_iff P y ⟨z,hz⟩,h]
  unfold rep
  rw [same]

include dp ds in
theorem rep_idem (x : M) : D.rep P (D.rep P x) = D.rep P x := by
  by_cases hx : P x
  · obtain ⟨hr,e⟩ := D.rep_named P dp ds hx
    exact ((D.rep_eq P dp ds ⟨x,hx⟩ ⟨_,hr⟩).mpr ((D.sameOn_iff P _ _).mp e)).symm
  have h := (D.rep_least P dp ds x).1.2 hx
  rw [h,h]

end LabelData
end Cardinals.Triples.Selection
end
