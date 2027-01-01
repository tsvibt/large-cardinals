module

public import Cardinals.Triples.ClauseScript

/-!
# Internal iteration of prescribed separations from F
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

def Scripted (P : V → Prop) (s m D H G : V) :=
  ∀ i < m, ∀ I, Parameters s D H i I → ∀ j,
    let yes := evaluate P (formulaOf H i) (depthOf H i) I j
    let member := interp P 1 j (s+1+i)
    (zget G i = 0 → (member → yes) ∧ (Covered P (s+1+i) j → yes → member)) ∧
    (zget G i ≠ 0 → (member ↔ interp P 1 j (zget I 0) ∧ yes))

theorem script_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m H G : V) (script : Script s m H)
    (pos : ∀ i < m, zget G i ≠ 0 → 0 < depthOf H i) :
    ∃ M ≥ N, ∃ D, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s ∧
      (∀ i < m, allowedCode M (formulaOf H i) (depthOf H i)) ∧ Scripted P s m D H G := by
  obtain ⟨K,legal,eq⟩ := guarded_script script G pos
  let L := budget N H
  let M := withProbes (budget L K)
  obtain ⟨D,P,_,sat,nums,rows⟩ :=
    traces_in_model model R ar (budget L K) s m (fun _ => K) (script_fits legal L)
  have rq : RequestsAt M s m D K := by
    intro i hi
    obtain ⟨⟨bd,sf⟩,refs⟩ := script_fits legal L D i hi
    exact ⟨⟨bd.trans le_self_add,sf⟩,refs⟩
  have le : L ≤ M := le_self_add.trans le_self_add
  refine ⟨M,le_self_add.trans le,D,P,sat,nums,fun i hi =>
    ⟨(budget_bound N H i).trans le,(script i hi).1⟩,?_⟩
  intro i hi I params j
  obtain ⟨code,dep,refs⟩ := eq i hi
  have par : Parameters s D K i I := by
    unfold Parameters
    rw [dep]
    intro k hk
    rw [refs]
    exact params k hk
  constructor
  · intro zero
    have h := rows i hi I par j
    have same : formulaOf K i = formulaOf H i := by rw [code]; simp [guardCode,mux,zero]
    rw [same,dep] at h
    exact h
  intro nonzero
  have h := rows.separation sat rq hi par (by rw [dep]; exact pos i hi nonzero)
    (u := formulaOf H i) (by rw [code]; simp [guardCode,mux,nonzero])
    (by rw [dep]; exact (script i hi).1) j
  rw [dep] at h
  exact h

theorem separations_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s m H : V) (script : Script s m H)
    (pos : ∀ i < m, 0 < depthOf H i) :
    ∃ M ≥ N, ∃ D, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s ∧
      (∀ i < m, allowedCode M (formulaOf H i) (depthOf H i)) ∧
      ∀ i < m, ∀ I, Parameters s D H i I → ∀ j,
        (interp P 1 j (s+1+i) ↔ interp P 1 j (zget I 0) ∧
          evaluate P (formulaOf H i) (depthOf H i) I j) := by
  obtain ⟨G,get⟩ := constant_array (1 : V) m
  obtain ⟨M,le,D,P,sat,num,fits,run⟩ :=
    script_in_model model R ar N s m H G script (fun i hi _ => pos i hi)
  exact ⟨M,le,D,P,sat,num,fits,fun i hi I par j =>
    (run i hi I par j).2 (by rw [get i hi]; simp)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
