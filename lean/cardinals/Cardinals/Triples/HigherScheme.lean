module

public import Cardinals.Triples.HigherModel

/-! Arithmetic soundness of the full external scheme and PA proofs for its finite fragments. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

namespace Higher

/-- Close the ordinary ZF axioms under arbitrary finite uses of the
higher-order reflection construction, including previously added axioms. -/
inductive Axiom : SetTheorySentence → Prop where
  | zf {σ} (mem : σ ∈ 𝗭𝗙) : Axiom σ
  | step (ps : List SetTheorySentence) (ts : List CodedPair.Test)
      (qs : List Query) (n : ℕ) (prev : ∀ σ ∈ ps, Axiom σ) :
      Axiom (assertion ps ts qs n)

def theory : SetTheory := {σ | Axiom σ}

theorem extends_zf : 𝗭𝗙 ⊆ theory := fun _ h => Axiom.zf h

theorem consequence_of_mem {σ : SetTheorySentence} (h : σ ∈ theory) :
    AmbientConsequence σ := by
  change Axiom σ at h
  induction h with
  | zf mem =>
    intro _ _ _ _ _ _ _ _ _ _ z _ _ _ _ _ _
    exact models_theory_iff.mp z _ mem
  | step ps ts qs n _ ih => exact consequence ps ts qs ih n

end Higher

theorem f_implies_higher_fragment (S : Finset SetTheorySentence)
    (h : (S : SetTheory) ⊆ Higher.theory) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S :=
  f_implies_ambient_reflection _ fun _ hp => Higher.consequence_of_mem (h hp)

/-- A single external soundness conclusion for the union. The finite
subset extracted here depends on the given standard proof. -/
theorem higher_scheme_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection Higher.theory := by
  classical
  intro σ hs pr
  obtain ⟨s,sub,fin,der⟩ := Entailment.Compact.finite_provable pr
  have finite := (Set.adjunctiveSet_finite_iff s).mp fin
  let S := finite.toFinset
  have eq : (S : SetTheory) = s := finite.coe_toFinset
  have h : (S : SetTheory) ⊆ Higher.theory := by rwa [eq]
  have refl := (extensionReflection_iff S).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance (f_implies_higher_fragment S h))) (F_iff.mpr f))
  have le : s ⊆ extendZF S := by rw [extendZF,eq]; exact Set.subset_union_right
  exact refl σ hs (Entailment.Axiomatized.weakening le der)

theorem higher_scheme_satisfiable
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable Higher.theory := by
  obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,p⟩ := ambient_pair_of_triples f
  exact satisfiable_intro W (models_theory_iff.mpr fun _ h =>
    Higher.consequence_of_mem h U W Q j i w D p)

end Cardinals.Triples
end
