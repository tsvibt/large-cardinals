module

public import Cardinals.Triples.SavedEntry

/-!
# An internally finite table from the one-pair test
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
namespace Job
variable (P : Job V)

def obs (x p : V) := Classical.epsilon (fun o : V => ∀ j, j ∈ o ↔ P.entry x p j)

theorem mem_obs (x p j : V) : j ∈ P.obs x p ↔ P.entry x p j := by
  have := P.entry_def
  have ar : ℒₒᵣ-predicate (P.entry x p) := by
    apply DefinableRel₃.comp (P := P.entry) <;> infer_instance
  let A := P.D.pool.scheme.table P.D.w
  let tags : V := {⟪(4 : V),π₁ (face p)⟫,⟪(5 : V),atPos P.D.t (face p) 0⟫,⟪(6 : V),π₂ (face p)⟫}
  let limit := ⟪(3 : V),carrier P.D.w,carrier P.D.w,A,A⟫
  have bounded (i : V) (hit : P.entry x p i) : i < tags + (limit+1) := by
    rcases hit with rfl | rfl | rfl | ⟨d,r,s,z,rfl,hr,hs,hz,_,sign⟩
    · exact (lt_of_mem (show ⟪(4 : V),π₁ (face p)⟫ ∈ tags by simp [tags])).trans_le le_self_add
    · exact (lt_of_mem (show ⟪(5 : V),atPos P.D.t (face p) 0⟫ ∈ tags by simp [tags])).trans_le le_self_add
    · exact (lt_of_mem (show ⟪(6 : V),π₂ (face p)⟫ ∈ tags by simp [tags])).trans_le le_self_add
    have du : ⟪x,π₁ z⟫ ∈ A := hz.1
    have dv : ⟪x,π₂ z⟫ ∈ A := hz.2
    have le : z ≤ ⟪A,A⟫ := by
      have b := pair_le_pair (lt_of_mem_rng du).le (lt_of_mem_rng dv).le
      rwa [pair_unpair] at b
    have small : d ≤ 3 := sign.elim (fun h => h.1.le.trans Syntax.lt2.le) (fun h => h.1.le)
    rw [add_comm tags]
    exact lt_of_lt_of_le (lt_succ_iff_le.mpr (pair_le_pair small
      (pair_le_pair (lt_of_mem hr).le (pair_le_pair (lt_of_mem hs).le le)))) le_self_add
  obtain ⟨o,ho⟩ := finite_part ar (tags + (limit+1))
  have ex : ∃ o : V, ∀ i, i ∈ o ↔ P.entry x p i :=
    ⟨o,fun i => (ho i).trans ⟨And.right,fun v => ⟨bounded i v,v⟩⟩⟩
  exact Classical.epsilon_spec ex j

theorem obs_def : ℒₒᵣ-function₂ P.obs := by
  have := P.entry_def
  have ar : ℒₒᵣ-relation₃[V] (fun o x p => ∀ i, i ∈ o ↔ P.entry x p i) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := P.entry) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = P.obs (v 1) (v 2) ↔ _
  constructor
  · intro eq i
    rw [eq,P.mem_obs]
  exact fun h => mem_ext fun i => (h i).trans (P.mem_obs _ _ _).symm

theorem tagged (tag : i = 2 ∨ i = 3) :
    ⟪i,r,s,z⟫ ∈ P.obs x p ↔ r ∈ carrier P.D.w ∧ s ∈ carrier P.D.w ∧ P.D.K.valid x z ∧
      P.D.lower (face p) z ∧ P.answers x p r s z i := by
  rw [P.mem_obs]
  rcases tag with rfl | rfl <;> norm_num [entry,pair_ext_iff]

theorem metadata (hi : 4 ≤ π₁ i) :
    i ∈ P.obs x p ↔ i = ⟪(4 : V),π₁ (face p)⟫ ∨ i = ⟪(5 : V),atPos P.D.t (face p) 0⟫ ∨ i = ⟪(6 : V),π₂ (face p)⟫ := by
  rw [P.mem_obs]
  have impossible : ¬∃ d r s z, i = ⟪d,r,s,z⟫ ∧ r ∈ carrier P.D.w ∧ s ∈ carrier P.D.w ∧
      P.D.K.valid x z ∧ P.D.lower (face p) z ∧ P.answers x p r s z d := by
    rintro ⟨d,_,_,_,rfl,_,_,_,_,sign⟩
    rw [pi₁_pair] at hi
    have small : d ≤ 3 := sign.elim (fun h => h.1.le.trans Syntax.lt2.le) (fun h => h.1.le)
    exact Syntax.lt3.not_ge (hi.trans small)
  simp only [entry,impossible,or_false]

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
