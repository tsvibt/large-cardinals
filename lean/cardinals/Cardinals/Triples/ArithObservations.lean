module

public import Cardinals.Triples.ArithTable

/-!
# Constructing the actual finite observation set inside PA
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

def obs (x p : V) := Classical.epsilon (fun o : V => ∀ j, j ∈ o ↔ D.entry x p j)

theorem mem_obs (x p j : V) : j ∈ D.obs x p ↔ D.entry x p j := by
  have := D.entry_def
  have ar : ℒₒᵣ-predicate (D.entry x p) := by
    apply DefinableRel₃.comp (P := D.entry) <;> infer_instance
  let A := D.pool.scheme.table D.w
  let tags : V := {⟪(4 : V),π₁ p⟫,⟪(5 : V),atPos D.t p 0⟫,⟪(6 : V),π₂ p⟫}
  let limit := ⟪(3 : V),carrier D.w,carrier D.w,A,A⟫
  have bounded (i : V) (hit : D.entry x p i) : i < tags + (limit+1) := by
    rcases hit with rfl | rfl | rfl | ⟨d,r,s,z,rfl,hr,hs,hz,_,sign⟩
    · exact (lt_of_mem (show ⟪(4 : V),π₁ p⟫ ∈ tags by simp [tags])).trans_le le_self_add
    · exact (lt_of_mem (show ⟪(5 : V),atPos D.t p 0⟫ ∈ tags by simp [tags])).trans_le le_self_add
    · exact (lt_of_mem (show ⟪(6 : V),π₂ p⟫ ∈ tags by simp [tags])).trans_le le_self_add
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
  have ex : ∃ o : V, ∀ i, i ∈ o ↔ D.entry x p i :=
    ⟨o,fun i => (ho i).trans ⟨And.right,fun v => ⟨bounded i v,v⟩⟩⟩
  exact Classical.epsilon_spec ex j

theorem obs_def : ℒₒᵣ-function₂ D.obs := by
  have := D.entry_def
  have ar : ℒₒᵣ-relation₃[V] (fun o x p => ∀ i, i ∈ o ↔ D.entry x p i) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := D.entry) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = D.obs (v 1) (v 2) ↔ _
  constructor
  · intro eq i
    rw [eq,D.mem_obs]
  exact fun h => mem_ext fun i => (h i).trans (D.mem_obs _ _ _).symm

theorem tagged (tag : i = 2 ∨ i = 3) :
    ⟪i,r,s,z⟫ ∈ D.obs x p ↔ r ∈ carrier D.w ∧ s ∈ carrier D.w ∧ D.K.valid x z ∧
      D.lower p z ∧ D.side i z := by
  rw [D.mem_obs]
  rcases tag with rfl | rfl <;> norm_num [entry,pair_ext_iff]

theorem metadata (hi : 4 ≤ π₁ i) :
    i ∈ D.obs x p ↔ i = ⟪(4 : V),π₁ p⟫ ∨ i = ⟪(5 : V),atPos D.t p 0⟫ ∨ i = ⟪(6 : V),π₂ p⟫ := by
  rw [D.mem_obs]
  have impossible : ¬∃ d r s z, i = ⟪d,r,s,z⟫ ∧ r ∈ carrier D.w ∧ s ∈ carrier D.w ∧
      D.K.valid x z ∧ D.lower p z ∧ D.side d z := by
    rintro ⟨d,_,_,_,rfl,_,_,_,_,sign⟩
    rw [pi₁_pair] at hi
    have small : d ≤ 3 := sign.elim (fun h => h.1.le.trans Syntax.lt2.le) (fun h => h.1.le)
    exact Syntax.lt3.not_ge (hi.trans small)
  simp only [entry,impossible,or_false]


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
