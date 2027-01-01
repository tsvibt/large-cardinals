module

public import Cardinals.Triples.RawJoint

/-!
# A uniform bound on representatives of legal queries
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

def capAt (D N s : V) := under (⟪width D N,s⟫+1)
def stop (D N s : V) := ⟪N,N,capAt D N s⟫+1

/-- Keep exactly the coordinates which the compiled formula reads.
Outside the new domain the default 0 is a valid address. -/
theorem clip (D N s n I : V) (hn : n ≤ N) (hs : 0 < s)
    (ok : ∀ i < width D n, zget I i < s) :
    ∃ J, J ≤ capAt D N s ∧ (∀ i,zget J i < s) ∧
      ∀ i < width D n,zget J i = zget I i := by
  have wide : width D n ≤ width D N := add_le_add le_rfl hn
  have ar : ℒₒᵣ-predicate[V] (fun p => π₁ p < width D n ∧ π₂ p = zget I (π₁ p)) := by
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableRel.comp (P := (· = ·))
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  obtain ⟨J,mem⟩ := finite_part ar (⟪width D N,s⟫+1)
  have bound : J ≤ capAt D N s := below_bound (fun p hp => lt_succ_iff_le.mp ((mem p).mp hp).1)
  have get (i y : V) : ⟪i,y⟫ ∈ J ↔ i < width D n ∧ y = zget I i := by
    rw [mem,pi₁_pair,pi₂_pair]
    exact ⟨And.right,fun h => ⟨lt_succ_iff_le.mpr
      (pair_le_pair (h.1.le.trans wide) ((h.2.trans_lt (ok i h.1)).le)),h⟩⟩
  have mapping : IsMapping J := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_domain_iff.mp hx
    exact ⟨a,ha,fun b hb => ((get x b).mp hb).2.trans ((get x a).mp ha).2.symm⟩
  have same (i) (hi : i < width D n) := mapping.zget_eq_of_mem ((get i _).mpr ⟨hi,rfl⟩)
  refine ⟨J,bound,?_,same⟩
  intro i
  by_cases hi : i < width D n
  · exact (same i hi).trans_lt (ok i hi)
  have ne : i ∉ FFL.FirstOrder.Arithmetic.domain J := fun h => hi (((get i _).mp (mapping.zget_mem h)).1)
  rw [zget_prop_not (.inr ne)]
  exact hs

theorem normalize (D : V) (ok : Tokens.Legal N s x) :
    ∃ y < stop D N s, Tokens.Legal N s y ∧ ∀ b T I z : V,
      Tokens.sat N s (Tokens.frame D b T I) ⟪x,z⟫ ↔
      Tokens.sat N s (Tokens.frame D b T I) ⟪y,z⟫ := by
  obtain ⟨c,n,L,rfl⟩ : ∃ c n L, x = ⟪c,n,L⟫ :=
    ⟨π₁ x,π₁ (π₂ x),π₂ (π₂ x),by rw [pair_unpair,pair_unpair]⟩
  have good := ok
  simp only [Tokens.Legal,pi₁_pair,pi₂_pair] at good
  have hn : n ≤ N := le_add_self.trans good.1
  obtain ⟨J,lo,small,same⟩ := clip D N s n L hn (zero_le.trans_lt (good.2.2 0))
    (fun i _ => good.2.2 i)
  have valid : Tokens.Legal N s ⟪c,n,J⟫ := by
    simp only [Tokens.Legal,pi₁_pair,pi₂_pair]
    exact ⟨good.1,good.2.1,small⟩
  refine ⟨⟪c,n,J⟫,lt_succ_iff_le.mpr
    (pair_le_pair (le_self_add.trans good.1) (pair_le_pair hn lo)),valid,?_⟩
  intro b T I z
  simp only [Tokens.sat_frame,pi₁_pair,pi₂_pair,ok,valid,true_and]
  apply exists_congr
  intro q
  simp only [Tokens.assignment,Tokens.accepts,pi₁_pair,pi₂_pair]
  apply and_congr_left
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
