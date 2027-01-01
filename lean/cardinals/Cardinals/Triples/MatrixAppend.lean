module

public import Cardinals.Triples.MatrixTable

/-!
# Appending instructions preserves the old computation

Adapted from the matrix extension argument in Boyang Hu's
LTF/TOP3/MatrixAppend.lean. The arithmetic here uses the unique
stratified table. A cut of the longer table already solves the
shorter recurrence, including on malformed instructions.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {p q u i j v S a : V}


structure Extends (p q : V) : Prop where
  same : world p = world q
  le : len p ≤ len q
  rows : ∀ i < len p, row p i = row q i

theorem Extends.trans (h : Extends p q) (k : Extends q u) : Extends p u :=
  ⟨h.same.trans k.same,h.le.trans k.le,
    fun i hi => (h.rows i hi).trans (k.rows i (hi.trans_le h.le))⟩

theorem append (p v : V) :
    ∃ q, Extends p q ∧ len q = len p + 1 ∧ row q (len p) = v := by
  obtain ⟨Y,hY⟩ := constant_array v 1
  obtain ⟨D,first,last⟩ := append_letters (π₂ (π₂ p)) (len p) Y 1
  have e := (last 0 _root_.zero_lt_one).trans (hY 0 _root_.zero_lt_one)
  rw [add_zero] at e
  refine ⟨⟪world p,len p + 1,D⟫,⟨?_,?_,?_⟩,?_,?_⟩
  · simp only [world,pi₁_pair]
  · simpa only [len,pi₁_pair,pi₂_pair] using (lt_add_one (len p)).le
  · intro i hi
    simpa only [row,pi₂_pair] using (first i hi).symm
  · simp only [len,pi₁_pair,pi₂_pair]
  simp only [row,pi₂_pair,e]

theorem stage_lt (p v : V) (hi : i ≤ len p) : stage p v < i ↔ π₁ v < i := by
  unfold stage
  split
  · exact Iff.rfl
  next h => exact iff_of_false hi.not_gt (fun lt => h (lt.trans_le hi))

theorem mem_prior {v : V} (hi : i ≤ len p) :
    v ∈ prior p i ↔ v ∈ machine.table p ∧ π₁ v < i := by
  rw [prior,machine.mem_cut]
  exact and_congr_right fun _ => stage_lt p v hi

theorem Extends.cell_eq (h : Extends p q) (hj : j < len p) :
    cell p j S a = cell q j S a := by
  simp only [cell,h.same,dep,h.rows j hj]

theorem Extends.step_iff (h : Extends p q) (hi : i < len p) :
    step p (prior q i) i v ↔ step q (prior q i) i v := by
  have reads (j S a : V) :
      cell p j S a ∈ prior q i ↔ cell q j S a ∈ prior q i := by
    by_cases hj : j < len p
    · rw [h.cell_eq hj]
    simp only [mem_prior (hi.le.trans h.le),cell,pi₁_pair]
    have no : ¬j < i := fun lt => hj (lt.trans hi)
    simp only [no,and_false]
  simp only [step,Bad,existsArg,reads,op,src,arg,env,dep,h.rows i hi,h.same]

theorem Extends.restrict (h : Extends p q) :
    machine.table p = prior q (len p) := by
  apply machine.unique (machine.correct p)
  intro v
  rw [mem_prior h.le]
  change _ ↔ passes p (machine.cut p (prior q (len p)) (stage p v)) v
  by_cases hi : π₁ v < len p
  · have hq := hi.trans_le h.le
    have cut : machine.cut p (prior q (len p)) (π₁ v) = prior q (π₁ v) := by
      apply mem_ext
      intro x
      rw [machine.mem_cut,mem_prior h.le,mem_prior hq.le]
      change (_ ∧ stage p x < π₁ v) ↔ _
      rw [stage_lt _ _ hi.le]
      exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.trans hi⟩,g.2⟩⟩
    rw [and_iff_left hi,machine.correct q]
    change passes q (machine.cut q (machine.table q) (stage q v)) v ↔ _
    have ps : stage p v = π₁ v := by simp [stage,hi]
    have qs : stage q v = π₁ v := by simp [stage,hq]
    rw [ps,qs,cut]
    change passes q (prior q (π₁ v)) v ↔ _
    simp only [passes,hi,hq,true_and,h.step_iff hi,env,dep,h.rows _ hi,h.same]
  exact iff_of_false (fun g => hi g.2) (fun g => hi g.1)

theorem Extends.test_iff (h : Extends p q) (hi : i < len p) :
    test p i S a ↔ test q i S a := by
  rw [test,test,h.restrict,mem_prior h.le,h.cell_eq hi]
  exact and_iff_left (by simpa only [cell,pi₁_pair] using hi)

end Cardinals.Triples.Code.Internal.MatrixPA
end
