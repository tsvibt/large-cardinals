module

public import Cardinals.FourthMark.Answers

/-! Greedy selection among the columns with unboundedly many marks.
Finite maximal columns alone would not suffice. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark.Series
open Filter

variable {k : ℕ} {s : Bool} {B : Series k s} {x : Path} {T V : Trace}

theorem Fiber.coherent (mem : B.Fiber x T) {l h : ℕ} (le : l ≤ h) :
    through (T h) l = T l := by
  obtain ⟨_,_,_,eq⟩ := (mem h).exists
  rw [← (eq h le_rfl).2, ← (eq l le).2, through_twice _ le]

theorem Fiber.zero (mem : B.Fiber x T) : T 0 = ∅ := by
  obtain ⟨_,q,_,eq⟩ := (mem 0).exists
  rw [← (eq 0 le_rfl).2]
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨h,le⟩ := Finset.mem_filter.mp hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    (Finset.mem_powerset.mp (Finset.mem_filter.mp q.2.property).1 h)
  omega

theorem Fiber.bound (mem : B.Fiber x T) {h j : ℕ} (hj : j ∈ T h) : j ≤ h :=
  (Finset.mem_filter.mp (show j ∈ through (T h) h by rwa [mem.coherent le_rfl])).2

theorem Fiber.next (mem : B.Fiber x T) (h : ℕ) :
    T (h+1) = T h ∨ T (h+1) = insert (h+1) (T h) := by
  have sub := mem.mono (Nat.le_succ h)
  have step (j : ℕ) (hj : j ∈ T (h+1)) (ne : j ≠ h+1) : j ∈ T h := by
    have le := mem.bound hj
    rw [← mem.coherent (Nat.le_succ h)]
    exact Finset.mem_filter.mpr ⟨hj,by omega⟩
  by_cases e : h+1 ∈ T (h+1)
  · right
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset e sub)
    intro j hj
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr (step j hj))
  · left
    exact Finset.Subset.antisymm (fun j hj => step j hj (fun eq => e (eq ▸ hj))) sub

def Possible (B : Series k s) (x : Path) (h : ℕ) (S : Finset ℕ) :=
  ∃ V, B.Fiber x V ∧ Grows V ∧ V h = S

open Classical in
def greedy (B : Series k s) (x : Path) : Trace
  | 0 => ∅
  | h+1 =>
    let t := greedy B x h
    if B.Possible x (h+1) (insert (h+1) t) then insert (h+1) t else t

theorem possible (seed : B.Fiber x T) (grow : Grows T) (h : ℕ) :
    B.Possible x h (B.greedy x h) := by
  induction h with
  | zero => exact ⟨T,seed,grow,seed.zero⟩
  | succ h ih =>
    rw [greedy]
    dsimp only
    split
    · assumption
    next no =>
      obtain ⟨W,mem,g,eq⟩ := ih
      rcases mem.next h with stay | add
      · exact ⟨W,mem,g,stay.trans eq⟩
      exact (no ⟨W,mem,g,by rw [add,eq]⟩).elim

theorem greedy_coherent (seed : B.Fiber x T) (grow : Grows T) {l h : ℕ} (le : l ≤ h) :
    through (B.greedy x h) l = B.greedy x l := by
  induction h, le using Nat.le_induction with
  | base =>
    obtain ⟨W,mem,_,eq⟩ := possible seed grow l
    rw [← eq, mem.coherent le_rfl]
  | succ h lh ih =>
    rw [greedy]
    dsimp only
    split
    · have ne : ¬ h+1 ≤ l := by omega
      simpa [through, Finset.filter_insert, ne] using ih
    exact ih

theorem greedy_mem (seed : B.Fiber x T) (grow : Grows T) : B.Fiber x (B.greedy x) := by
  intro h
  obtain ⟨W,mem,_,eq⟩ := possible seed grow h
  apply (mem h).mono
  rintro i ⟨q,src,near⟩
  refine ⟨q,src,fun l le => ⟨(near l le).1,?_⟩⟩
  rw [(near l le).2, ← greedy_coherent seed grow le, ← eq, mem.coherent le]

theorem greedy_dominates (mem : B.Fiber x T) (grow : Grows T) :
    Dominates T (B.greedy x) := by
  have best := greedy_mem mem grow
  intro h
  induction h with
  | zero => exact .inl (mem.zero.trans best.zero.symm)
  | succ h ih =>
    rcases ih with eq | ⟨j,hj,nj,prev⟩
    · rcases mem.next h with stay | add
      · rcases best.next h with same | inc
        · exact .inl (by rw [stay,same,eq])
        right
        refine ⟨h+1,by rw [inc]; exact Finset.mem_insert_self _ _,?_,?_⟩
        · rw [stay]
          intro bad
          have := mem.bound bad
          omega
        · rw [Nat.add_sub_cancel,mem.coherent (Nat.le_succ h),best.coherent (Nat.le_succ h),eq]
      · have can : B.Possible x (h+1) (insert (h+1) (B.greedy x h)) :=
          ⟨T,mem,grow,by rw [add,eq]⟩
        left
        rw [greedy]
        dsimp only
        split
        · rw [add,eq]
        contradiction
    · have le := best.bound hj
      refine .inr ⟨j,best.mono (Nat.le_succ h) hj,?_,?_⟩
      · intro bad
        apply nj
        rw [← mem.coherent (Nat.le_succ h)]
        exact Finset.mem_filter.mpr ⟨bad,le⟩
      · have small : j-1 ≤ h := by omega
        rw [mem.coherent small,best.coherent small] at prev
        rw [mem.coherent (small.trans (Nat.le_succ h)),best.coherent (small.trans (Nat.le_succ h))]
        exact prev

theorem greedy_grows (seed : B.Fiber x T) (grow : Grows T) : Grows (B.greedy x) := by
  by_contra bounded
  obtain ⟨b,_,stable⟩ := (greedy_mem seed grow).stabilize bounded
  obtain ⟨W,mem,g,eq⟩ := possible seed grow b
  obtain ⟨h,large⟩ := g (W b).card
  have bh : b ≤ h := le_of_not_gt fun lt =>
    Nat.not_lt_of_le (Finset.card_le_card (mem.mono lt.le)) large
  have dom := greedy_dominates mem g h
  rw [stable h bh,← eq] at dom
  rcases dom with same | ⟨j,hj,nj,_⟩
  · rw [same] at large
    exact (Nat.lt_irrefl _ large)
  exact nj (mem.mono bh hj)

theorem fourth_exists (mem : B.Fiber x T) (g : Grows T) : ∃ j, Mark 4 (T j) j := by
  have e := g 3
  let j := Nat.find e
  have hj : 3 < (T j).card := Nat.find_spec e
  have pos : 0 < j := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mem.zero,Finset.card_empty] at hj
    omega
  have small : ¬3 < (T (j-1)).card := Nat.find_min e (show j-1 < j by omega)
  have ne : j ∉ T (j-1) := fun h => by have := mem.bound h; omega
  have step := mem.next (j-1)
  rw [Nat.sub_add_cancel pos] at step
  rcases step with same | add
  · rw [same] at hj
    contradiction
  rw [add,Finset.card_insert_of_notMem ne] at hj
  exact ⟨j,by rw [add]; exact Finset.mem_insert_self _ _,
    by rw [mem.coherent (Nat.sub_le j 1)]; omega⟩

end Cardinals.FourthMark.Series
