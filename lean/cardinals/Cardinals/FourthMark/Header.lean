module

public import Cardinals.FourthMark.Game

/-! Only the first four marks of a growing witness enter the comparison of headers. -/

@[expose] public section
namespace Cardinals.FourthMark

variable {S R : Finset ℕ}

theorem LexLE.antisymm (sr : LexLE S R) (rs : LexLE R S) : S = R := by
  rcases sr with eq | ⟨i,hi,ni,ei⟩
  · exact eq
  rcases rs with eq | ⟨j,hj,nj,ej⟩
  · exact eq.symm
  by_cases lt : i < j
  · have mem : i ∈ through R (j-1) := Finset.mem_filter.mpr ⟨hi,by omega⟩
    rw [ej] at mem
    exact (ni (Finset.mem_filter.mp mem).1).elim
  by_cases eq : i = j
  · exact (nj (eq ▸ hi)).elim
  have mem : j ∈ through S (i-1) := Finset.mem_filter.mpr ⟨hj,by omega⟩
  rw [ei] at mem
  exact (nj (Finset.mem_filter.mp mem).1).elim

namespace Series
variable {k i j l : ℕ} {s : Bool} {B : Series k s} {x : Path} {T V : Trace}

theorem Fiber.lower_mark (mem : B.Fiber x T) (m : Mark 4 (T l) j) : Mark 4 (T j) j := by
  have le := mem.bound m.1
  rw [← mem.coherent le]
  exact ⟨Finset.mem_filter.mpr ⟨m.1,le_rfl⟩, by rw [through_twice _ (Nat.sub_le j 1)]; exact m.2⟩

theorem Fiber.header (mem : B.Fiber x T) (m : Mark 4 (T j) j) :
    (T j).card = 4 ∧ T j ∈ columns k j := by
  have pos : 0 < j := by
    have inJ := m.1
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mem.zero] at inJ
    exact Finset.notMem_empty _ inJ
  have e : T j = insert j (through (T j) (j-1)) := by
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset m.1 (Finset.filter_subset _ _))
    intro r hr
    by_cases eq : r = j
    · exact Finset.mem_insert.mpr (.inl eq)
    have := mem.bound hr
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr,by omega⟩)
  have out : j ∉ through (T j) (j-1) := fun h => by
    have := (Finset.mem_filter.mp h).2
    omega
  constructor
  · rw [e,Finset.card_insert_of_notMem out]
    exact m.2
  obtain ⟨_,p,_,proj⟩ := (mem j).exists
  have eq := (proj j le_rfl).2
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro r hr
    have le := mem.bound hr
    rw [← eq] at hr
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp p.2.property).1 (Finset.mem_filter.mp hr).1)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr le,rfl⟩
  · by_cases le : j ≤ k
    · exact ⟨j,Finset.mem_filter.mpr ⟨m.1,le⟩⟩
    rw [← eq, through_twice _ (le_of_not_ge le)]
    exact (Finset.mem_filter.mp p.2.property).2

theorem Fiber.header_le (mem : B.Fiber x T) (best : B.Fiber x V) (dom : Dominates T V)
    (mi : Mark 4 (T i) i) (mj : Mark 4 (V j) j) : LexLE (T i) (V j) := by
  let h := min i j
  have hi : h ≤ i := min_le_left _ _
  have hj : h ≤ j := min_le_right _ _
  rcases dom h with eq | ⟨r,hr,nr,prev⟩
  · have card : (T i).card = (V j).card :=
      (mem.header mi).1.trans (best.header mj).1.symm
    left
    rcases le_total i j with le | le
    · rw [show h = i from min_eq_left le] at eq
      exact Finset.eq_of_subset_of_card_le (eq ▸ best.mono le : T i ⊆ V j) card.ge
    rw [show h = j from min_eq_right le] at eq
    exact (Finset.eq_of_subset_of_card_le (eq ▸ mem.mono le : V j ⊆ T i) card.le).symm
  · have rh := best.bound hr
    refine .inr ⟨r,best.mono hj hr,?_,?_⟩
    · intro bad
      apply nr
      rw [← mem.coherent hi]
      exact Finset.mem_filter.mpr ⟨bad,rh⟩
    · have small : r-1 ≤ h := by omega
      rw [mem.coherent small,best.coherent small] at prev
      rw [mem.coherent (small.trans hi),best.coherent (small.trans hj)]
      exact prev

end Series
end Cardinals.FourthMark
