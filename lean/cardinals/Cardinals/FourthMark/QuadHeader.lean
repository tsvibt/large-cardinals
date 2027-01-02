module

public import Cardinals.FourthMark.QuadOrder
public import Cardinals.FourthMark.HeaderGame
public import Mathlib.Data.Finset.Sort

/-! Relate tuple priority to the existing comparison of characteristic strings. -/

@[expose] public section
namespace Cardinals.FourthMark.Quad

open DST

variable {k : ℕ}

def marks (p : Quad k) : Finset ℕ := {p.a,p.b,p.c,p.d}

theorem mem_marks (p : Quad k) (i : ℕ) :
    i ∈ p.marks ↔ i = p.a ∨ i = p.b ∨ i = p.c ∨ i = p.d := by
  simp [marks]

theorem legal (p : Quad k) :
    p.marks ∈ columns k p.d ∧ p.marks.card = 4 ∧ Mark 4 p.marks p.d := by
  have := p.pos
  have := p.ab
  have := p.bc
  have := p.cd
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
    ⟨p.a,Finset.mem_filter.mpr ⟨(p.mem_marks _).mpr (.inl rfl),p.bound⟩⟩⟩,
    Finset.card_eq_four.mpr ⟨p.a,p.b,p.c,p.d,by omega,by omega,by omega,
      by omega,by omega,by omega,rfl⟩,by simp [marks],?_⟩
  · intro i hi
    rw [mem_marks] at hi
    exact Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr (by omega),by omega⟩
  · have e : through p.marks (p.d-1) = {p.a,p.b,p.c} := by
      ext i
      simp only [through,Finset.mem_filter,mem_marks,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [e, Finset.card_eq_three.mpr ⟨p.a,p.b,p.c,by omega,by omega,by omega,rfl⟩]

theorem enumerate {H : Finset ℕ} {j : ℕ} (col : H ∈ columns k j)
    (card : H.card = 4) (m : Mark 4 H j) : ∃ i : Index k, (unpack i).marks = H ∧ (unpack i).d = j := by
  let f := H.orderEmbOfFin card
  have ab : f 0 < f 1 := f.strictMono (by decide)
  have bc : f 1 < f 2 := f.strictMono (by decide)
  have cd : f 2 < f 3 := f.strictMono (by decide)
  have eq : {f 0,f 1,f 2,f 3} = H := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> exact H.orderEmbOfFin_mem card _
    · rw [card,Finset.card_eq_four.mpr ⟨f 0,f 1,f 2,f 3,by omega,by omega,by omega,
        by omega,by omega,by omega,rfl⟩]
  obtain ⟨sub,t,ht⟩ := Finset.mem_filter.mp col
  have limits (i : Fin 4) : 0 < f i ∧ f i ≤ j := by
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp
      (Finset.mem_powerset.mp sub (H.orderEmbOfFin_mem card i))
    have := Finset.mem_range.mp hr
    change r.succ = f i at he
    omega
  have hj := m.1
  rw [← eq] at hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  have high := (limits 3).2
  have last : f 3 = j := by omega
  rw [← eq] at ht
  simp only [through,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ht
  let p : Quad k := ⟨f 0,f 1,f 2,f 3,(limits 0).1,by omega,ab,bc,cd⟩
  exact ⟨p.gaps,by rw [unpack_gaps]; exact eq,by rw [unpack_gaps]; exact last⟩

theorem Earlier.compare {p q : Quad k} (h : p.Earlier q) :
    LexLE q.marks p.marks ∧ p.marks ≠ q.marks := by
  have := p.pos
  have := p.ab
  have := p.bc
  have := p.cd
  have := q.ab
  have := q.bc
  have := q.cd
  suffices ∃ i ∈ p.marks, i ∉ q.marks ∧ through q.marks (i-1) = through p.marks (i-1) by
    refine ⟨.inr this,?_⟩
    obtain ⟨i,hi,ni,_⟩ := this
    exact fun e => ni (e ▸ hi)
  rcases h with ha | ⟨ea,hb | ⟨eb,hc | ⟨ec,hd⟩⟩⟩
  · refine ⟨p.a,?_,?_,?_⟩
    · simp [marks]
    · rw [mem_marks]; omega
    ext i
    simp only [through,Finset.mem_filter,mem_marks]
    omega
  · refine ⟨p.b,?_,?_,?_⟩
    · simp [marks]
    · rw [mem_marks]; omega
    ext i
    simp only [through,Finset.mem_filter,mem_marks]
    omega
  · refine ⟨p.c,?_,?_,?_⟩
    · simp [marks]
    · rw [mem_marks]; omega
    ext i
    simp only [through,Finset.mem_filter,mem_marks]
    omega
  · refine ⟨p.d,?_,?_,?_⟩
    · simp [marks]
    · rw [mem_marks]; omega
    ext i
    simp only [through,Finset.mem_filter,mem_marks]
    omega

theorem priority_iff (i j : Index k) :
    LexLE (unpack j).marks (unpack i).marks ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨rev,ne⟩ := ((earlier_iff j i).mpr lt).compare
    exact ne (h.antisymm rev)
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact .inl rfl
    exact ((earlier_iff i j).mpr lt).compare.1

end Cardinals.FourthMark.Quad
