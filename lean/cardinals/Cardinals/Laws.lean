module

public import Cardinals.Omega

/-! Arithmetic laws on ω in any Zermelo model. All inductions here use
first-order definability, including when the model is externally ill-founded. -/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Omega
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {a b c : V}

theorem plus_zero_right (ha : a ∈ (ω : V)) : plus a 0 = a := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [plus_succ hx, ih]

theorem plus_succ_right (ha : a ∈ (ω : V)) (b : V) :
    plus a (succ b) = succ (plus a b) := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [plus_succ hx, ih, plus_succ hx]

theorem plus_one (ha : a ∈ (ω : V)) : plus a 1 = succ a := by
  change plus a (succ 0) = _
  rw [plus_succ_right ha, plus_zero_right ha]

theorem plus_comm (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) : plus a b = plus b a := by
  revert a
  apply naturalNumber_induction
  · definability
  · rw [plus_zero, plus_zero_right hb]
  · intro x hx ih
    rw [plus_succ hx, ih, plus_succ_right hb]

theorem plus_assoc (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (c : V) :
    plus (plus a b) c = plus a (plus b c) := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [plus_succ hx, plus_succ (plus_mem hx hb), ih, plus_succ hx]

theorem times_zero_right (ha : a ∈ (ω : V)) : times a 0 = 0 := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [times_succ hx, ih, plus_zero]

theorem times_succ_right (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    times a (succ b) = plus (times a b) a := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    have ht := times_mem hx hb
    rw [times_succ hx, ih, times_succ hx, plus_assoc ht hx, plus_assoc ht hb,
      plus_succ_right hx, plus_succ_right hb, plus_comm hx hb]

theorem times_one (ha : a ∈ (ω : V)) : times a 1 = a := by
  change times a (succ 0) = _
  rw [times_succ_right ha zero_mem_ω, times_zero_right ha, plus_zero]

theorem times_comm (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    times a b = times b a := by
  revert a
  apply naturalNumber_induction
  · definability
  · rw [times_zero, times_zero_right hb]
  · intro x hx ih
    rw [times_succ hx, ih, times_succ_right hb hx]

theorem plus_times (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) :
    times (plus a b) c = plus (times a c) (times b c) := by
  revert b
  apply naturalNumber_induction
  · definability
  · rw [plus_zero_right ha, times_zero, plus_zero_right (times_mem ha hc)]
  · intro x hx ih
    rw [plus_succ_right ha, times_succ (plus_mem ha hx), ih, times_succ hx,
      plus_assoc (times_mem ha hc) (times_mem hx hc)]

theorem times_plus (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) :
    times a (plus b c) = plus (times a b) (times a c) := by
  rw [times_comm ha (plus_mem hb hc), plus_times hb hc ha, times_comm hb ha, times_comm hc ha]

theorem times_assoc (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) :
    times (times a b) c = times a (times b c) := by
  revert a
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [times_succ hx, plus_times (times_mem hx hb) hb hc, ih, times_succ hx]

theorem trans_mem (hc : c ∈ (ω : V)) (hab : a ∈ b) (hbc : b ∈ c) : a ∈ c :=
  (IsOrdinal.nat hc).toIsTransitive.mem_trans hab hbc

theorem no_gap (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hab : a ∈ b) :
    succ a = b ∨ succ a ∈ b := by
  have := IsOrdinal.nat (ω_succ_closed ha)
  have := IsOrdinal.nat hb
  apply IsOrdinal.subset_iff.mp
  intro x hx
  rcases mem_succ_iff.mp hx with rfl | hx
  · exact hab
  · exact trans_mem hb hx hab

theorem zero_le (ha : a ∈ (ω : V)) : (0 : V) = a ∨ (0 : V) ∈ a := by
  have := IsOrdinal.nat ha
  rcases IsOrdinal.mem_trichotomy ∅ a with h | h | h
  · exact .inr h
  · exact .inl h
  · exact (not_mem_empty h).elim

theorem plus_strict (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V))
    (hab : a ∈ b) : plus a c ∈ plus b c := by
  revert c
  apply naturalNumber_induction
  · definability
  · rwa [plus_zero_right ha, plus_zero_right hb]
  · intro x hx ih
    rw [plus_succ_right ha, plus_succ_right hb, mem_succ_iff]
    exact no_gap (plus_mem ha hx) (plus_mem hb hx) ih

theorem difference (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    a ∈ b → ∃ x ∈ (ω : V), x ∈ plus b 1 ∧ plus a x = b := by
  revert b
  apply naturalNumber_induction
  · definability
  · simp [zero_def]
  · intro y hy ih hay
    rw [plus_one (ω_succ_closed hy)]
    rcases mem_succ_iff.mp hay with rfl | hay
    · exact ⟨1, one_mem_ω, mem_succ_iff.mpr (no_gap zero_mem_ω (ω_succ_closed hy)
        (mem_succ_iff.mpr (zero_le hy))), plus_one hy⟩
    · obtain ⟨x, hx, hxy, e⟩ := ih hay
      rw [plus_one hy] at hxy
      exact ⟨succ x, ω_succ_closed hx, mem_succ_iff.mpr (no_gap hx (ω_succ_closed hy) hxy),
        by rw [plus_succ_right ha, e]⟩

theorem times_strict (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V))
    (hab : a ∈ b) : (0 : V) ∈ c → times a c ∈ times b c := by
  revert c
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih _
    rw [times_succ_right ha hx, times_succ_right hb hx]
    have h₁ : plus (times a x) a ∈ plus (times a x) b := by
      rw [plus_comm (times_mem ha hx) ha, plus_comm (times_mem ha hx) hb]
      exact plus_strict ha hb (times_mem ha hx) hab
    rcases zero_le hx with rfl | hox
    · simpa [times_zero_right ha, times_zero_right hb] using hab
    · exact trans_mem (plus_mem (times_mem hb hx) hb) h₁
        (plus_strict (times_mem ha hx) (times_mem hb hx) hb (ih hox))

end Cardinals.Omega
