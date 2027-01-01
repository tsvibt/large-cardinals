module
public import ReplaySteel.Numerals

@[expose] public section
/-! Binary intervals at arbitrary internal lengths. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Numerals
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ} {i j k x y : V}

def powTwo (k : V) : V := natRec (succ ∅) (fun _ r => dbl r) k

@[defn] theorem dtPowTwo {k : (Fin m → V) → V} (hk : DT k) :
    DT fun c => powTwo (k c) := by unfold powTwo; prove_def

theorem pow_zero : powTwo (∅ : V) = succ ∅ := natRec_empty (by prove_def)

theorem pow_succ (hk : k ∈ (omega : V)) : powTwo (succ k) = dbl (powTwo k) :=
  natRec_succ (H := fun _ r => dbl r) (by prove_def) hk

theorem pow_mem (hk : k ∈ (omega : V)) : powTwo k ∈ (omega : V) := by
  refine omega_induction (P := fun k => powTwo k ∈ (omega : V)) (by prove_def) ?_ ?_ hk
  · rw [pow_zero]; exact succ_mem_omega empty_mem_omega
  intro n hn h
  rw [pow_succ hn]
  exact dbl_mem h

theorem single (hk : k ∈ (omega : V)) :
    ∀ j, j ∈ (omega : V) → (Bit (powTwo k) j ↔ j = k) := by
  refine omega_induction (P := fun k => ∀ j, j ∈ (omega : V) → (Bit (powTwo k) j ↔ j = k))
    (by prove_def) ?_ ?_ hk
  · intro j hj
    rw [pow_zero]
    rcases omega_cases hj with rfl|⟨i,hi,rfl⟩
    · rw [bit_zero]
      have t := succ_dbl_notMem_evs (empty_mem_omega (V := V))
      rw [dbl_empty] at t
      exact iff_of_true t rfl
    exact iff_of_false (fun h => succ_ne_empty i
      ((mem_succ.1 (bit_lt hj _ (succ_mem_omega empty_mem_omega) h)).resolve_left
        (notMem_empty _))) (succ_ne_empty i)
  intro n hn ih j hj
  rw [pow_succ hn]
  rcases omega_cases hj with rfl|⟨i,hi,rfl⟩
  · rw [bit_zero]
    exact iff_of_false (fun h => h (dbl_mem_evs (pow_mem hn))) (succ_ne_empty n).symm
  rw [bit_succ _ hi,half_eq (pow_mem hn) (.inl rfl),ih i hi]
  exact ⟨congrArg succ,succ_inj⟩

theorem half_lt (hx : x ∈ (omega : V)) (hy : y ∈ (omega : V)) :
    x ∈ dbl y ↔ half x ∈ y := by
  obtain ⟨a,ha,e⟩ := dbl_cases hx
  rw [half_eq ha e]
  rcases e with rfl|rfl
  · exact ⟨mem_of_dbl_mem ha hy,dbl_lt' hy⟩
  exact ⟨fun t => mem_of_dbl_mem ha hy ((isOrd_of_mem_omega (dbl_mem hy)).trans
    (mem_succ.2 (.inr rfl)) t),dbl_lt hy a⟩

theorem succ_lt_iff (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    succ i ∈ succ j ↔ i ∈ j := by
  rw [(isOrd_of_mem_omega hi).succ.mem_succ_iff (isOrd_of_mem_omega hj)]
  refine ⟨fun h => h _ (mem_succ.2 (.inr rfl)),fun h z hz => ?_⟩
  rcases mem_succ.1 hz with hz|rfl
  · exact (isOrd_of_mem_omega hj).trans hz h
  exact h

theorem below_pow (hk : k ∈ (omega : V)) :
    ∀ x, x ∈ (omega : V) → (x ∈ powTwo k ↔ ∀ i, i ∈ (omega : V) → Bit x i → i ∈ k) := by
  refine omega_induction (P := fun k => ∀ x, x ∈ (omega : V) →
    (x ∈ powTwo k ↔ ∀ i, i ∈ (omega : V) → Bit x i → i ∈ k)) (by prove_def) ?_ ?_ hk
  · intro x hx
    rw [pow_zero]
    constructor
    · intro h
      have e := (mem_succ.1 h).resolve_left (notMem_empty _)
      subst x
      exact fun i hi b => (zero_bit hi b).elim
    intro h
    exact mem_succ.2 (.inr (bit_ext hx empty_mem_omega (fun i hi =>
      iff_of_false (fun b => notMem_empty _ (h i hi b)) (zero_bit hi))))
  intro n hn ih x hx
  rw [pow_succ hn,half_lt hx (pow_mem hn),ih _ (half_mem hx)]
  constructor
  · intro h i hi b
    rcases omega_cases hi with rfl|⟨j,hj,rfl⟩
    · exact (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hn)).2 fun _ t => (notMem_empty _ t).elim
    exact (succ_lt_iff hj hn).2 (h j hj ((bit_succ _ hj).1 b))
  exact fun h j hj b => (succ_lt_iff hj hn).1 (h _ (succ_mem_omega hj) ((bit_succ _ hj).2 b))

theorem interval (hk : k ∈ (omega : V)) (hx : x ∈ (omega : V)) :
    (powTwo k ⊆ x ∧ x ∈ powTwo (succ k)) ↔
    Bit x k ∧ ∀ j, j ∈ (omega : V) → Bit x j → j ∈ succ k := by
  rw [below_pow (succ_mem_omega hk) _ hx,← (isOrd_of_mem_omega hx).not_mem_iff
    (isOrd_of_mem_omega (pow_mem hk)),below_pow hk _ hx]
  constructor
  · rintro ⟨no,h⟩
    refine ⟨?_,h⟩
    by_contra bad
    exact no fun j hj b => (mem_succ.1 (h j hj b)).resolve_right fun e => bad (e ▸ b)
  exact fun ⟨b,h⟩ => ⟨fun a => mem_irrefl _ (a _ hk b),h⟩

end
end ReplaySteel.Internal.Numerals
