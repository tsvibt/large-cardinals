module

public import Cardinals.FourthMark.Difference
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Constructions

/-! Identify the elementary presentations with Mathlib's product topology
and ordinal arithmetic. -/

@[expose] public section
namespace Cardinals.FourthMark.DST

open Filter Topology Ordinal

theorem index_type (k : ℕ) : typeLT (Index k) = ω ^ 3 * k := by
  simp only [Index,Run,type_lt_prod_lex,type_nat_lt,type_fin,pow_succ,pow_zero,one_mul,mul_assoc]

theorem stage_type (k : ℕ) : typeLT (Stage k) = ω ^ 2 * (ω * k) + 1 := by
  rw [type_lt_withTop,index_type,pow_succ,mul_assoc]

/-- Intrinsic ordinal parity: zero and limits are even, and each immediate
successor toggles parity. In particular there is no predecessor at top. -/
theorem oddStage_iff {k : ℕ} (j : Stage k) :
    OddStage j ↔ ∃ i, i ⋖ j ∧ ¬ OddStage i := by
  cases j using WithTop.recTopCoe with
  | top => exact ⟨False.elim,fun ⟨_,h,_⟩ => WithTop.not_covBy_top h⟩
  | coe j =>
    change (ofLex j).2 % 2 = 1 ↔ _
    constructor
    · intro odd
      let i : Index k := toLex ((ofLex j).1,(ofLex j).2 - 1)
      refine ⟨↑i,WithTop.coe_covBy_coe.mpr (Prod.Lex.covBy_iff.mpr
        (.inl ⟨rfl,Nat.covBy_iff_add_one_eq.mpr ?_⟩)),?_⟩
      · change (ofLex j).2 - 1 + 1 = (ofLex j).2
        omega
      · change ((ofLex j).2 - 1) % 2 ≠ 1
        omega
    · rintro ⟨i,cov,even⟩
      cases i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_covBy cov).elim
      | coe i =>
        change (ofLex i).2 % 2 ≠ 1 at even
        rcases Prod.Lex.covBy_iff.mp (WithTop.coe_covBy_coe.mp cov) with ⟨_,h⟩ | ⟨_,max,_⟩
        · rw [← Nat.covBy_iff_add_one_eq.mp h]
          omega
        exact (not_isMax _ max).elim

/-- The finite-prefix closure condition is exactly topological closedness. -/
theorem closed_iff (R : Moves → (ℕ → ℕ) → Prop) :
    Closed R ↔ IsClosed {p : Moves × (ℕ → ℕ) | R p.1 p.2} := by
  constructor
  · intro h
    apply isClosed_of_closure_subset
    rintro ⟨x,w⟩ hx
    have freq := mem_closure_iff_frequently.mp hx
    apply h x w
    intro n
    have approx : ∀ᶠ p in 𝓝 (x,w), ∀ i ∈ Finset.range (n+1),
        p.1 i = x i ∧ p.2 i = w i := by
      apply (eventually_all_finset _).mpr
      intro i _
      have a : Tendsto (fun p : Moves × (ℕ → ℕ) => p.1 i) (𝓝 (x,w)) (𝓝 (x i)) :=
        ((continuous_apply i).comp continuous_fst).continuousAt
      have b : Tendsto (fun p : Moves × (ℕ → ℕ) => p.2 i) (𝓝 (x,w)) (𝓝 (w i)) :=
        ((continuous_apply i).comp continuous_snd).continuousAt
      rw [nhds_discrete Bool] at a
      rw [nhds_discrete ℕ] at b
      exact (tendsto_pure.mp a).and (tendsto_pure.mp b)
    obtain ⟨p,hp,e⟩ := (freq.and_eventually approx).exists
    exact ⟨p.1,p.2,hp,fun i le => e i (Finset.mem_range.mpr (Nat.lt_succ_of_le le))⟩
  · intro h x w approx
    have existsPair (n : ℕ) : ∃ p : Moves × (ℕ → ℕ), R p.1 p.2 ∧
        ∀ i ≤ n, p.1 i = x i ∧ p.2 i = w i := by
      obtain ⟨y,v,r,e⟩ := approx n
      exact ⟨(y,v),r,e⟩
    let p := fun n => Classical.choose (existsPair n)
    have spec (n) : R (p n).1 (p n).2 ∧ ∀ i ≤ n, (p n).1 i = x i ∧ (p n).2 i = w i :=
      Classical.choose_spec (existsPair n)
    refine h.mem_of_tendsto (f := p) (x := (x,w)) (b := atTop) ?_
      (Eventually.of_forall fun n => (spec n).1)
    rw [Prod.tendsto_iff,tendsto_pi_nhds,tendsto_pi_nhds]
    constructor
    · intro i
      rw [nhds_discrete Bool]
      exact tendsto_pure.mpr ((eventually_ge_atTop i).mono fun n le => ((spec n).2 i le).1)
    · intro i
      rw [nhds_discrete ℕ]
      exact tendsto_pure.mpr ((eventually_ge_atTop i).mono fun n le => ((spec n).2 i le).2)

theorem analytic_iff (P : Moves → Prop) :
    Analytic P ↔ ∃ F : Set (Moves × (ℕ → ℕ)), IsClosed F ∧ ∀ x, P x ↔ ∃ w, (x,w) ∈ F := by
  constructor
  · rintro ⟨R,h,e⟩
    exact ⟨_,(closed_iff R).mp h,e⟩
  · rintro ⟨F,h,e⟩
    exact ⟨fun x w => (x,w) ∈ F,(closed_iff _).mpr h,e⟩

end Cardinals.FourthMark.DST
