module

public import Cardinals.Triples.OrdinalRunTotal

/-! Set bounds for the possible values of a partial map and for positions in an enumeration. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OrdinalRun

set_option maxHeartbeats 2000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Separate the actual domain before applying Replacement. -/
theorem partial_range (A : V) (R : V → V → Prop) (d : ℒₛₑₜ-relation R)
    (single : ∀ a ∈ A, ∀ x y, R a x → R a y → x = y) :
    ∃ B : V, ∀ x, x ∈ B ↔ ∃ a ∈ A, R a x := by
  obtain ⟨D,dD⟩ := separation_exists A (fun a => ∃ x, R a x) (by definability)
  have h (a) (ha : a ∈ D) : ∃! x, R a x := by
    obtain ⟨aA,x,hx⟩ := (dD a).mp ha
    exact ⟨x,hx,fun y hy => single a aA y x hy hx⟩
  obtain ⟨B,dB⟩ := replacement_rel_exists_of_mem_existsUnique D R h d
  refine ⟨B,fun x => (dB x).trans (exists_congr fun a => ?_)⟩
  rw [dD]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x,h.2⟩,h.2⟩⟩

theorem bound_box (A : V) (R : V → V → V → V → V → Prop)
    (dR : ℒₛₑₜ-relation₅ R)
    (single : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ x y,
      R a b c d x → R a b c d y → x = y) :
    ∃ B : V, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ x, R a b c d x → x ∈ B := by
  let Q (p x : V) := R (kpair.π₁ (kpair.π₁ p)) (kpair.π₂ (kpair.π₁ p))
    (kpair.π₁ (kpair.π₂ p)) (kpair.π₂ (kpair.π₂ p)) x
  have dQ : ℒₛₑₜ-relation Q := by
    unfold Q
    apply Language.DefinableRel₅.comp (P := R) <;> definability
  let X := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have uniq (p) (hp : p ∈ X) (x y) (hx : Q p x) (hy : Q p y) : x = y := by
    obtain ⟨l,hl,r,hr,rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hl
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod_iff.mp hr
    simp only [Q,kpair.π₁_kpair,kpair.π₂_kpair] at hx hy
    exact single _ ha _ hb _ hc _ hd _ _ hx hy
  obtain ⟨B,dB⟩ := partial_range X Q dQ uniq
  refine ⟨B,?_⟩
  intro a ha b hb c hc d hd x hx
  exact (dB _).mpr ⟨⟨⟨a,b⟩ₖ,⟨c,d⟩ₖ⟩ₖ,by simp [X,ha,hb,hc,hd],by simpa [Q] using hx⟩

variable {σ : SetTheorySemisentence 2}

/-- This bound only needs injectivity at the level of successful outputs.
The step can be partial and the input set need not be in the range. -/
theorem indices_bounded (B : V)
    (inj : ∀ i j x : V, At σ i x → At σ j x → i = j) :
    ∃ a : V, IsOrdinal a ∧ ∀ x ∈ B, ∀ i, At σ i x → i ∈ a := by
  obtain ⟨D,dom⟩ := partial_range B (fun x i => At σ i x) (by definability)
    (fun x _ i j => inj i j x)
  have ord (i) (hi : i ∈ D) : IsOrdinal i := by
    obtain ⟨_,_,_,_,h,_⟩ := (dom i).mp hi
    exact Seq.isOrdinal_of_mem_lh h
  have o := IsOrdinal.sUnion ord
  refine ⟨succ (⋃ˢ D),inferInstance,?_⟩
  intro x hx i hit
  have hi := (dom i).mpr ⟨x,hx,hit⟩
  have := ord i hi
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hi))

/-- One history covers all attainable members of B. -/
theorem covers_set (hF : Functional V σ) (hT : Total V σ)
    (inj : ∀ i j x : V, At σ i x → At σ j x → i = j) (B : V) :
    ∃ f : V, Run σ f ∧ ∀ x ∈ B, ∀ i, At σ i x → i ∈ lh f ∧ f ‘ i = x ∧ x ∈ range f := by
  obtain ⟨a,o,h⟩ := indices_bounded B inj
  obtain ⟨f,hf,len⟩ := exists_run hF hT o
  refine ⟨f,hf,?_⟩
  intro x hx i hit
  have hi : i ∈ lh f := by rw [len]; exact h x hx i hit
  have eq := At.unique hF (show At σ i (f ‘ i) from ⟨f,hf,hi,rfl⟩) hit
  exact ⟨hi,eq,mem_range_iff.mpr ⟨i,eq ▸ value_mem hf.1 hi⟩⟩

end Cardinals.Triples.OrdinalRun
end
