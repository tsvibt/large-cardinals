module

public import Cardinals.Triples.ConstructWorldSub

/-! Basic set theory in the transitive class of outputs. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

local notation "𝒲" => World (Member (V := V) ops)

instance worldNonempty : Nonempty 𝒲 := ⟨⟨∅,ordinal ops inferInstance⟩⟩

theorem world_empty : ∃ u : 𝒲, ∀ v, v ∉ u :=
  ⟨⟨∅,ordinal ops inferInstance⟩,fun v => (show v.val ∉ (∅ : V) from not_mem_empty)⟩

include h

theorem world_ext (x y : 𝒲) : x = y ↔ ∀ t, t ∈ x ↔ t ∈ y := by
  constructor
  · rintro rfl t
    rfl
  intro eq
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro t
  exact ⟨fun ht => (eq ⟨t,down h x.property ht⟩).mp ht,
    fun ht => (eq ⟨t,down h y.property ht⟩).mpr ht⟩

theorem world_pairing (x y : 𝒲) : ∃ z : 𝒲, ∀ t, t ∈ z ↔ t = x ∨ t = y := by
  refine ⟨⟨doubleton x.val y.val,two h _ _ x.property y.property⟩,fun t => ?_⟩
  change t.val ∈ doubleton x.val y.val ↔ _
  exact mem_doubleton_iff.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem world_union (x : 𝒲) : ∃ z : 𝒲, ∀ t, t ∈ z ↔ ∃ y ∈ x, t ∈ y := by
  have hu : Member ops (⋃ˢ x.val) :=
    operate (h.basic _ sUnionOp_mem) x.property x.property ((sUnionOp_iff ..).mpr rfl)
  refine ⟨⟨⋃ˢ x.val,hu⟩,fun t => ?_⟩
  change t.val ∈ ⋃ˢ x.val ↔ _
  rw [mem_sUnion_iff]
  exact ⟨fun ⟨y,hy,ty⟩ => ⟨⟨y,down h x.property hy⟩,hy,ty⟩,
    fun ⟨y,hy,ty⟩ => ⟨y.val,hy,ty⟩⟩

theorem world_subset (x y : 𝒲) : x ⊆ y ↔ x.val ⊆ y.val :=
  ⟨fun sub t ht => sub ⟨t,down h x.property ht⟩ ht,fun sub t => sub t.val⟩

theorem world_power (hs : subOp ∈ ops) (x : 𝒲) : ∃ z : 𝒲, ∀ t, t ∈ z ↔ t ⊆ x := by
  obtain ⟨z,hz,spec⟩ := relative_power h hs x.property
  refine ⟨⟨z,hz⟩,fun t => (spec t.val).trans ?_⟩
  rw [world_subset h]
  exact ⟨And.right,fun sub => ⟨t.property,sub⟩⟩

theorem world_foundation (x : 𝒲) (ne : ∃ t, t ∈ x) : ∃ y ∈ x, ∀ t ∈ x, t ∉ y := by
  obtain ⟨t,ht⟩ := ne
  have : IsNonempty x.val := ⟨t.val,ht⟩
  obtain ⟨y,hy,least⟩ := foundation x.val
  exact ⟨⟨y,down h x.property hy⟩,hy,fun t => least t.val⟩

theorem world_infinity :
    ∃ I : 𝒲, (∀ e : 𝒲, SetTheory.IsEmpty e → e ∈ I) ∧
      (∀ x ∈ I, ∀ y : 𝒲, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I) := by
  refine ⟨⟨ω,ordinal ops inferInstance⟩,?_,?_⟩
  · intro e he
    have eq : e.val = ∅ := mem_ext_iff.mpr fun t =>
      iff_of_false (fun ht => he ⟨t,down h e.property ht⟩ ht) not_mem_empty
    change e.val ∈ (ω : V)
    rw [eq]
    exact empty_mem_ω
  intro x hx y hy
  have eq : y.val = succ x.val := by
    apply mem_ext_iff.mpr
    intro t
    rw [mem_succ_iff]
    constructor
    · intro ht
      rcases (hy ⟨t,down h y.property ht⟩).mp ht with e | m
      · exact .inl (congrArg Subtype.val e)
      exact .inr m
    rintro (rfl | m)
    · exact (hy x).mpr (.inl rfl)
    exact (hy ⟨t,down h x.property m⟩).mpr (.inr m)
  change y.val ∈ (ω : V)
  rw [eq]
  exact ω_succ_closed hx

theorem world_bst (hs : subOp ∈ ops) : 𝒲↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro φ ax
  cases ax with
  | equality σ hs =>
    have he : 𝒲↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
    simpa using models_theory_iff.mp he _ hs
  | empty_set => simpa [SetTheory.IsEmpty] using world_empty (V := V) (ops := ops)
  | extensionality => simpa using world_ext h
  | pairing => simpa using world_pairing h
  | union => simpa using world_union h
  | power_set => simpa using world_power h hs
  | infinity => simpa [val_isSucc_iff] using world_infinity h
  | foundation => simpa [isNonempty_def] using world_foundation h

end Cardinals.Triples.Construct
end
