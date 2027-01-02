module

public import Cardinals.FourthMark.Statement

/-! Count the disjoint cylinders by filling in exactly the complementary coordinates. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark

variable {X Y I : Type} {k : ℕ} [Fintype X] [DecidableEq X]

def Part.fill (p : Part X Y k) (g : ↥(p.domᶜ) → Y) (x : X) : Y :=
  if h : x ∈ p.dom then p.val ⟨x,h⟩ else g ⟨x, Finset.mem_compl.mpr h⟩

theorem Part.fill_realized (p : Part X Y k) (g : ↥(p.domᶜ) → Y) :
    p.Realized (p.fill g) := by
  intro x
  simp [Part.fill, x.property]

theorem Part.fill_injective (p : Part X Y k) : Function.Injective p.fill := by
  intro g f h
  funext x
  have hx := Finset.mem_compl.mp x.property
  simpa [Part.fill, hx] using congrFun h x.val

variable (D : I → Part X Y k)

def assemble (z : Σ i, ↥((D i).domᶜ) → Y) : X → Y := (D z.1).fill z.2

/-- A tagged free assignment specifies both the unique cylinder and a point of it. -/
theorem assemble_bijective [Fintype Y] [Nonempty Y] [Fintype I]
    (size : Fintype.card I = Fintype.card Y ^ k)
    (clash : ∀ i j, i ≠ j → (D i).Conflict (D j)) :
    Function.Bijective (assemble D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,g⟩ ⟨j,f⟩ h
    change (D i).fill g = (D j).fill f at h
    have e : i = j := by
      by_contra ne
      exact (clash i j ne).disjoint ((D i).fill_realized g) (h.symm ▸ (D j).fill_realized f)
    subst j
    rw [(D i).fill_injective h]
  · have hi : 0 < Fintype.card I := size.symm ▸ Nat.pow_pos Fintype.card_pos
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
    have hk : k ≤ Fintype.card X := (D i).width ▸ (D i).dom.card_le_univ
    rw [Fintype.card_sigma, Fintype.card_fun]
    simp only [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Part.width,
      Finset.sum_const, Finset.card_univ, size]
    change Fintype.card Y ^ k * Fintype.card Y ^ (Fintype.card X - k) = _
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]

theorem partition [Fintype Y] [Nonempty Y] [Fintype I]
    (size : Fintype.card I = Fintype.card Y ^ k)
    (clash : ∀ i j, i ≠ j → (D i).Conflict (D j)) (f : X → Y) :
    ∃! i, (D i).Realized f := by
  obtain ⟨⟨i,g⟩, rfl⟩ := (assemble_bijective D size clash).surjective f
  have h := (D i).fill_realized g
  refine ⟨i,h,?_⟩
  intro j hj
  by_contra ne
  exact (clash j i ne).disjoint hj h

end Cardinals.FourthMark
