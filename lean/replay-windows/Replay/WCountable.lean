module
public import Replay.WCountermodel
public import Mathlib.Basic.Denumerable

@[expose] public section

/-! Present a countable model on precisely the natural numbers by a
bijection. This avoids both a quotient equality and repeated names for
the same element. The membership relation may be externally ill founded. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Host

variable {D E : Type} {R : D → D → Prop}

/-- The singleton operation is injective and misses the empty set. -/
theorem infinite_domain (h : Sets.Axioms R) : Infinite D := by
  choose single hs using fun x => h.pairing x x
  have inj : Function.Injective single := by
    intro x y he
    have hx : R x (single x) := (hs x x).mpr (.inl rfl)
    rw [he] at hx
    exact ((hs y x).mp hx).elim id id
  constructor
  intro hf
  obtain ⟨z,hz⟩ := h.empty
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective inj z
  exact hz x ((hs x x).mpr (.inl rfl))

theorem eval_pullback (e : E ≃ D) (f : Form) (s : ℕ → E) :
    f.eval (fun x y => R (e x) (e y)) s ↔ f.eval R (e ∘ s) := by
  induction f generalizing s with
  | bot | mem => rfl
  | eq => exact e.injective.eq_iff.symm
  | imp a b ih jh => exact imp_congr (ih s) (jh s)
  | all i a ih =>
    have update (x : E) : e ∘ assign s i x = assign (e ∘ s) i (e x) := by
      funext j
      by_cases h : j = i <;> simp [assign,h]
    simp only [Form.eval,ih,update]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact h x
    exact fun h x => h (e x)

theorem models_pullback {A : Form → Prop} (e : E ≃ D) (h : Models R A) :
    Models (fun x y => R (e x) (e y)) A :=
  fun f hf s => (eval_pullback e f s).mpr (h f hf _)

/-- Exact agreement between the external countable conclusion and the
internal model sentence evaluated in full standard arithmetic. -/
theorem countable_model_iff (ns : List ℕ) (ss : List (ℕ → Bool)) :
    countable_model ↔ standard.ambient.eval hasModel ns ss := by
  constructor
  · rintro ⟨D,c,R,h,w⟩
    let _ : Infinite D := infinite_domain h
    obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ D))
    exact Coded.write_model (Sets.adequate [sentence])
      (models_pullback e ((models_iff R).mpr ⟨h,w⟩)) ns ss
  intro p
  obtain ⟨R,q⟩ := (hasModel_standard ns ss).mp p
  exact ⟨ℕ,inferInstance,R,q⟩

theorem hasModel_of_RW (kw : Source.Consequence Theory hasModel) (h : RW) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval hasModel ns ss :=
  (countable_model_iff ns ss).mp (model_of_RW kw h)

end Replay.Refutation.Hilbert.W
