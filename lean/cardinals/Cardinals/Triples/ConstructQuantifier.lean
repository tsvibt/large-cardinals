module

public import Cardinals.Triples.ConstructBound
public import Cardinals.Triples.ConstructGraph
public import Cardinals.Triples.ConstructSemantics

/-! An existential quantifier is a projection after bounding witnesses.
Both the bound and the projection belong to the class. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Language
set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} {X B : V} {n : ℕ} {p q : V → Prop}

theorem Select.convert (s : Select ops X p) (e : ∀ u ∈ X, p u ↔ q u) : Select ops X q := by
  obtain ⟨r,m,t⟩ := s
  exact ⟨r,m,fun u => (t u).trans (and_congr_right (e u))⟩

namespace Adequate
variable (h : Adequate V ops)
include h

theorem existential (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (cases : ∀ B : V, Member ops B →
      Select ops (B ×ˢ X) (fun u => R (kpair.π₂ u) (kpair.π₁ u))) :
    Select ops X (fun u => ∃ v, Member ops v ∧ R u v) := by
  obtain ⟨B,m,b⟩ := bound ops X R defR
  refine (h.project (cases B m)).convert ?_
  intro u hu
  simp only [kpair.π₂_kpair,kpair.π₁_kpair]
  exact ⟨fun ⟨v,hv,t⟩ => ⟨v,down h.toClosedList m hv,t⟩,b u hu⟩

theorem universal (hx : Member ops X) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (cases : ∀ B : V, Member ops B →
      Select ops (B ×ˢ X) (fun u => R (kpair.π₂ u) (kpair.π₁ u))) :
    Select ops X (fun u => ∀ v, Member ops v → R u v) := by
  have dn : ℒₛₑₜ-relation (fun u v => ¬ R u v) := Definable.not defR
  have no := h.existential (X := X) _ dn (fun B m => h.neg (h.prod m hx) (cases B m))
  exact (h.neg hx no).convert fun u _ => by simp

theorem term (hx : Member ops X) (e : V → Fin n → V) (t : ∀ i, Tracks ops X (fun u => e u i))
    (ε : ℕ → V) (he : ∀ j, Member ops (ε j)) (a : SetTheorySemiterm ℕ n) :
    Tracks ops X (fun u => a.val (e u) ε) := by
  cases a with
  | bvar i => exact t i
  | fvar i => exact h.constant hx (he i)
  | func f _ => exact Empty.elim f

theorem atom (hx : Member ops X) (e : V → Fin n → V) (t : ∀ i, Tracks ops X (fun u => e u i))
    (ε : ℕ → V) (he : ∀ j, Member ops (ε j))
    {k : ℕ} (r : (ℒₛₑₜ).Rel k) (a : Fin k → SetTheorySemiterm ℕ n) :
    Select ops X (fun u => Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (a i).val (e u) ε)) := by
  cases r with
  | eq => exact h.test_eq hx (h.term hx e t ε he (a 0)) (h.term hx e t ε he (a 1))
  | mem => exact h.test_mem hx (h.term hx e t ε he (a 0)) (h.term hx e t ε he (a 1))

end Adequate
end Cardinals.Triples.Construct
end
