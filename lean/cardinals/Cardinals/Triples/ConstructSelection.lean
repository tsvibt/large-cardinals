module

public import Cardinals.Triples.ConstructQuantifier

/-! Evaluate arbitrary standard formulas by operations on listed sets. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Language
set_option maxHeartbeats 4000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} {X B : V} {n : ℕ}

def Pushed (e : V → Fin n → V) (u : V) :=
  kpair.π₁ u :> e (kpair.π₂ u)

theorem push_def (e : V → Fin n → V) (de : ∀ i, ℒₛₑₜ-function₁ (fun u => e u i)) :
    ∀ i, ℒₛₑₜ-function₁ (fun u => Pushed e u i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (inferInstance : ℒₛₑₜ-function₁[V] kpair.π₁)
  | succ i =>
    have := de i
    exact DefinableFunction₁.comp (F := fun x => e x i)
      (inferInstance : ℒₛₑₜ-function₁[V] kpair.π₂)

theorem bound_def (ops : List Operation) (φ : SetTheorySemiproposition (n+1))
    (ε : ℕ → V) (e : V → Fin n → V) (de : ∀ i, ℒₛₑₜ-function₁ (fun u => e u i)) :
    ℒₛₑₜ-relation (fun x y => Sat (Member ops) φ (y :> e x) ε) := by
  apply sat_def (Catalogue.listed_def _) φ (fun x y => y :> e x) ε
  intro i
  cases i using Fin.cases with
  | zero => exact DefinableFunction.projection 1
  | succ i =>
    have := de i
    exact DefinableFunction₁.comp (F := fun x => e x i) (DefinableFunction.projection 0)

variable (h : Adequate V ops)
include h

theorem push_tracks (hx : Member ops X) (hb : Member ops B)
    (e : V → Fin n → V) (t : ∀ i, Tracks ops X (fun u => e u i)) :
    ∀ i, Tracks ops (B ×ˢ X) (fun u => Pushed e u i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h.first hx hb
  | succ i => exact h.lift hb (t i)

theorem select_sat (φ : SetTheorySemiproposition n) (ε : ℕ → V)
    (he : ∀ j, Member ops (ε j)) (X : V) (hx : Member ops X)
    (e : V → Fin n → V) (t : ∀ i, Tracks ops X (fun u => e u i))
    (de : ∀ i, ℒₛₑₜ-function₁ (fun u => e u i)) :
    Select ops X (fun u => Sat (Member ops) φ (e u) ε) := by
  induction φ generalizing X with
  | verum => exact ⟨X,hx,fun u => (and_iff_left trivial).symm⟩
  | falsum => exact ⟨∅,ordinal _ inferInstance,fun u => by simp [Sat]⟩
  | rel r a => exact h.atom hx e t ε he r a
  | nrel r a => exact h.neg hx (h.atom hx e t ε he r a)
  | and _ _ l r => exact h.conj hx (l _ hx e t de) (r _ hx e t de)
  | or _ _ l r => exact h.disj hx (l _ hx e t de) (r _ hx e t de)
  | exs φ ih =>
    exact h.existential _ (bound_def ops φ ε e de) (fun _ hb =>
      ih _ (h.prod hb hx) (Pushed e) (push_tracks h hx hb e t) (push_def e de))
  | all φ ih =>
    exact h.universal hx _ (bound_def ops φ ε e de) (fun _ hb =>
      ih _ (h.prod hb hx) (Pushed e) (push_tracks h hx hb e t) (push_def e de))

end Cardinals.Triples.Construct
end
