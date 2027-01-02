module
public import ReplaySteel.HilbertWitness

@[expose] public section
/-! Extend a consistent finite context by deciding all formulas in turn.
A false universal gets a counterinstance at the same finite stage. -/
open Replay.Refutation Replay.Refutation.Hilbert Replay.Refutation.Hilbert.Fol
namespace ReplaySteel.Henkin

variable {A : Form → Prop} {Γ : List Form} {a b : Form}

structure Complete (A : Form → Prop) (P : Form → Prop) : Prop where
  global : ∀ {a : Form}, Global A a → P a
  mp : ∀ {a b : Form}, P (.imp a b) → P a → P b
  reject : ¬ P .bot
  decide : ∀ a, P a ∨ P (.imp a .bot)
  counter : ∀ i a, ¬ P (.all i a) → ∃ j, width (.all i a) ≤ j ∧ ¬ P (subst i j a)

private abbrev Stage (A : Form → Prop) := {Γ : List Form // Cons A Γ}

private def Done (A : Form → Prop) (Γ : List Form) (f : Form) :=
  Local A Γ f ∨ (Local A Γ (.imp f .bot) ∧
    ∀ i a, f = .all i a → ∃ j, width f ≤ j ∧ Local A Γ (.imp (subst i j a) .bot))

private theorem advance (c : Stage A) (f : Form) :
    ∃ d : Stage A, c.val ⊆ d.val ∧ Done A d.val f := by
  by_cases p : Local A c.val f
  · exact ⟨c,fun _ h => h,.inl p⟩
  let l := Form.imp f .bot :: c.val
  have hl : Cons A l := deny p
  by_cases u : ∃ i a, f = .all i a
  · obtain ⟨i,a,rfl⟩ := u
    have t : ¬ Local A l (.all i a) := fun q => hl (.mp (.hyp (.head _)) q)
    obtain ⟨j,hj,hc⟩ := witness t
    refine ⟨⟨_,hc⟩,fun _ h => .tail _ (.tail _ h),.inr ⟨.hyp (.tail _ (.head _)),?_⟩⟩
    rintro k b e
    cases e
    exact ⟨j,hj,.hyp (.head _)⟩
  exact ⟨⟨l,hl⟩,fun _ h => .tail _ h,.inr ⟨.hyp (.head _),
    fun i a e => (u ⟨i,a,e⟩).elim⟩⟩

theorem extend_context (h : Cons A Γ) (enum : ℕ → Form) (onto : ∀ f, ∃ n, enum n = f) :
    ∃ P, Complete A P ∧ ∀ f ∈ Γ, P f := by
  let chain : ℕ → Stage A :=
    Nat.rec ⟨Γ,h⟩ (fun n c => (advance c (enum n)).choose)
  have step (n : ℕ) : (chain n).val ⊆ (chain (n+1)).val ∧
      Done A (chain (n+1)).val (enum n) := (advance (chain n) (enum n)).choose_spec
  have inc {m n : ℕ} (le : m ≤ n) : (chain m).val ⊆ (chain n).val := by
    induction le with
    | refl => exact fun _ h => h
    | step _ ih => exact fun _ h => (step _).1 (ih h)
  let P := fun a => ∃ n, Local A (chain n).val a
  have mp {a b : Form} : P (.imp a b) → P a → P b := by
    rintro ⟨m,p⟩ ⟨n,q⟩
    exact ⟨max m n,.mp (p.mono (inc (Nat.le_max_left _ _)))
      (q.mono (inc (Nat.le_max_right _ _)))⟩
  have reject : ¬ P .bot := fun ⟨n,p⟩ => (chain n).property p
  have doneAt (f : Form) : ∃ n, Done A (chain n).val f := by
    obtain ⟨n,rfl⟩ := onto f
    exact ⟨n+1,(step n).2⟩
  refine ⟨P,⟨fun p => ⟨0,.global p⟩,@mp,reject,?_,?_⟩,fun _ hf => ⟨0,.hyp hf⟩⟩
  · intro f
    obtain ⟨n,p|⟨p,_⟩⟩ := doneAt f
    · exact .inl ⟨n,p⟩
    exact .inr ⟨n,p⟩
  intro i a neg
  obtain ⟨n,p|⟨_,p⟩⟩ := doneAt (.all i a)
  · exact (neg ⟨n,p⟩).elim
  obtain ⟨j,hj,q⟩ := p i a rfl
  exact ⟨j,hj,fun r => reject (mp ⟨n,q⟩ r)⟩

namespace Complete
variable {P : Form → Prop} (H : Complete A P)
include H

theorem logic (h : Textbook a) : P a := H.global (of_textbook (.given (.inl h)))

theorem imp_iff : P (.imp a b) ↔ (P a → P b) := by
  refine ⟨H.mp,fun f => ?_⟩
  rcases H.decide a with h|h
  · exact H.mp (H.logic (.k _ _)) (f h)
  have g : Local A [] (.imp (.imp a .bot) (.imp a b)) := by
    apply Local.discharge
    apply Local.discharge
    exact Local.explode (.mp (.hyp (.tail _ (.head _))) (.hyp (.head _)))
  exact H.mp (H.global g.close) h

/-- Arbitrarily high names for each equivalence class. Ask for a
counterexample to "every j is distinct from k", with j already high. -/
theorem high_name (k n : ℕ) : ∃ l, n ≤ l ∧ P (.eq l k) := by
  let j := max k n + 1
  have d : k ≠ j := by unfold j; omega
  have t : ¬ P (.all j (.imp (.eq j k) .bot)) := by
    intro p
    have q := H.mp (H.logic (.instantiate j k (.imp (.eq j k) .bot) ⟨trivial,trivial⟩)) p
    simp only [subst,replace,ite_eq_right d] at q
    exact H.reject (H.mp q (H.logic (.reflexive _)))
  obtain ⟨l,hl,u⟩ := H.counter _ _ t
  simp only [subst,replace,ite_eq_right d] at u
  simp only [width,j] at hl
  exact ⟨l,by omega,(H.decide _).resolve_right u⟩

end Complete
end ReplaySteel.Henkin
