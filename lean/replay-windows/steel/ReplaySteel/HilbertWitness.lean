module
public import Replay.FolEquivalence

@[expose] public section
/-! Local deduction and fresh witnesses for Replay's actual Hilbert calculus. -/
open Replay.Refutation Replay.Refutation.Hilbert Replay.Refutation.Hilbert.Fol
namespace ReplaySteel.Henkin

def width : Form → ℕ
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .imp a b => max (width a) (width b)
  | .all i a => max (i+1) (width a)

variable {A : Form → Prop} {Γ Δ : List Form} {a b : Form} {i j : ℕ}

theorem fresh (h : width a ≤ j) : Fresh j a := by
  induction a with
  | bot => trivial
  | eq | mem => simp only [width] at h; exact ⟨by omega,by omega⟩
  | imp _ _ p q => exact ⟨p (Nat.max_le.mp h).1,q (Nat.max_le.mp h).2⟩
  | all _ _ p => exact .inr (p (Nat.max_le.mp h).2)

/-- The reverse substitution is capture free even in the presence of
shadowed occurrences of i. -/
theorem rename_back (h : width a ≤ j) :
    FreeFor i j a ∧ FreeFor j i (subst i j a) ∧ subst j i (subst i j a) = a := by
  have atom (k : ℕ) (hk : k < j) : replace j i (replace i j k) = k := by
    by_cases e : k = i <;> simp [replace,e,Nat.ne_of_lt hk]
  induction a with
  | bot => exact ⟨trivial,trivial,rfl⟩
  | eq k l | mem k l =>
    simp only [width] at h
    exact ⟨trivial,trivial,by simp only [subst,atom k (by omega),atom l (by omega)]⟩
  | imp a b p q =>
    obtain ⟨u,v,e⟩ := p (Nat.max_le.mp h).1
    obtain ⟨w,x,f⟩ := q (Nat.max_le.mp h).2
    exact ⟨⟨u,w⟩,⟨v,x⟩,by simp only [subst,e,f]⟩
  | all k a p =>
    simp only [width] at h
    have m : k ≠ j := by omega
    have l : width a ≤ j := by omega
    by_cases e : k = i
    · rw [subst,ite_eq_left e]
      exact ⟨.inl e,.inr (.inl (fresh l)),subst_fresh _ _ (fresh h)⟩
    obtain ⟨u,v,r⟩ := p l
    rw [subst,ite_eq_right e]
    exact ⟨.inr (.inr ⟨m,u⟩),.inr (.inr ⟨e,v⟩),by rw [subst,ite_eq_right m,r]⟩

abbrev Global (A : Form → Prop) := Proof (Extend (fun f => Axiom f ∨ A f)) Infer

/-- Generalization applies unconditionally only to global theorems. -/
inductive Local (A : Form → Prop) (Γ : List Form) : Form → Prop where
  | global {a : Form} : Global A a → Local A Γ a
  | hyp {a : Form} : a ∈ Γ → Local A Γ a
  | mp {a b : Form} : Local A Γ (.imp a b) → Local A Γ a → Local A Γ b

namespace Local

theorem textbook (p : Textbook a) : Local A Γ a :=
  .global (of_textbook (.given (.inl p)))

theorem mono (h : Γ ⊆ Δ) (p : Local A Γ a) : Local A Δ a := by
  induction p with
  | global p => exact .global p
  | hyp p => exact .hyp (h p)
  | mp _ _ f g => exact .mp f g

theorem discharge (p : Local A (a :: Γ) b) : Local A Γ (.imp a b) := by
  induction p with
  | global h => exact .mp (.textbook (.k _ _)) (.global h)
  | hyp h =>
    rcases List.mem_cons.mp h with rfl|h
    · rename_i a
      exact .mp (.mp (.textbook (.s _ (.imp a a) _)) (.textbook (.k _ _))) (.textbook (.k _ _))
    exact .mp (.textbook (.k _ _)) (.hyp h)
  | mp _ _ f g => exact .mp (.mp (.textbook (.s _ _ _)) f) g

theorem close (p : Local A [] a) : Global A a := by
  induction p with
  | global h => exact h
  | hyp h => simp at h
  | mp _ _ f g => exact .apply g f (.mp _ _)

theorem gen (h : ∀ f ∈ Γ, Fresh i f) (p : Local A Γ a) : Local A Γ (.all i a) := by
  induction p with
  | global q => exact .global (.apply q q (.gen i _))
  | hyp q => exact .mp (.global (independence (fun _ u => .inl u) i (h _ q))) (.hyp q)
  | mp _ _ f g => exact .mp (.mp (.global (.given (.distribute _ _ _))) f) g

theorem explode (p : Local A Γ .bot) : Local A Γ a :=
  .mp (.textbook (.classical _)) (.mp (.textbook (.k _ _)) p)

end Local

abbrev Cons (A : Form → Prop) (Γ : List Form) := ¬ Local A Γ .bot

theorem deny (h : ¬ Local A Γ a) : Cons A (.imp a .bot :: Γ) :=
  fun p => h (.mp (.textbook (.classical _)) p.discharge)

theorem witness (h : ¬ Local A Γ (.all i a)) :
    ∃ j, width (.all i a) ≤ j ∧ Cons A (.imp (subst i j a) .bot :: Γ) := by
  obtain ⟨j,hj,hΓ⟩ : ∃ j, width (.all i a) ≤ j ∧ ∀ f ∈ Γ, width f ≤ j := by
    suffices ∀ l : List Form, ∃ j, width (.all i a) ≤ j ∧ ∀ f ∈ l, width f ≤ j from this Γ
    intro l
    induction l with
    | nil => exact ⟨_,Nat.le_refl _,by simp⟩
    | cons f l ih =>
      obtain ⟨k,hk,hl⟩ := ih
      refine ⟨max k (width f),Nat.le_trans hk (Nat.le_max_left _ _),fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl|t
      · exact Nat.le_max_right _ _
      exact Nat.le_trans (hl _ t) (Nat.le_max_left _ _)
  refine ⟨j,hj,deny fun p => h ?_⟩
  simp only [width] at hj
  obtain ⟨_,rev,e⟩ := rename_back (a := a) (j := j) (i := i) (by omega)
  have g := p.gen (i := j) (fun f hf => fresh (hΓ f hf))
  have q : Local A [] (.imp (.all j (subst i j a)) a) := by
    have t : Local A [] _ := Local.textbook (.instantiate _ _ _ rev)
    rwa [e] at t
  have fr : Fresh i (.all j (subst i j a)) := .inr (fresh_subst (by omega) a)
  have t := Local.mp (.textbook (.quantified _ _ _ fr)) (q.gen (by simp))
  exact .mp (.global t.close) g

end ReplaySteel.Henkin
