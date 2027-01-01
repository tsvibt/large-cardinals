module
public import Replay.FolInstantiation

@[expose] public section

/-! The converse proof translation. This identifies the standard
meaning of the consistency sentence with absence of a refutation
in the textbook calculus, for every list of extra axioms. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Fol
open Host

variable {a b c : Form} {Γ : List Form} {i j k : ℕ}

/-- Generalization is permitted under fresh assumptions only. -/
private inductive Local (Γ : List Form) : Form → Prop where
  | known {f} : Proof Textbook Infer f → Local Γ f
  | ax {f} : Textbook f → Local Γ f
  | hyp {f} : f ∈ Γ → Local Γ f
  | mp {f g} : Local Γ (.imp f g) → Local Γ f → Local Γ g
  | gen (n : ℕ) {f} : (∀ p ∈ Γ, Fresh n p) → Local Γ f → Local Γ (.all n f)

private theorem identity (a : Form) : Local Γ (.imp a a) :=
  .mp (.mp (.ax (.s a (.imp a a) a)) (.ax (.k _ _))) (.ax (.k _ _))

private theorem ded (p : Local (a :: Γ) b) : Local Γ (.imp a b) := by
  induction p with
  | known h => exact .mp (.ax (.k _ _)) (.known h)
  | ax h => exact .mp (.ax (.k _ _)) (.ax h)
  | hyp h =>
    rcases List.mem_cons.mp h with rfl|h
    · exact identity _
    exact .mp (.ax (.k _ _)) (.hyp h)
  | mp _ _ f g => exact .mp (.mp (.ax (.s _ _ _)) f) g
  | gen n h _ ih =>
    exact .mp (.ax (.quantified _ _ _ (h _ (by simp))))
      (.gen n (fun _ h' => h _ (List.mem_cons_of_mem _ h')) ih)

private theorem finish (p : Local [] a) : Proof Textbook Infer a := by
  induction p with
  | known h => exact h
  | ax h => exact .given h
  | hyp h => simp at h
  | mp _ _ f g => exact .apply g f (.mp _ _)
  | gen i _ _ ih => exact .apply ih ih (.gen i _)

private theorem liftLocal (p : Proof Textbook Infer a) : Local Γ a := .known p

private theorem selfFree (i : ℕ) (a : Form) : FreeFor i i a := by
  induction a with
  | bot | eq | mem => trivial
  | imp _ _ p q => exact ⟨p,q⟩
  | all j a p =>
    by_cases h : j = i
    · exact .inl h
    exact .inr (.inr ⟨h,p⟩)

private theorem spec (i : ℕ) (a : Form) : Local Γ (.imp (.all i a) a) := by
  simpa only [subst_self] using
    (Local.ax (Γ := Γ) (.instantiate i i a (selfFree i a)))

private theorem quantify (h : Fresh i a) : Local Γ (.imp a (.all i a)) :=
  liftLocal (finish (ded (.gen i (by simpa using h) (.hyp (by simp)))))

private theorem distribute (i : ℕ) (a b : Form) :
    Local Γ (.imp (.all i (.imp a b)) (.imp (.all i a) (.all i b))) := by
  apply liftLocal
  apply finish
  apply ded
  apply ded
  apply Local.gen i
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact .inl rfl
  exact ((spec i (.imp a b)).mp (.hyp (by simp))).mp
    ((spec i a).mp (.hyp (by simp)))

private theorem commuteAll (i j : ℕ) (a : Form) :
    Local Γ (.imp (.all i (.all j a)) (.all j (.all i a))) := by
  apply liftLocal
  apply finish
  apply ded
  apply Local.gen j
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact .inr (.inl rfl)
  apply Local.gen i
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact .inl rfl
  exact (spec j _).mp ((spec i _).mp (.hyp (by simp)))

private theorem propagation (i : ℕ) (a b : Form) :
    Local [] (.imp (.all i (.imp a (.all i a))) (.imp (.imp b (.all i b))
      (.imp (.imp a b) (.all i (.imp a b))))) := by
  have key : Local [] (.imp (.all i (.imp a (.all i a)))
      (.imp (.imp (.all i a) (.all i b)) (.all i (.imp a b)))) := by
    apply ded
    apply ded
    apply Local.gen i
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact ⟨.inl rfl,.inl rfl⟩
      exact .inl rfl
    apply ded
    exact (spec i b).mp
      ((Local.hyp (f := .imp (.all i a) (.all i b)) (by simp)).mp
        (((spec i (.imp a (.all i a))).mp (.hyp (by simp))).mp (.hyp (by simp))))
  apply ded
  apply ded
  apply ded
  apply (liftLocal (finish key)).mp (.hyp (by simp)) |>.mp
  apply ded
  exact (Local.hyp (f := .imp b (.all i b)) (by simp)).mp
    ((Local.hyp (f := .imp a b) (by simp)).mp ((spec i a).mp (.hyp (by simp))))

private theorem exists_eq (i j : ℕ) (a : Form) :
    Local [] (.imp (.all i (.imp (.eq i j) (.all i a))) a) := by
  let b := Form.imp (.eq i j) (.all i a)
  have h : FreeFor i j b := ⟨trivial,.inl rfl⟩
  have e : subst i j b = .imp (.eq j j) (.all i a) := by simp [b,subst,replace]
  have p : Local [] (.imp (.all i b) (.imp (.eq j j) (.all i a))) :=
    e ▸ Local.ax (.instantiate i j b h)
  apply ded
  exact (spec i a).mp (((liftLocal (finish p)).mp (.hyp (by simp [b]))).mp (.ax (.reflexive _)))

/-- Use a fresh auxiliary variable so that the equality axiom may
change one argument even when the two original arguments coincide. -/
private theorem atomic (i j k : ℕ) :
    Local [] (.imp (.eq i j) (.imp (.eq i k) (.eq j k))) ∧
    Local [] (.imp (.eq i j) (.imp (.mem i k) (.mem j k))) ∧
    Local [] (.imp (.eq i j) (.imp (.mem k i) (.mem k j))) := by
  let n := j+k+1
  have hn : k ≠ n := by unfold n; omega
  have hj : j ≠ n := by unfold n; omega
  have specializeAt (p : Form) (d : Local [] p) (hp : FreeFor n i p) :
      Local [] (subst n i p) :=
    .mp (.ax (.instantiate _ _ _ hp)) (.gen _ (by simp) d)
  have ea := Local.ax (Γ := []) (.replace n j (.eq n k) trivial)
  have la := Local.ax (Γ := []) (.replace n j (.mem n k) trivial)
  have ra := Local.ax (Γ := []) (.replace n j (.mem k n) trivial)
  simp only [subst,replace,ite_eq_right hn] at ea la ra
  refine ⟨?_,?_,?_⟩
  · simpa [subst,replace,hn,hj] using specializeAt _ ea ⟨trivial,trivial,trivial⟩
  · simpa [subst,replace,hn,hj] using specializeAt _ la ⟨trivial,trivial,trivial⟩
  simpa [subst,replace,hn,hj] using specializeAt _ ra ⟨trivial,trivial,trivial⟩

theorem textbook_axiom (h : Extend Axiom a) : Proof Textbook Infer a := by
  apply finish
  cases h with
  | k => exact .ax (.k _ _)
  | s => exact .ax (.s _ _ _)
  | classical => exact .ax (.classical _)
  | specialize => exact spec _ _
  | distribute => exact distribute _ _ _
  | base p =>
    cases p with
    | contra a b =>
      apply ded
      apply ded
      apply (Local.ax (.classical _)).mp
      apply ded
      exact ((Local.hyp (f := .imp (.imp a .bot) (.imp b .bot)) (by simp)).mp
        (.hyp (by simp))).mp (.hyp (by simp))
    | quantified i a b =>
      apply ded
      apply ded
      exact ((distribute i (.all i a) b).mp (.hyp (by simp))).mp
        ((quantify (show Fresh i (.all i a) from .inl rfl)).mp (.hyp (by simp)))
    | existsEq => exact exists_eq _ _ _
    | eq i j k => exact (atomic i j k).1
    | left i j k => exact (atomic i j k).2.1
    | right i j k => exact (atomic i j k).2.2
    | bot => exact quantify trivial
    | freshEq _ _ _ p q => exact quantify ⟨p,q⟩
    | freshMem _ _ _ p q => exact quantify ⟨p,q⟩
    | commute => exact commuteAll _ _ _
    | propagate => exact propagation _ _ _

variable {A : Form → Prop}

private theorem extra_textbook (p : Proof Textbook Infer a) :
    Proof (fun f => Textbook f ∨ A f) Infer a := by
  induction p with
  | given h => exact .given (.inl h)
  | apply _ _ step ih jh => exact .apply ih jh step

theorem to_textbook (p : Proof (Extend (fun f => Axiom f ∨ A f)) Infer a) :
    Proof (fun f => Textbook f ∨ A f) Infer a := by
  induction p with
  | given h =>
    cases h with
    | base h =>
      rcases h with h|h
      · exact extra_textbook (textbook_axiom (.base h))
      exact .given (.inr h)
    | k => exact extra_textbook (textbook_axiom (.k _ _))
    | s => exact extra_textbook (textbook_axiom (.s _ _ _))
    | classical => exact extra_textbook (textbook_axiom (.classical _))
    | specialize => exact extra_textbook (textbook_axiom (.specialize _ _))
    | distribute => exact extra_textbook (textbook_axiom (.distribute _ _ _))
  | apply _ _ step ih jh => exact .apply ih jh step

theorem textbook_iff :
    Proof (Extend (fun f => Axiom f ∨ A f)) Infer a ↔
      Proof (fun f => Textbook f ∨ A f) Infer a :=
  ⟨to_textbook,of_textbook⟩

theorem standard_consistency (extra : List Form) (ρ : ℕ → ℕ) :
    Arith.Fm.raw standard standardBinary.key ρ (Sets.consistency test extra) ↔
      ¬ Proof (fun f => Textbook f ∨ Sets.nonlogical extra f) Infer .bot :=
  (Sets.standard_consistency adequate extra ρ).trans (not_congr textbook_iff)

theorem checked_iff (extra : List Form) :
    (∃ s m n, checkTape (localRule (extend (Sets.base test extra))) s m n = true) ↔
      Proof (fun f => Textbook f ∨ Sets.nonlogical extra f) Infer .bot :=
  (Sets.checked_iff adequate extra).trans textbook_iff

end Replay.Refutation.Hilbert.Fol
