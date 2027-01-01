module
public import Replay.FolBasis

@[expose] public section

/-! Derive textbook Hilbert axioms, including substitution of any
variable free for another. This is a syntactic translation of finite
proofs with arbitrary extra axioms. It uses no completeness theorem. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Fol

def replace (i j k : ℕ) : ℕ := if k = i then j else k

/-- Substitute j for free occurrences of i. Theorems using this
operation require the capture proviso FreeFor. -/
def subst (i j : ℕ) : Form → Form
  | .bot => .bot
  | .eq m n => .eq (replace i j m) (replace i j n)
  | .mem m n => .mem (replace i j m) (replace i j n)
  | .imp a b => .imp (subst i j a) (subst i j b)
  | .all k a => if k = i then .all k a else .all k (subst i j a)

/-- No free occurrence of i lies under a binder for j. -/
def FreeFor (i j : ℕ) : Form → Prop
  | .bot | .eq .. | .mem .. => True
  | .imp a b => FreeFor i j a ∧ FreeFor i j b
  | .all k a => k = i ∨ Fresh i a ∨ (k ≠ j ∧ FreeFor i j a)

theorem subst_self (i : ℕ) (a : Form) : subst i i a = a := by
  induction a with
  | bot => rfl
  | eq m n | mem m n =>
    by_cases p : m = i <;> by_cases q : n = i <;> simp [subst,replace,p,q]
  | imp _ _ p q => simp only [subst,p,q]
  | all _ _ p => simp [subst,p]

theorem subst_fresh (i j : ℕ) {a : Form} (h : Fresh i a) : subst i j a = a := by
  induction a with
  | bot => rfl
  | eq m n | mem m n => simp [subst,replace,h.1,h.2]
  | imp a b p q => simp only [subst,p h.1,q h.2]
  | all k a p =>
    rcases h with rfl|h
    · simp [subst]
    simp [subst,p h]

theorem fresh_subst {i j : ℕ} (h : i ≠ j) (a : Form) : Fresh i (subst i j a) := by
  have g (k : ℕ) : replace i j k ≠ i := by
    by_cases e : k = i <;> simp [replace,e,h.symm]
  induction a with
  | bot => trivial
  | eq _ _ | mem _ _ => exact ⟨g _,g _⟩
  | imp _ _ p q => exact ⟨p,q⟩
  | all k a p =>
    rw [subst]
    split
    · exact .inl (by assumption)
    exact .inr p

private abbrev T := Proof (Extend Axiom) Infer

/-- Local hypotheses may be used by modus ponens only. -/
private inductive Der (Γ : List Form) : Form → Prop where
  | known {a} : T a → Der Γ a
  | hyp {a} : a ∈ Γ → Der Γ a
  | mp {a b} : Der Γ (.imp a b) → Der Γ a → Der Γ b

variable {a b c d : Form} {Γ : List Form} {i j k l : ℕ}

private theorem ax (p : Axiom a) : Der Γ a := .known (.given (.base p))

private theorem weaken (p : Der Γ a) : Der (b :: Γ) a := by
  induction p with
  | known h => exact .known h
  | hyp h => exact .hyp (List.mem_cons_of_mem _ h)
  | mp _ _ f g => exact .mp f g

private theorem refl (a : Form) : Der Γ (.imp a a) :=
  .mp (.mp (.known (.given (.s a (.imp a a) a))) (.known (.given (.k _ _))))
    (.known (.given (.k _ _)))

private theorem discharge (p : Der (a :: Γ) b) : Der Γ (.imp a b) := by
  induction p with
  | known h => exact .mp (.known (.given (.k _ _))) (.known h)
  | hyp h =>
    rcases List.mem_cons.mp h with rfl|h
    · exact refl _
    exact .mp (.known (.given (.k _ _))) (.hyp h)
  | mp _ _ f g => exact .mp (.mp (.known (.given (.s _ _ _))) f) g

private theorem close (p : Der [] a) : T a := by
  induction p with
  | known h => exact h
  | hyp h => simp at h
  | mp _ _ f g => exact .apply g f (.mp _ _)

private theorem thenD (p : Der Γ (.imp a b)) (q : Der Γ (.imp b c)) :
    Der Γ (.imp a c) :=
  discharge ((weaken q).mp ((weaken p).mp (.hyp (by simp))))

private theorem generalizeD (i : ℕ) (p : Der [] a) : Der Γ (.all i a) :=
  .known (.apply (close p) (close p) (.gen i _))

private theorem independent (h : Fresh i a) : Der Γ (.imp a (.all i a)) :=
  .known (independence (fun _ p => p) _ h)

private theorem all_right (h : Fresh i a) (p : Der [] (.imp a b)) :
    Der Γ (.imp a (.all i b)) :=
  thenD (independent h) (.mp (.known (.given (.distribute _ _ _))) (generalizeD _ p))

private theorem eq_refl (i : ℕ) : Der Γ (.eq i i) := by
  have u : Der [] (.imp (.eq (i+1) i) (.eq i i)) :=
    discharge ((ax (.eq (i+1) i i)).mp (.hyp (by simp)) |>.mp (.hyp (by simp)))
  have h : Fresh (i+1) (.eq i i) :=
    ⟨Nat.ne_of_lt (Nat.lt_succ_self _),Nat.ne_of_lt (Nat.lt_succ_self _)⟩
  exact (ax (.existsEq (i+1) i (.eq i i))).mp (generalizeD _ (thenD u (independent h)))

private theorem flipEq (p : Der Γ (.eq i j)) : Der Γ (.eq j i) :=
  ((ax (.eq _ _ _)).mp p).mp (eq_refl _)

private theorem mapEq (p : Der Γ (.eq i k)) (q : Der Γ (.eq j l)) :
    Der Γ (.imp (.eq i j) (.eq k l)) := by
  apply discharge
  have r : Der (.eq i j :: Γ) (.eq k j) :=
    ((ax (.eq _ _ _)).mp (weaken p)).mp (.hyp (by simp))
  exact ((ax (.eq _ _ _)).mp (flipEq r)).mp (weaken q)

private theorem mapMem (p : Der Γ (.eq i k)) (q : Der Γ (.eq j l)) :
    Der Γ (.imp (.mem i j) (.mem k l)) :=
  thenD ((ax (.left _ _ _)).mp p) ((ax (.right _ _ _)).mp q)

private theorem mapImp (p : Der Γ (.imp b a)) (q : Der Γ (.imp c d)) :
    Der Γ (.imp (.imp a c) (.imp b d)) :=
  discharge (thenD (thenD (weaken p) (.hyp (by simp))) (weaken q))

private theorem mapAll (h : Fresh i c) (p : Der [c] (.imp a b)) :
    Der [c] (.imp (.all i a) (.all i b)) :=
  .mp (.known (.given (.distribute _ _ _)))
    (.mp (all_right h (discharge p)) (.hyp (by simp)))

private theorem replaceEq (i j k : ℕ) : Der [.eq i j] (.eq k (replace i j k)) := by
  by_cases h : k = i
  · exact .hyp (by simp [replace,h])
  simpa [replace,h] using (eq_refl (Γ := [.eq i j]) k)

private theorem congruence (h : FreeFor i j a) :
    Der [.eq i j] (.imp a (subst i j a)) ∧ Der [.eq i j] (.imp (subst i j a) a) := by
  induction a with
  | bot => exact ⟨refl _,refl _⟩
  | eq m n => exact ⟨mapEq (replaceEq _ _ _) (replaceEq _ _ _),
      mapEq (flipEq (replaceEq _ _ _)) (flipEq (replaceEq _ _ _))⟩
  | mem m n => exact ⟨mapMem (replaceEq _ _ _) (replaceEq _ _ _),
      mapMem (flipEq (replaceEq _ _ _)) (flipEq (replaceEq _ _ _))⟩
  | imp p q u v =>
    exact ⟨mapImp (u h.1).2 (v h.2).1,mapImp (u h.1).1 (v h.2).2⟩
  | all k p u =>
    rw [subst]
    split
    · exact ⟨refl _,refl _⟩
    rename_i d
    rcases h with h|h|⟨e,h⟩
    · exact (d h).elim
    · rw [subst_fresh _ _ h]
      exact ⟨refl _,refl _⟩
    have fr : Fresh k (.eq i j) := ⟨Ne.symm d,e.symm⟩
    exact ⟨mapAll fr (u h).1,mapAll fr (u h).2⟩

theorem substitution (h : FreeFor i j a) :
    Proof (Extend Axiom) Infer (.imp (.eq i j) (.imp a (subst i j a))) :=
  close (discharge (congruence h).1)

/-- Usual universal elimination with its capture proviso. -/
theorem instantiate (h : FreeFor i j a) :
    Proof (Extend Axiom) Infer (.imp (.all i a) (subst i j a)) := by
  by_cases e : i = j
  · subst j
    rw [subst_self]
    exact .given (.specialize _ _)
  have p : Der [] (.imp a (.imp (.eq i j) (.all i (subst i j a)))) := by
    apply discharge
    apply discharge
    exact (independent (fresh_subst e a)).mp
      (((Der.known (substitution h)).mp (.hyp (by simp))).mp (.hyp (by simp)))
  exact close (thenD (.mp (.known (.given (.distribute _ _ _))) (generalizeD _ p))
    (ax (.existsEq i j (subst i j a))))

theorem quantified_implication (h : Fresh i a) (b : Form) :
    Proof (Extend Axiom) Infer (.imp (.all i (.imp a b)) (.imp a (.all i b))) :=
  close (discharge (thenD (independent h)
    (.mp (.known (.given (.distribute _ _ _))) (.hyp (by simp)))))

theorem reflexivity (i : ℕ) : Proof (Extend Axiom) Infer (.eq i i) := close (eq_refl i)

/-- A textbook calculus for the same relational language. The last
two schemes carry the usual free-for side condition. -/
inductive Textbook : Form → Prop where
  | k (a b : Form) : Textbook (.imp a (.imp b a))
  | s (a b c : Form) : Textbook (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | classical (a : Form) : Textbook (.imp (.imp (.imp a .bot) .bot) a)
  | quantified (i : ℕ) (a b : Form) (h : Fresh i a) : Textbook (.imp (.all i (.imp a b)) (.imp a (.all i b)))
  | reflexive (i : ℕ) : Textbook (.eq i i)
  | instantiate (i j : ℕ) (a : Form) (h : FreeFor i j a) : Textbook (.imp (.all i a) (subst i j a))
  | replace (i j : ℕ) (a : Form) (h : FreeFor i j a) : Textbook (.imp (.eq i j) (.imp a (subst i j a)))

theorem contains_textbook (h : Textbook a) : Proof (Extend Axiom) Infer a := by
  cases h with
  | k => exact .given (.k _ _)
  | s => exact .given (.s _ _ _)
  | classical => exact .given (.classical _)
  | quantified _ _ _ p => exact quantified_implication p _
  | reflexive => exact reflexivity _
  | instantiate _ _ _ p => exact instantiate p
  | replace _ _ _ p => exact substitution p

variable {A : Form → Prop}
private theorem with_extra (h : Proof (Extend Axiom) Infer a) :
    Proof (Extend (fun f => Axiom f ∨ A f)) Infer a := by
  induction h with
  | given p =>
    apply Proof.given
    cases p with
    | base h => exact .base (.inl h)
    | k => exact .k _ _
    | s => exact .s _ _ _
    | classical => exact .classical _
    | specialize => exact .specialize _ _
    | distribute => exact .distribute _ _ _
  | apply _ _ step ih jh => exact .apply ih jh step

theorem of_textbook (p : Proof (fun f => Textbook f ∨ A f) Infer a) :
    Proof (Extend (fun f => Axiom f ∨ A f)) Infer a := by
  induction p with
  | given hf =>
    rcases hf with h|h
    · exact with_extra (contains_textbook h)
    exact .given (.base (.inr h))
  | apply _ _ step ih jh => exact .apply ih jh step

end Replay.Refutation.Hilbert.Fol
