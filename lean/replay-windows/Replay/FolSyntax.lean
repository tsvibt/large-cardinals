module
public import Replay.RefSetTheory

@[expose] public section

/-! Tarski's S₂ in the language of membership, following Megill and
Wheeler, *Metamath*, §§3.3.1–2 (pp. 70–71). Negation means implication
to falsity. We split variable independence into atomic cases and
propagation laws. This keeps every numerical proviso local. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Fol

/-- In addition to K, S, specialization, quantifier distribution and
double negation elimination supplied by Extend. -/
inductive Axiom : Form → Prop where
  | contra (a b) : Axiom (.imp (.imp (.imp a .bot) (.imp b .bot)) (.imp b a))
  | quantified (i a b) : Axiom
      (.imp (.all i (.imp (.all i a) b)) (.imp (.all i a) (.all i b)))
  | existsEq (i j a) : Axiom (.imp (.all i (.imp (.eq i j) (.all i a))) a)
  | eq (i j k) : Axiom (.imp (.eq i j) (.imp (.eq i k) (.eq j k)))
  | left (i j k) : Axiom (.imp (.eq i j) (.imp (.mem i k) (.mem j k)))
  | right (i j k) : Axiom (.imp (.eq i j) (.imp (.mem k i) (.mem k j)))
  | bot (i) : Axiom (.imp .bot (.all i .bot))
  | freshEq (i j k) (hj : j ≠ i) (hk : k ≠ i) :
      Axiom (.imp (.eq j k) (.all i (.eq j k)))
  | freshMem (i j k) (hj : j ≠ i) (hk : k ≠ i) :
      Axiom (.imp (.mem j k) (.all i (.mem j k)))
  | commute (i j a) : Axiom (.imp (.all i (.all j a)) (.all j (.all i a)))
  | propagate (i a b) : Axiom
      (.imp (.all i (.imp a (.all i a))) (.imp (.imp b (.all i b))
        (.imp (.imp a b) (.all i (.imp a b)))))

/-- No free occurrence of i. In particular this covers S₂'s stronger
proviso of no occurrence at all, including bound occurrences. -/
def Fresh (i : ℕ) : Form → Prop
  | .bot => True
  | .eq j k | .mem j k => j ≠ i ∧ k ≠ i
  | .imp a b => Fresh i a ∧ Fresh i b
  | .all j a => j = i ∨ Fresh i a

/-- Direct presentation of the nine schemes in §§3.3.1–2 with the
weaker proviso on axiom 5. The two rules are in Infer. -/
inductive S2 : Form → Prop where
  | one (a b) : S2 (.imp a (.imp b a))
  | two (a b c) : S2 (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | three (a b) : S2 (.imp (.imp (.imp a .bot) (.imp b .bot)) (.imp b a))
  | four (i a b) : S2 (.imp (.all i (.imp (.all i a) b)) (.imp (.all i a) (.all i b)))
  | five (i a) (h : Fresh i a) : S2 (.imp a (.all i a))
  | six (i j a) : S2 (.imp (.all i (.imp (.eq i j) (.all i a))) a)
  | seven (i j k) : S2 (.imp (.eq i j) (.imp (.eq i k) (.eq j k)))
  | eight (i j k) : S2 (.imp (.eq i j) (.imp (.mem i k) (.mem j k)))
  | nine (i j k) : S2 (.imp (.eq i j) (.imp (.mem k i) (.mem k j)))

variable {A : Form → Prop} {a b c : Form}
private abbrev Thm (A : Form → Prop) := Proof (Extend A) Infer

private theorem mp (p : Thm A (.imp a b)) (q : Thm A a) : Thm A b :=
  .apply q p (.mp _ _)

private theorem gen (i : ℕ) (p : Thm A a) : Thm A (.all i a) :=
  .apply p p (.gen _ _)

private theorem chain (p : Thm A (.imp a b)) (q : Thm A (.imp b c)) :
    Thm A (.imp a c) :=
  mp (mp (.given (.s _ _ _)) (mp (.given (.k _ _)) q)) p

private theorem ident (a : Form) : Thm A (.imp a a) :=
  mp (mp (.given (.s a (.imp a a) a)) (.given (.k _ _))) (.given (.k _ _))

/-- Recover the general freshness axiom by induction on the formula. -/
theorem independence (h : ∀ f, Axiom f → A f) (i : ℕ) (p : Fresh i a) :
    Proof (Extend A) Infer (.imp a (.all i a)) := by
  have ax (f : Form) (hf : Axiom f) : Thm A f := .given (.base (h f hf))
  induction a with
  | bot => exact ax _ (.bot i)
  | eq j k => exact ax _ (.freshEq i j k p.1 p.2)
  | mem j k => exact ax _ (.freshMem i j k p.1 p.2)
  | imp a b ha hb => exact mp (mp (ax _ (.propagate i a b)) (gen i (ha p.1))) (hb p.2)
  | all j a ha =>
    rcases p with rfl|fresh
    · exact mp (ax _ (.quantified j a (.all j a))) (gen j (ident (.all j a)))
    exact chain (mp (.given (.distribute j a (.all i a))) (gen j (ha fresh)))
      (ax _ (.commute j i a))

theorem contains_S2 (h : ∀ f, Axiom f → A f) (p : S2 a) : Proof (Extend A) Infer a := by
  cases p with
  | one => exact .given (.k _ _)
  | two => exact .given (.s _ _ _)
  | three => exact .given (.base (h _ (.contra _ _)))
  | four => exact .given (.base (h _ (.quantified _ _ _)))
  | five i _ hf => exact independence h i hf
  | six => exact .given (.base (h _ (.existsEq _ _ _)))
  | seven => exact .given (.base (h _ (.eq _ _ _)))
  | eight => exact .given (.base (h _ (.left _ _ _)))
  | nine => exact .given (.base (h _ (.right _ _ _)))

/-- Every proof using the displayed Tarski basis and the same extra
axioms is also a proof in the system used for the numerical test. -/
theorem of_S2 (p : Proof (fun f => S2 f ∨ A f) Infer a) :
    Proof (Extend (fun f => Axiom f ∨ A f)) Infer a := by
  induction p with
  | given hf =>
    rcases hf with h|h
    · exact contains_S2 (fun _ hx => .inl hx) h
    exact .given (.base (.inr h))
  | apply _ _ step ih jh => exact .apply ih jh step

end Replay.Refutation.Hilbert.Fol
