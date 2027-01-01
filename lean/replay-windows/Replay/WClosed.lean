module
public import Replay.WWoodin
public import Replay.FolEquivalence

@[expose] public section

/-! Syntactic closedness of the large-cardinal sentence and the
eight fixed axioms. The scheme instances may have free parameters. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert

/-- The first n names are in scope. These formula builders use the
next unused name for each binder, so an integer suffices as context. -/
def Form.inScope (n : ℕ) : Form → Bool
  | .bot => true
  | .eq i j | .mem i j => decide (i < n) && decide (j < n)
  | .imp a b => a.inScope n && b.inScope n
  | .all i a => (i == n) && a.inScope (n+1)

theorem Form.fresh_of_inScope {a : Form} {n i : ℕ}
    (h : a.inScope n = true) (hi : n ≤ i) : Fol.Fresh i a := by
  induction a generalizing n with
  | bot => trivial
  | eq j k | mem j k =>
    simp only [Form.inScope,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨(lt_of_lt_of_le h.1 hi).ne,(lt_of_lt_of_le h.2 hi).ne⟩
  | imp a b ha hb =>
    rw [Form.inScope,Bool.and_eq_true] at h
    exact ⟨ha h.1 hi,hb h.2 hi⟩
  | all j a ha =>
    simp only [Form.inScope,Bool.and_eq_true,beq_iff_eq] at h
    rcases hi.eq_or_lt with e|e
    · exact .inl (h.1.trans e)
    exact .inr (ha h.2 e)

theorem W.sentence_scope : W.sentence.inScope 0 = true := by decide +kernel

theorem W.sentence_closed (i : ℕ) : Fol.Fresh i W.sentence :=
  Form.fresh_of_inScope W.sentence_scope (Nat.zero_le _)

theorem Sets.fixed_scope : (Sets.fixed.all (Form.inScope 0)) = true := by decide +kernel

theorem Sets.fixed_closed (f : Form) (hf : f ∈ Sets.fixed) (i : ℕ) : Fol.Fresh i f :=
  Form.fresh_of_inScope (List.all_eq_true.mp Sets.fixed_scope f hf) (Nat.zero_le _)

theorem W.fixed_closed (f : Form) (hf : f ∈ Sets.fixed ++ [W.sentence]) (i : ℕ) :
    Fol.Fresh i f := by
  rcases List.mem_append.mp hf with h|h
  · exact Sets.fixed_closed f h i
  obtain rfl := List.mem_singleton.mp h
  exact W.sentence_closed i

end Replay.Refutation.Hilbert
