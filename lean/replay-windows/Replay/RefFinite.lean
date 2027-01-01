module
public import Replay.RefSemantics

@[expose] public section

/-! Arithmetic recognition for finite lists of first-order axioms.
Numerals are built from their bits since nested pairing can give
even a short axiom a very large code. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family

/-- One copy of the shorter numeral occurs under multiplication by two. -/
def binary (n : ℕ) : ArTerm :=
  if n < 2 then
    if n = 0 then .zero else .succ .zero
  else
    let twice := ArTerm.mul (.succ (.succ .zero)) (binary (n / 2))
    if n % 2 = 0 then twice else .succ twice
termination_by n
decreasing_by omega

def nodes : ArTerm → ℕ
  | .var _ | .zero => 1
  | .succ t => nodes t + 1
  | .add t u | .mul t u => nodes t + nodes u + 1

theorem binary_nodes (n : ℕ) : nodes (binary n) ≤ 5 * n.log2 + 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binary,Nat.log2_def]
    split
    · split <;> simp only [nodes] <;> omega
    · have h := ih (n/2) (by omega)
      simp only [ite_eq_left (show 2 ≤ n by omega)]
      split <;> simp only [nodes] <;> omega

theorem binary_eval (n : ℕ) (xs : List ℕ) : (binary n).eval natOps xs = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binary]
    split
    · split <;> simp only [ArTerm.eval,natOps] <;> omega
    · have h := ih (n/2) (by omega)
      split
      · change 2 * (binary (n/2)).eval natOps xs = n
        omega
      · change 2 * (binary (n/2)).eval natOps xs + 1 = n
        omega

theorem binary_closed {X : Type} (o : Operations X) (n : ℕ) (xs : List X) :
    (binary n).eval o xs = (binary n).eval o [] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binary]
    split
    · split <;> rfl
    · have h := ih (n/2) (by omega)
      split <;> simp only [ArTerm.eval,h]

def listed : List Form → ArForm
  | [] => .neg (.eq .zero .zero)
  | f :: fs => disj (.eq (.var 0) (binary f.code)) (listed fs)

theorem listed_sat (fs : List Form) {X : Type} [LinearOrder X] (o : Operations X) (z : X) :
    (listed fs).sat o [z] ↔ ∃ f ∈ fs, z = (binary f.code).eval o [] := by
  induction fs with
  | nil => simp [listed,ArForm.sat]
  | cons f fs ih =>
    rw [listed,disj_sat,ih,ArForm.sat,ArTerm.eval,List.getD_cons_zero,binary_closed]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

/-- In a nonstandard extension a finite list cannot gain extra
axiom codes. This uses the interpretation of closed terms only. -/
theorem listed_initial (fs : List Form) {X : Type} [LinearOrder X] {o : Operations X}
    (e : InitialMap natOps o) (z : X) :
    (listed fs).sat o [z] ↔ ∃ f ∈ fs, z = e.embed f.code := by
  rw [listed_sat]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  have h := e.terms (binary f.code) []
  rw [binary_eval,List.map_nil] at h
  rw [h]

theorem listed_recognizes (fs : List Form) :
    Recognizes (listed fs) (fun f => f ∈ fs) := by
  intro z
  rw [listed_sat]
  exact exists_congr fun f => by rw [binary_eval,eq_comm,And.comm]

/-- Attach a finite list of extra axioms to a previously checked
arithmetic test for a collection of schemes. -/
theorem with_list {ax : ArForm} {A : Form → Prop} (h : Recognizes ax A) (fs : List Form) :
    Recognizes (disj ax (listed fs)) (fun f => A f ∨ f ∈ fs) := by
  intro z
  rw [disj_sat,h z,listed_recognizes fs z]
  simp only [and_or_left,exists_or]

/-- The language has implication and falsity as primitive connectives. -/
def Form.andF (p q : Form) : Form := .imp (.imp p (.imp q .bot)) .bot

def Form.iffF (p q : Form) : Form := (.imp p q : Form).andF (.imp q p)

/-- The variables at slots 0, 1 and 2 are x, y and z. -/
def extensionality : Form :=
  .all 0 (.all 1 (.imp (.all 2 ((Form.mem 2 0).iffF (.mem 2 1))) (.eq 0 1)))

variable {D : Type} (R : D → D → Prop)

theorem andF_eval (s : ℕ → D) (p q : Form) :
    (p.andF q).eval R s ↔ p.eval R s ∧ q.eval R s := by
  simp only [Form.andF,Form.eval]
  tauto

theorem iffF_eval (s : ℕ → D) (p q : Form) :
    (p.iffF q).eval R s ↔ (p.eval R s ↔ q.eval R s) := by
  simp only [Form.iffF,andF_eval,Form.eval,iff_iff_implies_and_implies]

theorem extensionality_eval (s : ℕ → D) :
    extensionality.eval R s ↔ ∀ x y, (∀ z, R z x ↔ R z y) → x = y := by
  simp [extensionality,Form.eval,iffF_eval,assign]

theorem models_extensionality :
    Models R (fun f => f ∈ [extensionality]) ↔
      ∀ x y, (∀ z, R z x ↔ R z y) → x = y := by
  constructor
  · intro h x y
    exact (extensionality_eval R (fun _ => x)).mp (h _ List.mem_cons_self _) x y
  intro h f hf s
  obtain rfl := List.mem_singleton.mp hf
  exact (extensionality_eval R s).mpr h

/-- The single listed axiom has a standard witness in any countable
nonempty extensional structure. No internal proof in T is assumed. -/
theorem extensionality_witness [Countable D] [Nonempty D]
    (h : ∀ x y, (∀ z, R z x ↔ R z y) → x = y) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    Host.standard.ambient.eval (witness (listed [extensionality])) ns ss :=
  witness_of_model (listed_recognizes _) ((models_extensionality R).mpr h) ns ss

end Replay.Refutation.Hilbert
