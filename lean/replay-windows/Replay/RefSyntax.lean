module
public import Replay.RefStandard
public import Replay.RefRule

@[expose] public section

/-! Hilbert proof lines in the first-order language of set theory.
Variables are natural numbers. The code of falsity is one, and zero
is left available for the empty premise in the numerical proof system. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family

inductive Form where
  | bot
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | imp (a b : Form)
  | all (i : ℕ) (a : Form)

namespace Form

def code : Form → ℕ
  | .bot => 1
  | .eq i j => pack natOps (pack natOps i j) 1
  | .mem i j => pack natOps (pack natOps i j) 2
  | .imp a b => pack natOps (pack natOps a.code b.code) 3
  | .all i a => pack natOps (pack natOps i a.code) 4

private theorem pack_lt {x y u v : ℕ} (h : x+y < u+v) :
    pack natOps x y < pack natOps u v := by
  change (x+y+1)*(x+y+1)+x < (u+v+1)*(u+v+1)+u
  have lo := Nat.mul_le_mul (show x+y+1 ≤ u+v+1 by omega) (show x+y+1 ≤ u+v from h)
  rw [Nat.mul_succ (u+v+1)]
  omega

theorem pack_eq {x y u v : ℕ} :
    pack natOps x y = pack natOps u v ↔ x = u ∧ y = v := by
  constructor
  · intro he
    have e : x+y = u+v := le_antisymm
      (le_of_not_gt fun lt => (pack_lt lt).ne he.symm)
      (le_of_not_gt fun lt => (pack_lt lt).ne he)
    change (x+y+1)*(x+y+1)+x = (u+v+1)*(u+v+1)+u at he
    rw [e] at he
    omega
  rintro ⟨rfl,rfl⟩
  rfl

private theorem lt_pack (x y : ℕ) : x < pack natOps x y := by
  change x < (x+y+1)*(x+y+1)+x
  rw [Nat.mul_succ]
  omega

theorem big (x y t : ℕ) : 1 < pack natOps (pack natOps x y) t :=
  lt_of_le_of_lt ((Nat.succ_le_of_lt (lt_pack x y)).trans' (Nat.succ_le_succ (Nat.zero_le x)))
    (lt_pack _ _)

theorem nonzero (p : Form) : p.code ≠ 0 := by
  cases p with
  | bot => decide
  | _ => exact (lt_trans (Nat.zero_lt_one) (big _ _ _)).ne'

private theorem packed_ne {x y t : ℕ} : pack natOps (pack natOps x y) t ≠ 1 :=
  (big x y t).ne'

private theorem one_ne {x y t : ℕ} : 1 ≠ pack natOps (pack natOps x y) t :=
  (big x y t).ne

theorem injective : Function.Injective code := by
  intro p q h
  induction p generalizing q <;> cases q <;>
    simp [code,packed_ne,one_ne,pack_eq] at h ⊢ <;> grind

theorem read_imp {b : Form} {x y : ℕ}
    (h : b.code = pack natOps (pack natOps x y) 3) :
    ∃ u v : Form, b = .imp u v ∧ u.code = x ∧ v.code = y := by
  cases b <;> simp [code,one_ne,pack_eq] at h
  exact ⟨_,_,rfl,h⟩

theorem gen_bound (i : ℕ) (u : Form) : i ≤ (Form.all i u).code :=
  (pack_bounds i u.code).1.trans (pack_bounds _ 4).1

end Form

inductive Infer : Form → Form → Form → Prop where
  | mp (u v : Form) : Infer u (.imp u v) v
  | gen (i : ℕ) (u : Form) : Infer u u (.all i u)

variable {ax : ArForm} {A : Form → Prop}

/-- Checking one axiom code suffices for the entire Hilbert calculus.
Modus ponens can decode the conclusion from the implication premise.
Generalization needs only the variable bound in the new formula. -/
def coding (h : ∀ x : ℕ, ax.sat natOps [x] ↔ ∃ f : Form, f.code = x ∧ A f) :
    Coding A Infer (rule (localRule ax) natOps) where
  code := Form.code
  nonzero := Form.nonzero
  unique := Form.injective
  start f hf := (rule_iff natOps ax _ _ _).mpr (.inl ⟨rfl,rfl,(h _).mpr ⟨f,rfl,hf⟩⟩)
  rule a b c p := by
    apply (rule_iff natOps ax _ _ _).mpr
    cases p with
    | mp => exact .inr (.inl ⟨Form.nonzero _,Form.nonzero _,rfl⟩)
    | gen i => exact .inr (.inr ⟨Form.nonzero _,rfl,i,Form.gen_bound i _,rfl⟩)
  read i j k hi hj hr := by
    rcases (rule_iff natOps ax _ _ _).mp hr with
      ⟨_,_,hax⟩ | ⟨_,_,he⟩ | ⟨hne,hj',l,_,hk⟩
    · exact .inr (.inl ((h k).mp hax))
    · have ne : j ≠ 0 := by rw [he]; exact ((Nat.zero_lt_one).trans (Form.big i k 3)).ne'
      obtain ⟨f,hf⟩ := hj.resolve_left ne
      obtain ⟨a,b,rfl,ea,eb⟩ := Form.read_imp (x := i) (y := k) (hf.trans he)
      exact .inr (.inr ⟨a,_,b,ea,hf,eb,.mp a b⟩)
    obtain ⟨a,ha⟩ := hi.resolve_left hne
    rw [← ha] at hk
    exact .inr (.inr ⟨a,a,.all l a,ha,ha.trans hj'.symm,hk.symm,.gen l a⟩)

theorem coding_bot (h : ∀ x : ℕ, ax.sat natOps [x] ↔ ∃ f : Form, f.code = x ∧ A f) :
    (coding h).code Form.bot = 1 := rfl

end Replay.Refutation.Hilbert
