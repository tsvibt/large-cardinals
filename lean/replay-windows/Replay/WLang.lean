module
public import Replay.RefZermelo

@[expose] public section

/-! First-order formula builders indexed by the first unused variable name.
A binder spends one name locally. The hypotheses on the evaluation lemmas
for compound predicates say that the parameters are below this index. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

abbrev Pred := ℕ → Form

def mem (i j : ℕ) : Pred := fun _ => .mem i j
def eqv (i j : ℕ) : Pred := fun _ => .eq i j
def conj (p q : Pred) : Pred := fun n => (p n).andF (q n)
def disj (p q : Pred) : Pred := fun n => Sets.orF (p n) (q n)
def imp (p q : Pred) : Pred := fun n => .imp (p n) (q n)
def iffP (p q : Pred) : Pred := fun n => (p n).iffF (q n)
def neg (p : Pred) : Pred := fun n => Sets.negF (p n)
def allP (p : ℕ → Pred) : Pred := fun n => .all n (p n (n+1))
def exP (p : ℕ → Pred) : Pred := fun n => Sets.ex n (p n (n+1))

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

theorem assign_same (i : ℕ) (x : D) : assign s i x i = x := by simp [assign]
theorem assign_lt {i j : ℕ} (x : D) (h : j < i) : assign s i x j = s j := by
  simp [assign,h.ne]
theorem mem_eval (i j n : ℕ) : (mem i j n).eval R s ↔ R (s i) (s j) := Iff.rfl
theorem eqv_eval (i j n : ℕ) : (eqv i j n).eval R s ↔ s i = s j := Iff.rfl
theorem conj_eval (p q : Pred) (n : ℕ) :
    (conj p q n).eval R s ↔ (p n).eval R s ∧ (q n).eval R s :=
  andF_eval R s _ _
theorem disj_eval (p q : Pred) (n : ℕ) :
    (disj p q n).eval R s ↔ (p n).eval R s ∨ (q n).eval R s :=
  Sets.orF_eval R s _ _
theorem imp_eval (p q : Pred) (n : ℕ) :
    (imp p q n).eval R s ↔ ((p n).eval R s → (q n).eval R s) := Iff.rfl
theorem iffP_eval (p q : Pred) (n : ℕ) :
    (iffP p q n).eval R s ↔ ((p n).eval R s ↔ (q n).eval R s) :=
  iffF_eval R s _ _
theorem neg_eval (p : Pred) (n : ℕ) : (neg p n).eval R s ↔ ¬ (p n).eval R s := Iff.rfl
theorem allP_eval (p : ℕ → Pred) (n : ℕ) :
    (allP p n).eval R s ↔ ∀ x, (p n (n+1)).eval R (assign s n x) := Iff.rfl
theorem exP_eval (p : ℕ → Pred) (n : ℕ) :
    (exP p n).eval R s ↔ ∃ x, (p n (n+1)).eval R (assign s n x) :=
  Sets.ex_eval R s _ _

end Replay.Refutation.Hilbert.W
