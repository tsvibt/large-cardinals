module
public import Replay.Syntax

@[expose] public section

/-! Finite lists of parameter names suffice for induction with arbitrary
valuations. The bound on a formula's free indices is computed from its
syntax, independently of the interpretation. -/
set_option autoImplicit false
namespace Replay.Host.Arith
variable {P X : Type}

def Tm.arity : Tm P → ℕ
  | .var i => i+1
  | .param _ | .zero => 0
  | .next a | .power a => a.arity
  | .add a b | .mul a b | .key a b | .dec a b => max a.arity b.arity

def Fm.arity : Fm P → ℕ
  | .lt a b | .eq a b | .bit _ a b => max a.arity b.arity
  | .same w v i j => max (max w.arity v.arity) (max i.arity j.arity)
  | .neg p => p.arity
  | .conj p q | .imp p q => max p.arity q.arity
  | .all p | .ex p => p.arity - 1

def Agree (n : ℕ) (ρ σ : ℕ → X) : Prop := ∀ i < n, ρ i = σ i

variable {n m : ℕ} {ρ σ : ℕ → X}

theorem Agree.left (h : Agree (max n m) ρ σ) : Agree n ρ σ :=
  fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))

theorem Agree.right (h : Agree (max n m) ρ σ) : Agree m ρ σ :=
  fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))

theorem Agree.bind (h : Agree (n-1) ρ σ) (x : X) : Agree n (push x ρ) (push x σ) := by
  rintro (_ | i) hi
  · rfl
  · exact h i (by omega)

variable [LinearOrder X] {R : Probe X} (B : Binary R)

theorem Tm.eval_of_agree (c : P → X) (t : Tm P) (h : Agree t.arity ρ σ) :
    t.eval B c ρ = t.eval B c σ := by
  induction t with
  | var i => exact h i (Nat.lt_succ_self _)
  | param | zero => rfl
  | next a ih | power a ih => simp only [eval, ih h]
  | add a b ih jh | mul a b ih jh | key a b ih jh | dec a b ih jh =>
    rw [arity] at h
    simp only [eval, ih h.left, jh h.right]

theorem Fm.eval_of_agree (c : P → X) (p : Fm P) (h : Agree p.arity ρ σ) :
    p.eval B c ρ ↔ p.eval B c σ := by
  induction p generalizing ρ σ with
  | lt a b | eq a b | bit _ a b =>
    rw [arity] at h
    simp only [eval, Tm.eval_of_agree B c a h.left, Tm.eval_of_agree B c b h.right]
  | same w v i j =>
    rw [arity] at h
    simp only [eval, Tm.eval_of_agree B c w h.left.left, Tm.eval_of_agree B c v h.left.right,
      Tm.eval_of_agree B c i h.right.left, Tm.eval_of_agree B c j h.right.right]
  | neg p ih => exact not_congr (ih h)
  | conj p q ih jh =>
    rw [arity] at h
    exact and_congr (ih h.left) (jh h.right)
  | imp p q ih jh =>
    rw [arity] at h
    exact imp_congr (ih h.left) (jh h.right)
  | all p ih =>
    rw [arity] at h
    exact forall_congr' fun x => ih (h.bind x)
  | ex p ih =>
    rw [arity] at h
    exact exists_congr fun x => ih (h.bind x)

def Scheme (B : Binary R) : Prop :=
  ∀ (p : Fm Empty) (ρ : ℕ → X),
    Fm.eval B Empty.elim (push R.ops.base ρ) p →
    (∀ x, Fm.eval B Empty.elim (push x ρ) p →
      Fm.eval B Empty.elim (push (R.ops.next x) ρ) p) →
    ∀ x, Fm.eval B Empty.elim (push x ρ) p

theorem scheme_of_lists {G : Type} (B : Binary R) (f : G → X) (onto : Function.Surjective f)
    (h : ∀ (p : Fm Empty) (xs : List G), let ρ := fun i => (xs.map f).getD i R.ops.base
      Fm.eval B Empty.elim (push R.ops.base ρ) p →
      (∀ x, Fm.eval B Empty.elim (push x ρ) p →
        Fm.eval B Empty.elim (push (R.ops.next x) ρ) p) →
      ∀ x, Fm.eval B Empty.elim (push x ρ) p) : Scheme B := by
  intro p ρ hz hs
  let xs := List.ofFn (fun i : Fin (p.arity-1) => (onto (ρ i.val)).choose)
  let σ := fun i => (xs.map f).getD i R.ops.base
  have ha : Agree (p.arity-1) ρ σ := by
    intro i hi
    have hx : i < xs.length := by simpa [xs] using hi
    simp only [σ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx,
      Option.map_some, Option.getD_some, xs, List.getElem_ofFn]
    exact (onto (ρ i)).choose_spec.symm
  have he (x : X) := Fm.eval_of_agree B Empty.elim p (ha.bind x)
  intro x
  exact (he x).mpr (h p xs ((he _).mp hz)
    (fun y hy => (he _).mp (hs y ((he _).mpr hy))) x)

end Replay.Host.Arith
