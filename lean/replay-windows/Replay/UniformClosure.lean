module
public import Replay.UniformLower

@[expose] public section

/-! All free number indices are bound in the PA implications and the
eventual-bound sentence. This is checked syntactically. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Logic Product.Family Arith
variable {ts : List (Tm Empty)} {n : ℕ}

private theorem terms (h : ∀ t ∈ ts, t.arity ≤ n) (t : ArTerm) :
    (arTerm ts t).arity ≤ n := by
  induction t with
  | var i =>
    by_cases he : i < ts.length
    · simpa only [arTerm,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,
        Option.getD_some] using h ts[i] (List.getElem_mem he)
    simp only [arTerm,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt he),
      Option.getD_none,Tm.arity,Nat.zero_le]
  | zero => exact Nat.zero_le _
  | succ _ ih => exact ih
  | add _ _ ih jh | mul _ _ ih jh => exact max_le ih jh

theorem matrix (h : ∀ t ∈ ts, t.arity ≤ n) (φ : ArForm) :
    (arForm ts φ).arity ≤ n := by
  induction φ generalizing ts n with
  | eq s t => exact max_le (terms h s) (terms h t)
  | le s t => exact max_le (terms h t) (terms h s)
  | neg _ ih => exact ih h
  | conj _ _ ih jh => exact max_le (ih h) (jh h)
  | bex t φ ih =>
    apply Nat.sub_le_iff_le_add.mpr
    refine max_le (max_le ((arity_up _).trans (Nat.add_le_add_right (terms h t) 1))
      (Nat.le_add_left 1 _)) (ih ?_)
    simp only [List.forall_mem_cons,List.forall_mem_map]
    exact ⟨Nat.le_add_left 1 _,fun t ht => (arity_up _).trans (Nat.add_le_add_right (h t ht) 1)⟩

theorem matrix_two (φ : ArForm) :
    (arForm [.var 0,.var 1] φ : Fm Empty).arity ≤ 2 :=
  matrix (by simp [Tm.arity]) φ

theorem total_closed (φ : ArForm) : (total φ).arity = 0 := by
  have := matrix_two φ
  simp only [total,Fm.arity]
  omega

theorem arity_tower (r : ℕ) (t : Tm Empty) : (towerTerm r t).arity = t.arity := by
  induction r with
  | zero => rfl
  | succ _ ih => exact ih

theorem arity_num (m : ℕ) : (num m).arity = 0 := by
  induction m with
  | zero => rfl
  | succ _ ih => exact ih

theorem bound_closed (r s m : ℕ) (φ : ArForm) :
    (translate (eventuallyAbove m (Arith.Uniform.bound r s φ))).arity = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (arity_translate _).trans
  have := matrix_two φ
  simp only [eventuallyAbove,above,Arith.Uniform.bound,Fm.arity,Arith.Uniform.test_arity,
    arity_num,arity_tower,Tm.arity]
  omega

/-- One closed ordinary arithmetic premise for the entire
proof-by-proof transfer. The premise is defined before choosing φ. -/
theorem single_sentence :
    ∃ p : Fm Empty, Pure p ∧ p.arity = 0 ∧
      (∀ ρ, Fm.raw standard standardBinary.key ρ p ↔ RW) ∧
      ∀ φ : ArForm, Two.Provable Theory φ.piTwo →
        (Fm.imp p (total φ)).arity = 0 ∧ Derivable (.imp p (total φ)) := by
  refine ⟨registrationAll,registrationAll_closed.1,registrationAll_closed.2,
    registrationAll_standard,fun φ hp => ⟨?_,uniform_lower φ hp⟩⟩
  rw [Fm.arity,registrationAll_closed.2,total_closed,max_self]

end Replay.Host.PA
