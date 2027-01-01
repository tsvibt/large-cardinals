module
public import Replay.PAConservative
public import Replay.NatHost

@[expose] public section

/-! Standard finite proof tapes. The modulus changes from line to line
but both tape parameters are fixed for the entire proof. -/
set_option autoImplicit false
namespace Replay.Refutation
open Host Product.Family

def Cell (s m i x : ℕ) : Prop :=
  ∃ q, s = q * (1 + (i+1)*m) + x ∧ x < 1 + (i+1)*m

theorem quotient_le {s m i x q : ℕ} (e : s = q * (1 + (i+1)*m) + x) : q ≤ s := by
  rw [e,Nat.mul_add,Nat.mul_one]
  omega

theorem Cell.le {s m i x : ℕ} (h : Cell s m i x) : x ≤ s := by
  obtain ⟨q,e,_⟩ := h
  rw [e]
  exact Nat.le_add_left ..

theorem Cell.mod_eq {s m i x : ℕ} (h : Cell s m i x) :
    s % (1 + (i+1)*m) = x := by
  obtain ⟨q,e,l⟩ := h
  rw [e,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]

theorem cell_total (s m i : ℕ) : Cell s m i (s % (1 + (i+1)*m)) := by
  let d := 1 + (i+1)*m
  refine ⟨s/d,?_,Nat.mod_lt s (Nat.lt_add_right _ (Nat.zero_lt_succ 0))⟩
  rw [Nat.mul_comm]
  exact (Nat.div_add_mod s d).symm

theorem cell_iff_mod {s m i x : ℕ} : Cell s m i x ↔ s % (1 + (i+1)*m) = x := by
  refine ⟨Cell.mod_eq,?_⟩
  rintro rfl
  exact cell_total _ _ _

theorem cell_unique {s m i x y : ℕ} (hx : Cell s m i x) (hy : Cell s m i y) : x = y :=
  hx.mod_eq.symm.trans hy.mod_eq

private def remainder {X : Type} [LinearOrder X] (o : Operations X) (s m i x : X) : Prop :=
  let d := o.next (o.times (o.next i) m)
  x < d ∧ ∃ q, s = o.plus (o.times q d) x

private theorem cell_entry {s m i x : ℕ} : Cell s m i x ↔ remainder standard.ops s m i x := by
  change Cell s m i x ↔ x < (i+1)*m+1 ∧ ∃ q, s = q*((i+1)*m+1) + x
  rw [Cell,Nat.add_comm 1]
  exact ⟨fun ⟨q,e,h⟩ => ⟨h,q,e⟩,fun ⟨h,q,e⟩ => ⟨q,e,h⟩⟩

/-- Reuse the arithmetic extension theorem for one additional line.
The new code can change both tape parameters. -/
theorem cell_extend (s m n z : ℕ) :
    ∃ t b, Cell t b n z ∧ ∀ i, i < n → ∀ x, Cell s m i x → Cell t b i x := by
  obtain ⟨h,ind⟩ := PA.reduct standardLaws (standardScheme standardBinary rfl rfl)
  obtain ⟨ring,ordered,disc,ho⟩ := PA.semiring h ind
  simp only [cell_entry,ho]
  exact PA.beta_extend (ind.induction ho) s m n z

theorem tape (xs : List ℕ) : ∃ s m : ℕ, ∀ i : ℕ, ∀ h : i < xs.length, Cell s m i xs[i] := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨0,0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | append_singleton xs z ih =>
    obtain ⟨s,m,old⟩ := ih
    obtain ⟨t,b,last,keep⟩ := cell_extend s m xs.length z
    refine ⟨t,b,?_⟩
    intro i hi
    by_cases h : i < xs.length
    · rw [List.getElem_append_left h]
      exact keep i h _ (old i h)
    have e : i = xs.length := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hi
      omega
    subst i
    simpa only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using last

end Replay.Refutation
