module
public import Replay.PAExpansion

@[expose] public section

/-! Elimination of binary arithmetic preserves syntactic closedness.
Each term graph uses one extra free slot for its result. The binders
for intermediate values discharge all slots introduced by translation. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

theorem arity_up (t : Tm Empty) : t.up.arity ≤ t.arity + 1 := by
  induction t <;> simp only [Tm.up,Tm.arity] <;> omega

private theorem arity_subTm {d : ℕ} {σ : ℕ → Tm Empty}
    (h : ∀ i, (σ i).arity ≤ i+1+d) (t : Tm Empty) :
    (subTm σ t).arity ≤ t.arity + d := by
  induction t with
  | var i => exact h i
  | _ => simp only [subTm,Tm.arity]; omega

private theorem arity_under {d : ℕ} {σ : ℕ → Tm Empty}
    (h : ∀ i, (σ i).arity ≤ i+1+d) : ∀ i, (under σ i).arity ≤ i+1+d := by
  rintro (_ | i)
  · exact Nat.le_add_right _ _
  · have := arity_up (σ i)
    have := h i
    rw [under]
    omega

private theorem arity_sub {d : ℕ} {σ : ℕ → Tm Empty}
    (h : ∀ i, (σ i).arity ≤ i+1+d) (p : Fm Empty) :
    (sub σ p).arity ≤ p.arity + d := by
  induction p generalizing σ with
  | lt a b | eq a b | bit _ a b =>
    have := arity_subTm h a
    have := arity_subTm h b
    simp only [sub,Fm.arity]
    omega
  | same w v i j =>
    have := arity_subTm h w
    have := arity_subTm h v
    have := arity_subTm h i
    have := arity_subTm h j
    simp only [sub,Fm.arity]
    omega
  | neg _ ih => exact ih h
  | conj _ _ ih jh | imp _ _ ih jh =>
    have := ih h
    have := jh h
    simp only [sub,Fm.arity]
    omega
  | all _ ih | ex _ ih =>
    have := ih (arity_under h)
    simp only [sub,Fm.arity]
    omega

private theorem arity_bind (d : ℕ) {p k : Fm Empty} {n : ℕ}
    (hp : p.arity ≤ n+1) (hk : k.arity ≤ n+d+1) :
    (Graphs.bind d p k).arity ≤ n+d := by
  let σ (i : ℕ) := Tm.var (P := Empty) (push 0 (fun j => j+d+1) i)
  have h : ∀ i, (σ i).arity ≤ i+1+d := by
    rintro (_ | i) <;> simp only [σ,push,Tm.arity] <;> omega
  change max (sub σ p).arity k.arity - 1 ≤ n+d
  have := arity_sub h p
  omega

private theorem arity_bind₂ (d : ℕ) {p q k : Fm Empty} {n m : ℕ}
    (hp : p.arity ≤ n+1) (hq : q.arity ≤ m+1) (hk : k.arity ≤ d+2) :
    (Graphs.bind₂ d p q k).arity ≤ max n m+d := by
  apply arity_bind d (n := max n m) (by omega)
  rw [Nat.add_assoc]
  exact arity_bind (d+1) (by omega) (by omega)

private theorem power_slots : definitions.power.arity ≤ 2 := le_rfl
private theorem key_slots : definitions.key.arity ≤ 3 := le_rfl
private theorem dec_slots : definitions.dec.arity ≤ 3 := le_rfl
private theorem bit_slots : definitions.bit.arity ≤ 2 := le_rfl

private theorem arity_value (t : Tm Empty) :
    (definitions.value t).arity ≤ t.arity + 1 := by
  induction t with
  | var i => exact max_le (Nat.le_add_left 1 (i+1)) le_rfl
  | param e => exact e.elim
  | zero => exact le_rfl
  | next _ ih => exact arity_bind 1 ih (Nat.le_add_left 2 _)
  | power _ ih => exact arity_bind 1 ih (power_slots.trans (Nat.le_add_left 2 _))
  | add _ _ ih jh | mul _ _ ih jh => exact arity_bind₂ 1 ih jh le_rfl
  | key _ _ ih jh => exact arity_bind₂ 1 ih jh key_slots
  | dec _ _ ih jh => exact arity_bind₂ 1 ih jh dec_slots

private theorem arity_digit (w i : Tm Empty) :
    (definitions.digit w i).arity ≤ max w.arity i.arity :=
  arity_bind₂ 0 (arity_value w) (arity_value i) bit_slots

/-- The original arity still bounds free indices after translation to PA. -/
theorem arity_translate (p : Fm Empty) : (translate p).arity ≤ p.arity := by
  unfold translate
  induction p with
  | lt t u | eq t u => exact arity_bind₂ 0 (arity_value t) (arity_value u) le_rfl
  | bit b w i => cases b <;> exact arity_digit w i
  | same w v i j =>
    have hw := arity_digit w i
    have hv := arity_digit v j
    simp only [Graphs.translate,Axioms.both,Fm.arity]
    omega
  | neg _ ih => exact ih
  | conj _ _ ih jh | imp _ _ ih jh => exact max_le_max ih jh
  | all _ ih | ex _ ih => exact Nat.sub_le_sub_right ih _

end Replay.Host.PA
