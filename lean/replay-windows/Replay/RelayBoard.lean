module
public import Replay.RelayCore

@[expose] public section

/-! The first coordinate of a board address is a prefix of the feedback
word. Its second coordinate is exactly a table address. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Product.Family Natural
noncomputable section

private theorem pair : standard.Pairing :=
  standardBinary.pairing standardInduction standardLaws

def board (d n G : ℕ) : Board d n :=
  fun j s x y zs => G.testBit (standard.pair (prefixKey s) (address j x y zs))

/-- Join a bounded rectangle of bits of a family of table codes. -/
private theorem join (K A : ℕ) (f : ℕ → ℕ) :
    ∃ G : ℕ, ∀ k a, k ≤ K → a ≤ A →
      G.testBit (standard.pair k a) = (f k).testBit a := by
  let D (i : ℕ) := ∃ k a, k ≤ K ∧ a ≤ A ∧ standard.pair k a = i ∧ (f k).testBit a = true
  obtain ⟨G,_,hg⟩ := bitset (standard.pair K A + 1) D (by
    rintro _ ⟨_,_,hk,ha,rfl,_⟩
    exact Nat.lt_succ_of_le (pair.mono hk ha))
  refine ⟨G,fun k a hk ha => Bool.eq_iff_iff.mpr ((hg _).trans ?_)⟩
  refine ⟨?_,fun h => ⟨k,a,hk,ha,rfl,h⟩⟩
  rintro ⟨_,_,_,_,he,h⟩
  obtain ⟨rfl,rfl⟩ := pair.inj he
  exact h

theorem board_onto (d n : ℕ) : Function.Surjective (board d n) := by
  intro F
  let T (k : ℕ) : Table d n := fun j => F j (word (j.val+1) (k - 2^(j.val+1)))
  choose f hf using fun k => table_onto d n (T k)
  obtain ⟨G,hg⟩ := join (2^(n+1)) (Binary.ceiling standard n (d+2)) f
  refine ⟨G,?_⟩
  funext j s x y zs
  have hk : prefixKey s ≤ 2^(n+1) :=
    (prefix_bounds s).2.le.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ j.isLt))
  rw [board,hg _ _ hk (address_lt j x y zs).le]
  change table d n (f (prefixKey s)) j x y zs = _
  rw [hf]
  simp only [T,prefixKey,Nat.add_sub_cancel_left,word_value]

theorem word_zero (n : ℕ) : word n 0 = zero n :=
  funext fun i => Nat.zero_testBit i.val


private theorem right_le (k i : ℕ) : i ≤ standard.pair k i :=
  (Nat.le_add_left i k).trans ((Nat.le_mul_self (k+i)).trans (Nat.le_add_right _ k))

/-- The section is required at every numerical suffix, including those
outside the finite table. Its support is still bounded because the board
address is at least the table address. -/
theorem section_exists (N G u : ℕ) : ∃ p, sectionCode standardBinary N G u p := by
  let D (i : ℕ) := ∃ j Y, standard.pair j Y = i ∧
    standard.digit G (standard.pair (standardBinary.key u (standard.ops.next j)) i) = true
  have bound : ∀ i, D i → i < G := by
    rintro i ⟨j,_,_,h⟩
    apply lt_of_not_ge
    intro le
    have hg := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (le.trans (right_le (standardBinary.key u (standard.ops.next j)) i)))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hg).symm.trans h)
  obtain ⟨p,_,hp⟩ := bitset G D bound
  refine ⟨p,fun j _ Y => Bool.eq_iff_iff.mpr ((hp _).trans ?_)⟩
  refine ⟨?_,fun h => ⟨j,Y,rfl,h⟩⟩
  rintro ⟨l,_,he,h⟩
  rw [(pair.inj he).1] at h
  exact h

theorem section_eq {n G u p : ℕ} (d : ℕ) (hs : sectionCode standardBinary n G u p) :
    table d n p = sectionAt (board d n G) (word n u) := by
  funext j x y zs
  change p.testBit (address j x y zs) =
    G.testBit (standard.pair (prefixKey (word (j.val+1) u)) (address j x y zs))
  rw [prefix_word]
  exact hs j.val j.isLt (standard.pack (prefixKey x :: prefixKey y ::
    List.ofFn (fun i => prefixKey (zs i))))

end
end Replay.Host.Relay
