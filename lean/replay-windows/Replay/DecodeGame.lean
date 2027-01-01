module
public import Replay.NatHost
public import Replay.Certificate

@[expose] public section

/-! Standard numbers implement all the finite game inputs. Reading a
launched job up to the horizon gives exactly the original registration,
including truncation and zero padding of arbitrary continuation lists. -/
set_option autoImplicit false
namespace Replay.Host.Natural
open Product.Family
noncomputable section

theorem standard_num (m : ℕ) : Format.num standard m = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

def word (n w : ℕ) : Word n := fun i => w.testBit i.val

def policy (n a : ℕ) : Policy n :=
  ⟨a.testBit 0, fun _ x => a.testBit (prefixKey x)⟩

theorem policy_side (n a : ℕ) : (policy n a).side = standard.digit a standard.ops.base := rfl

variable {d n : ℕ}

def address (j : Fin n) (x y : Word (j.val+1)) (zs : Fin d → Word (j.val+1)) : ℕ :=
  standard.pack (j.val :: prefixKey x :: prefixKey y :: List.ofFn (fun i => prefixKey (zs i)))

def table (d n p : ℕ) : Table d n := fun j x y zs => p.testBit (address j x y zs)

theorem word_onto (n : ℕ) : Function.Surjective (word n) := by
  intro x
  obtain ⟨i, _, h⟩ := word_binary x
  exact ⟨i, h⟩

theorem word_value (x : Word n) : word n (Clock.value x) = x := by
  obtain ⟨i, hi, rfl⟩ := word_binary x
  rw [Clock.decode hi]
  rfl

theorem prefix_word (n w : ℕ) : prefixKey (word n w) = standardBinary.key w n := by
  have he : word n w = Clock.digits n (w % 2^n) := by
    funext i
    simp [word, Clock.digits, Nat.testBit_mod_two_pow, i.isLt]
  rw [he, prefixKey, Clock.decode (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  rfl

/-- Unlike a tape of game length n, the code may need to store addresses
well beyond n. Only the existence of a finite bound is used. -/
private theorem encode (N : ℕ) (D : ℕ → Prop) :
    ∃ a : ℕ, ∀ i < N, (a.testBit i = true ↔ D i) := by
  classical
  obtain ⟨a, ha⟩ := word_onto N (fun i => decide (D i.val))
  refine ⟨a, fun i hi => ?_⟩
  change word N a ⟨i, hi⟩ = true ↔ _
  rw [ha]
  simp

theorem policy_onto (n : ℕ) : Function.Surjective (policy n) := by
  rintro ⟨b, act⟩
  let D (i : ℕ) := if i = 0 then b = true else
    ∃ j : Fin n, ∃ x : Word (obs b j.val), prefixKey x = i ∧ act j x = true
  obtain ⟨a, ha⟩ := encode (2^(n+1)) D
  have hz : a.testBit 0 = b := Bool.eq_iff_iff.mpr (by
    simpa [D] using ha 0 (Nat.pow_pos (by decide)))
  refine ⟨a, ?_⟩
  rw [policy, hz]
  apply congrArg (Policy.mk b)
  funext j x
  have hpos : prefixKey x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) (prefix_bounds x).1)
  have hlt : prefixKey x < 2^(n+1) := lt_of_lt_of_le (prefix_bounds x).2
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (obs_le b j)))
  apply Bool.eq_iff_iff.mpr
  rw [ha _ hlt]
  simp only [D, ite_eq_right hpos]
  constructor
  · rintro ⟨k, y, h, hy⟩
    have hk : k = j := by
      have e := prefix_length h
      apply Fin.ext
      unfold obs at e
      split at e <;> omega
    subst k
    rwa [prefix_injective h] at hy
  · exact fun h => ⟨j, x, rfl, h⟩

theorem address_word (j : Fin n) (x y : ℕ) (zs : Fin d → ℕ) :
    address j (word (j.val+1) x) (word (j.val+1) y) (fun i => word (j.val+1) (zs i)) =
      standardBinary.index j.val (x :: y :: List.ofFn zs) := by
  simp only [address, Binary.index, List.map_cons, List.map_ofFn, Function.comp_def, prefix_word]
  rfl

theorem address_lt (j : Fin n) (x y : Word (j.val+1)) (zs : Fin d → Word (j.val+1)) :
    address j x y zs < Binary.ceiling standard n (d+2) := by
  have h := standardBinary.index_lt standardLaws
    (standardBinary.pairing standardInduction standardLaws) j.isLt
    (Clock.value x :: Clock.value y :: List.ofFn (fun i => Clock.value (zs i)))
  simpa only [← address_word, word_value, List.length_cons, List.length_ofFn] using h

theorem table_onto (d n : ℕ) : Function.Surjective (table d n) := by
  intro T
  let D (i : ℕ) := ∃ j : Fin n, ∃ x y : Word (j.val+1), ∃ zs : Fin d → Word (j.val+1),
    address j x y zs = i ∧ T j x y zs = true
  obtain ⟨p, hp⟩ := encode (Binary.ceiling standard n (d+2)) D
  refine ⟨p, ?_⟩
  funext j x y zs
  apply Bool.eq_iff_iff.mpr
  rw [table, hp _ (address_lt j x y zs)]
  constructor
  · rintro ⟨k, u, v, ws, he, h⟩
    unfold address at he
    have eq := Binary.pack_inj (standardBinary.pairing standardInduction standardLaws)
      (by simp) he
    obtain ⟨hk, tails⟩ := List.cons.inj eq
    have hkj := Fin.ext hk
    subst k
    obtain ⟨hx, tails⟩ := List.cons.inj tails
    obtain ⟨hy, hz⟩ := List.cons.inj tails
    have hs : ws = zs := by
      funext i
      apply prefix_injective
      exact congrFun (List.ofFn_injective hz) i
    rwa [prefix_injective hx, prefix_injective hy, hs] at h
  · exact fun h => ⟨j, x, y, zs, rfl, h⟩

theorem policy_reply (n a w : ℕ) (j : Fin n) :
    (policy n a).reply (word n w) j =
      standardBinary.move (standard.digit a standard.ops.base) a w j.val := by
  change a.testBit (prefixKey (word (obs (a.testBit 0) j.val) w)) = _
  rw [prefix_word]
  rfl

theorem output_read (d n p x y : ℕ) (zs : List ℕ) (j : Fin n) :
    output (table d n p) (word n x) (word n y) (zs.map (word n)) j =
      p.testBit (standardBinary.index j.val (x :: y :: Binary.normalize standard d zs)) := by
  have hz : zero n = word n 0 := funext fun i => (Nat.zero_testBit i.val).symm
  simp only [output, table, hz, getD_map]
  exact congrArg p.testBit (address_word j x y (fun i : Fin d => zs.getD i.val 0))

theorem launch_decode (d n p a w : ℕ) (zs : List ℕ) :
    word n ((standardBinary.launch standardInduction standardLaws n d p a w).out zs) =
      (register (table d n p) (policy n a) (word n w)).out (zs.map (word n)) := by
  obtain ⟨_, _, _, v, hv, ho⟩ :=
    standardBinary.launch_spec standardInduction standardLaws n d p a w
  have he : (policy n a).reply (word n w) = word n v :=
    funext fun j => (policy_reply n a w j).trans (hv j.val j.isLt).symm
  funext j
  simp only [register, policy_side, he]
  refine (ho zs j.val j.isLt).trans ?_
  cases hb : standard.digit a standard.ops.base with
  | false => exact (output_read d n p w v zs j).symm
  | true => exact (output_read d n p v w zs j).symm

end
end Replay.Host.Natural
