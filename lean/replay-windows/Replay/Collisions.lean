module
public import Replay.DecodeState

@[expose] public section

/-! Choosing the width of the code fields. The length field of a saved
position is read first, so that variable-length packing can then be
inverted at one fixed length. Equal indices need only give the same
objects of the finite game, even when their numerical codes differ. -/
set_option autoImplicit false
namespace Replay.Host.Natural
open Product.Family
noncomputable section

def cap (d n : ℕ) : ℕ := max (Binary.ceiling standard n (d+2)) (2^(n+1))

def Wide (F : Format standardBinary) : Prop := cap F.d F.N ≤ F.cap

variable {F : Format standardBinary}

/-- Read a digit inside a common prefix. -/
theorem bit_eq {u v n i : ℕ}
    (he : standardBinary.key u n = standardBinary.key v n) (hi : i < n) :
    u.testBit i = v.testBit i := by
  calc
    _ = standard.digit (standardBinary.key u n) i := (standardBinary.low u n i hi).symm
    _ = standard.digit (standardBinary.key v n) i := by rw [he]
    _ = _ := standardBinary.low v n i hi

theorem word_eq {u v n : ℕ}
    (he : standardBinary.key u n = standardBinary.key v n) : word n u = word n v :=
  funext fun i => bit_eq he i.isLt

theorem words_eq {zs ys : List ℕ} {n : ℕ}
    (he : zs.map (fun z => standardBinary.key z n) = ys.map (fun y => standardBinary.key y n)) :
    zs.map (word n) = ys.map (word n) := by
  induction zs generalizing ys with
  | nil => simpa using he.symm
  | cons z zs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      obtain ⟨hk,hks⟩ := List.cons.inj he
      exact congrArg₂ List.cons (word_eq hk) (ih hks)

theorem table_eq (wide : Wide F) {p q : ℕ}
    (he : standardBinary.key p F.cap = standardBinary.key q F.cap) :
    table F.d F.N p = table F.d F.N q := by
  funext j x y zs
  exact bit_eq he ((address_lt j x y zs).trans_le ((le_max_left _ _).trans wide))

theorem policy_eq (wide : Wide F) {a b : ℕ}
    (he : standardBinary.key a F.cap = standardBinary.key b F.cap) :
    policy F.N a = policy F.N b := by
  have bound : 2^(F.N+1) ≤ F.cap := (le_max_right _ _).trans wide
  have first : a.testBit 0 = b.testBit 0 :=
    bit_eq he ((Nat.pow_pos (by decide)).trans_le bound)
  rw [policy,policy,first]
  apply congrArg (Policy.mk _)
  funext j x
  exact bit_eq he ((prefix_bounds x).2.trans_le
    ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (obs_le _ j))).trans bound))

theorem ticket_eq (wide : Wide F) {p a q b : ℕ}
    (he : standard.pair (standardBinary.key p F.cap) (standardBinary.key a F.cap) =
      standard.pair (standardBinary.key q F.cap) (standardBinary.key b F.cap)) :
    register (table F.d F.N p) (policy F.N a) =
      register (table F.d F.N q) (policy F.N b) := by
  obtain ⟨hp,ha⟩ := (standardBinary.pairing standardInduction standardLaws).inj he
  rw [table_eq wide hp,policy_eq wide ha]

theorem saved_eq (wide : Wide F) {p a w q b v : ℕ} {zs ys : List ℕ}
    (he : standard.pack (Format.num standard zs.length :: standardBinary.key p F.cap ::
        standardBinary.key a F.cap :: standardBinary.key w F.N ::
        zs.map (fun z => standardBinary.key z F.N)) =
      standard.pack (Format.num standard ys.length :: standardBinary.key q F.cap ::
        standardBinary.key b F.cap :: standardBinary.key v F.N ::
        ys.map (fun z => standardBinary.key z F.N))) :
    rest F p a w zs = rest F q b v ys := by
  have pair := standardBinary.pairing standardInduction standardLaws
  have len := (pair.inj he).1
  rw [standard_num,standard_num] at len
  have keys := Binary.pack_inj pair (by simp [len]) he
  obtain ⟨_,keys⟩ := List.cons.inj keys
  obtain ⟨hp,keys⟩ := List.cons.inj keys
  obtain ⟨ha,keys⟩ := List.cons.inj keys
  obtain ⟨hw,hzs⟩ := List.cons.inj keys
  unfold rest
  rw [← policy_side F.N a,← policy_side F.N b,len,table_eq wide hp,policy_eq wide ha,
    word_eq hw,words_eq hzs]

theorem row_eq (F : Format standardBinary) {a u b v : ℕ}
    (he : standard.pair (standardBinary.key a (standard.ops.next standard.ops.base))
        (standardBinary.key u F.N) =
      standard.pair (standardBinary.key b (standard.ops.next standard.ops.base))
        (standardBinary.key v F.N)) :
    (⟨standard.digit a standard.ops.base,word F.N u⟩ : Row (Word F.N)) =
      ⟨standard.digit b standard.ops.base,word F.N v⟩ := by
  obtain ⟨ha,hu⟩ := (standardBinary.pairing standardInduction standardLaws).inj he
  exact congrArg₂ Row.mk (bit_eq (i := 0) ha Nat.zero_lt_one) (word_eq hu)

end
end Replay.Host.Natural
