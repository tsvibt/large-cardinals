module
public import Replay.Padding
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! One universal feedback board. Odd zero-based indices are forced ones
at the seed. The first bit is unused, index 1 separates the seed, index 2
selects clock versus program. Positive prefix lengths use disjoint slots. -/
set_option autoImplicit false
namespace Replay.Universal
noncomputable section

variable {d n m l : ℕ}

abbrev Columns (d l : ℕ) := Word l × Word l × (Fin d → Word l)

theorem card (d l : ℕ) : Fintype.card (Columns d l) = 2^(l*(d+2)) := by
  simp [Columns,Word,Nat.pow_mul,Nat.mul_add,Nat.pow_add,Nat.mul_two]
  ac_rfl

def slot (v : Columns d l) : ℕ :=
  2 * (2^(l*(d+2)) + (Fintype.equivFin (Columns d l) v).val)

def cap (d l : ℕ) := 2^(l*(d+2)+2)-1

theorem bounds (v : Columns d l) :
    2 * 2^(l*(d+2)) ≤ slot v ∧ slot v < cap d l ∧ slot v % 2 = 0 := by
  have h := (Fintype.equivFin (Columns d l) v).isLt
  have hh := lt_of_lt_of_eq h (card d l)
  unfold slot cap
  rw [Nat.pow_add]
  omega

theorem slot_ge (v : Columns d (l+1)) : 4 ≤ slot v ∧ l ≤ slot v := by
  have h := (bounds v).1
  have hl : l+1 ≤ (l+1)*(d+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hp := Nat.lt_two_pow_self (n := (l+1)*(d+2))
  omega

theorem cap_mono {a b : ℕ} (h : a ≤ b) : cap d a ≤ cap d b :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 2)) 1

theorem sep {a b : ℕ} (h : a < b) (u : Columns d a) (v : Columns d b) :
    slot u < slot v := by
  have e := Nat.mul_le_mul_right (d+2) (show a+1 ≤ b from h)
  rw [Nat.add_mul,Nat.one_mul] at e
  have h1 := (bounds u).2.1
  unfold cap at h1
  have h2 := (bounds v).1
  have hp : 2^(a*(d+2)+2) ≤ 2^(b*(d+2)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem slot_length {a b : ℕ} {u : Columns d a} {v : Columns d b}
    (h : slot u = slot v) : a = b := by
  rcases lt_trichotomy a b with hl|he|hg
  · exact absurd h (ne_of_lt (sep hl u v))
  · exact he
  · exact absurd h.symm (ne_of_lt (sep hg v u))

theorem slot_inj {u v : Columns d l} (h : slot u = slot v) : u = v := by
  apply (Fintype.equivFin (Columns d l)).injective
  apply Fin.ext
  unfold slot at h
  omega

theorem cap_bound (hl : 8 ≤ l) (hd : d ≤ l) : cap d l ≤ 2^(2^l-1)-1 := by
  have bound (b : ℕ) (hb : 8 ≤ b) : b*(b+2)+3 ≤ 2^b := by
    induction b,hb using Nat.le_induction with
    | base => decide
    | succ b hb ih =>
      rw [Nat.pow_succ]
      have e := Nat.mul_le_mul_right (b+2) hb
      rw [show b+1+2 = (b+2)+1 from by omega,Nat.mul_succ,Nat.succ_mul]
      omega
  have h := bound l hl
  have e := Nat.mul_le_mul_left l (Nat.add_le_add_right hd 2)
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1

def Issue (s : Word n) : Prop :=
  (∀ j : Fin n, j.val = 0 → s j = false) ∧ (∀ j : Fin n, j.val % 2 = 1 → s j = true)

def seedBit (j : ℕ) (b : Bool) := if j = 0 then false else if j % 2 = 1 then true else b

def mark (n m : ℕ) : Word n :=
  fun j => seedBit j.val (decide (j.val = 2 ∨ j.val = m))

def program (P : Table d n) : Word n := by
  classical
  exact fun j => seedBit j.val (decide (∃ i : Fin n, ∃ v : Columns d (i.val+1),
    slot v = j.val ∧ P i v.1 v.2.1 v.2.2 = true))

theorem issue_program (P : Table d n) : Issue (program P) := by
  constructor
  · intro j hj
    simp [program,seedBit,hj]
  · intro j hj
    simp [program,seedBit,hj,show j.val ≠ 0 by omega]

theorem issue_mark (n m : ℕ) : Issue (mark n m) := by
  constructor
  · intro j hj
    simp [mark,seedBit,hj]
  · intro j hj
    simp [mark,seedBit,hj,show j.val ≠ 0 by omega]

theorem decode_slot (P : Table d n) (i : Fin n) (v : Columns d (i.val+1)) (j : Fin n)
    (he : slot v = j.val) : program P j = true ↔ P i v.1 v.2.1 v.2.2 = true := by
  have hg := (slot_ge v).1
  have ht := (bounds v).2.2
  simp only [program,seedBit,ite_eq_right (show j.val ≠ 0 by omega),
    ite_eq_right (show j.val % 2 ≠ 1 by omega),decide_eq_true_eq]
  constructor
  · rintro ⟨i',v',he',hh⟩
    have hi : i' = i := Fin.ext (Nat.succ.inj (slot_length (he'.trans he.symm)))
    subst i'
    have := slot_inj (he'.trans he.symm)
    subst v'
    exact hh
  · exact fun h => ⟨i,v,he,h⟩

def cols (x y : Word n) (z : Fin d → Word n) (l : ℕ) (h : l ≤ n) : Columns d l :=
  (trunc x l h,trunc y l h,fun i => trunc (z i) l h)

def payload (j : Fin n) (s : Word (j.val+1)) (x y : Word (j.val+1))
    (z : Fin d → Word (j.val+1)) : Prop :=
  s ⟨j.val,by omega⟩ = true ∧
    ∃ i : Fin (j.val+1), slot (cols x y z (i.val+1) i.isLt) = j.val

def Marker (s : Word n) (i : Fin n) : Prop :=
  4 ≤ i.val ∧ i.val % 2 = 0 ∧ s i = true ∧
  ∀ k : Fin n, 4 ≤ k.val → k.val % 2 = 0 → s k = true → i.val ≤ k.val

def board (d n : ℕ) : Board d n := by
  classical
  exact fun j s x y z =>
    if hj : 1 ≤ j.val then
      if s ⟨1,by omega⟩ then
        if hk : 2 ≤ j.val then
          if s ⟨2,by omega⟩ then
            decide (∃ i, Marker s i ∧ Clock.clock d n i.val j x y z = true)
          else decide (payload j s x y z)
        else false
      else seedBit j.val (y ⟨j.val,by omega⟩)
    else false

theorem seed (x y : Word n) (zs : List (Word n)) (j : Fin n) :
    output (sectionAt (board d n) (zero n)) x y zs j = seedBit j.val (y j) := by
  by_cases hj : 1 ≤ j.val
  · simp [output,sectionAt,board,hj,trunc,zero]
  · simp [output,sectionAt,board,seedBit,show j.val = 0 by omega]

theorem issue {s : Word n} (h : Issue s) (p : Policy n) (hp : p.side = true)
    (zs : List (Word n)) :
    (register (sectionAt (board d n) (zero n)) p s).out zs = s := by
  funext j
  simp only [register,hp,↓reduceIte,seed,seedBit]
  split
  · exact (h.1 j (by assumption)).symm
  · split
    · exact (h.2 j (by assumption)).symm
    · rfl

theorem marker_iff (hm : 4 ≤ m) (he : m % 2 = 0) (j : Fin n) (i : Fin (j.val+1)) :
    Marker (trunc (mark n m) _ j.isLt) i ↔ i.val = m := by
  constructor
  · rintro ⟨hg,ht,hi,_⟩
    simp [trunc,mark,seedBit,ht,show i.val ≠ 0 by omega,show i.val ≠ 2 by omega] at hi
    exact hi
  · intro hi
    refine ⟨by omega,by omega,?_,?_⟩
    · simp [trunc,mark,seedBit,hi,he,show m ≠ 0 by omega]
    · intro k hk ht hs
      simp [trunc,mark,seedBit,ht,show k.val ≠ 0 by omega,show k.val ≠ 2 by omega] at hs
      omega

theorem clock_section (hm : 4 ≤ m) (he : m % 2 = 0) :
    sectionAt (board d n) (mark n m) = Clock.clock d n m := by
  classical
  funext j x y z
  unfold sectionAt board
  split <;> rename_i hj
  · rw [show trunc (mark n m) (j.val+1) j.isLt ⟨1,by omega⟩ = true from
      (issue_mark _ _).2 _ rfl,ite_eq_left rfl]
    split <;> rename_i hk
    · rw [show trunc (mark n m) (j.val+1) j.isLt ⟨2,by omega⟩ = true from
        by simp [trunc,mark,seedBit],ite_eq_left rfl]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨i,h,hc⟩
        rwa [← (marker_iff hm he j i).mp h]
      · intro hc
        have h : m ≤ j.val := by
          by_contra h
          simp [Clock.clock,h] at hc
        exact ⟨⟨m,by omega⟩,(marker_iff hm he j _).mpr rfl,hc⟩
    · simp [Clock.clock,show ¬m ≤ j.val by omega]
  · simp [Clock.clock,show ¬m ≤ j.val by omega]


theorem payload_iff (P : Table d n) (j : Fin n) (hj : 2 ≤ j.val)
    (x y : Word (j.val+1)) (z : Fin d → Word (j.val+1)) :
    sectionAt (board d n) (program P) j x y z = true ↔
      ∃ i : Fin (j.val+1), let v := cols x y z (i.val+1) i.isLt
        slot v = j.val ∧ P ⟨i.val,by omega⟩ v.1 v.2.1 v.2.2 = true := by
  classical
  have off : program P ⟨2,by omega⟩ = false := by
    have h : ¬∃ i : Fin n, ∃ v : Columns d (i.val+1),
        slot v = 2 ∧ P i v.1 v.2.1 v.2.2 = true := by
      rintro ⟨_,v,he,_⟩
      have := (slot_ge v).1
      omega
    simp [program,seedBit]
    intro i a b c he
    exact Bool.eq_false_iff.mpr fun hh => h ⟨i,(a,b,c),he,hh⟩
  unfold sectionAt board
  rw [dite_eq_left (show 1 ≤ j.val by omega)]
  rw [show trunc (program P) (j.val+1) j.isLt ⟨1,by omega⟩ = true from
    (issue_program P).2 _ rfl,ite_eq_left rfl,dite_eq_left hj]
  rw [show trunc (program P) (j.val+1) j.isLt ⟨2,by omega⟩ = false from off,
    ite_eq_right (by decide : ¬false = true),decide_eq_true_eq]
  constructor
  · rintro ⟨hp,i,hi⟩
    exact ⟨i,hi,(decode_slot P ⟨i.val,by omega⟩ _ j hi).mp hp⟩
  · rintro ⟨i,hi,hp⟩
    exact ⟨(decode_slot P ⟨i.val,by omega⟩ _ j hi).mpr hp,i,hi⟩

/-- A physical flash after the tags has a virtual source. A virtual flash
is reproduced whenever its entire address range fits in the horizon. -/
structure Enc (d : ℕ) (v w : Word n) : Prop where
  read : ∀ j : Fin n, 2 ≤ j.val → w j = true →
    ∃ i : Fin n, v i = true ∧ i.val ≤ j.val ∧ j.val < cap d (i.val+1)
  write : ∀ i : Fin n, v i = true → cap d (i.val+1) ≤ n →
    ∃ j : Fin n, w j = true ∧ i.val ≤ j.val ∧ j.val < cap d (i.val+1)

theorem enc (P : Table d n) (x y : Word n) (zs : List (Word n)) :
    Enc d (output P x y zs) (output (sectionAt (board d n) (program P)) x y zs) := by
  let z := fun i : Fin d => zs.getD i.val (zero n)
  let v := fun i : Fin n => cols x y z (i.val+1) i.isLt
  have eq (j : Fin n) (hj : 2 ≤ j.val) :
      output (sectionAt (board d n) (program P)) x y zs j = true ↔
        ∃ i : Fin (j.val+1), slot (v ⟨i.val,by omega⟩) = j.val ∧
          output P x y zs ⟨i.val,by omega⟩ = true :=
    payload_iff P j hj _ _ _
  constructor
  · intro j hj hw
    obtain ⟨i,hi,ho⟩ := (eq j hj).mp hw
    refine ⟨⟨i.val,by omega⟩,ho,Nat.le_of_lt_succ i.isLt,?_⟩
    exact lt_of_eq_of_lt hi.symm (bounds _).2.1
  · intro i hi hc
    have hj := lt_of_lt_of_le (bounds (v i)).2.1 hc
    let j : Fin n := ⟨slot (v i),hj⟩
    have hl : i.val ≤ j.val := (slot_ge (v i)).2
    refine ⟨j,?_,hl,(bounds _).2.1⟩
    exact (eq j (le_trans (by decide : 2 ≤ 4) (slot_ge (v i)).1)).mpr
      ⟨⟨i.val,Nat.lt_succ_of_le hl⟩,rfl,hi⟩

end
end Replay.Universal
