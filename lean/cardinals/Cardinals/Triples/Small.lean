module

public import Cardinals.Triples.Checker

/-! A concrete four-mark example. Numerical rows of the classical table of order 32,
in residue notation (identity 0). The kernel checks the table laws from the entries.
Each hexadecimal constant stores a row, five bits per label, index zero at the right. -/
@[expose] public section
namespace Cardinals.Triples.Small

def row : ℕ → ℕ
  | 0 => 0xffbbcdeb38bdab49ca307b9ac5a928398a418820
  | 1 => 0xf725073040f725073040f725073040f725073040
  | 2 => 0xff2707b060ff2707b060ff2707b060ff2707b060
  | 3 => 0xe629062080e629062080e629062080e629062080
  | 4 => 0xffbb8bdab07b9a8398a0ffbb8bdab07b9a8398a0
  | 5 => 0xf60c0f60c0f60c0f60c0f60c0f60c0f60c0f60c0
  | 6 => 0xfe0e0fe0e0fe0e0fe0e0fe0e0fe0e0fe0e0fe0e0
  | 7 => 0xc4100c4100c4100c4100c4100c4100c4100c4100
  | 8 => 0xffbbcdeb307b9ac5a920ffbbcdeb307b9ac5a920
  | 9 => 0xf7140f7140f7140f7140f7140f7140f7140f7140
  | 10 => 0xff160ff160ff160ff160ff160ff160ff160ff160
  | 11 => 0xe4180e4180e4180e4180e4180e4180e4180e4180
  | 12 => 0xffbb07b9a0ffbb07b9a0ffbb07b9a0ffbb07b9a0
  | 13 => 0xf41c0f41c0f41c0f41c0f41c0f41c0f41c0f41c0
  | 14 => 0xfc1e0fc1e0fc1e0fc1e0fc1e0fc1e0fc1e0fc1e0
  | 15 => 0x8020080200802008020080200802008020080200
  | 16 => 0xffbbcdeb38bdab49ca20ffbbcdeb38bdab49ca20
  | 17 => 0xf7240f7240f7240f7240f7240f7240f7240f7240
  | 18 => 0xff260ff260ff260ff260ff260ff260ff260ff260
  | 19 => 0xe6280e6280e6280e6280e6280e6280e6280e6280
  | 20 => 0xffbb8bdaa0ffbb8bdaa0ffbb8bdaa0ffbb8bdaa0
  | 21 => 0xf62c0f62c0f62c0f62c0f62c0f62c0f62c0f62c0
  | 22 => 0xfe2e0fe2e0fe2e0fe2e0fe2e0fe2e0fe2e0fe2e0
  | 23 => 0xc0300c0300c0300c0300c0300c0300c0300c0300
  | 24 => 0xffbbcdeb20ffbbcdeb20ffbbcdeb20ffbbcdeb20
  | 25 => 0xf7340f7340f7340f7340f7340f7340f7340f7340
  | 26 => 0xff360ff360ff360ff360ff360ff360ff360ff360
  | 27 => 0xe0380e0380e0380e0380e0380e0380e0380e0380
  | 28 => 0xffba0ffba0ffba0ffba0ffba0ffba0ffba0ffba0
  | 29 => 0xf03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0
  | 30 => 0xf83e0f83e0f83e0f83e0f83e0f83e0f83e0f83e0
  | _ => 0

def mul (x y : Fin 32) : Fin 32 :=
  ⟨(row x.val >>> (5 * y.val)) % 32, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 9000000
set_option maxRecDepth 4096

theorem distributive : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z) := by
  decide +kernel

def order (x y : Fin 32) := mul x (mul x (mul x (mul x y)))

theorem compare : ∀ x y, order x y = 0 ↔ Nat.gcd x.val 32 ≤ Nat.gcd y.val 32 := by
  decide +kernel

def A : Table (Fin 32) 4 where
  e := 0
  op := mul
  unit_left := by decide +kernel
  zero_right := by decide +kernel
  ld := distributive
  refl x := (compare x x).mpr le_rfl
  trans {x y z} a b := (compare x z).mpr ((compare x y).mp a |>.trans ((compare y z).mp b))
  total x y := (le_total _ _).imp (compare x y).mpr (compare y x).mpr

theorem short_iff : ∀ x : Fin 32, A.short x ↔ x ≠ 1 := by
  unfold Table.short
  decide +kernel

/-- Replacing ties by equality below the cut fails on this very example. -/
theorem cut_changes_label :
    A.short 3 ∧ A.lt 3 16 ∧ A.cut 16 3 = 19 ∧ A.tie 19 3 ∧ (19 : Fin 32) ≠ 3 := by
  unfold Table.short Table.lt Table.tie Table.le
  decide +kernel

def marks (i : Fin 4) : Fin 32 := ![3, 2, 4, 16] i
def witness (i j k : Fin 4) : Fin 32 :=
  if i ≠ 0 then 2 else if j ≠ 1 then 3 else if k ≠ 2 then 13 else 17

theorem q : A.IsQ marks := by
  constructor
  · unfold Table.Marked Table.lt Table.le
    decide +kernel
  · have c : ∀ i j k l, i < j → j < k → k < l →
        A.four 1 (marks i) (marks j) (marks k) (marks l) := by
      unfold Table.four Table.three Table.tie Table.le
      decide +kernel
    exact fun i j k l a b d => ⟨1,c i j k l a b d⟩

theorem marks_short : ∀ i, A.short (marks i) := by
  unfold Table.short
  decide +kernel

def retained (i : Fin 4) : {x // A.short x} := ⟨marks i, marks_short i⟩

theorem f : A.cutTable.IsF retained := by
  have triples : ∀ i j k, i < j → j < k →
      A.short (witness i j k) ∧ A.three (witness i j k) (marks i) (marks j) (marks k) := by
    unfold Table.short Table.three Table.tie Table.le
    decide +kernel
  have live : ∀ i j k l, i < j → j < k → k < l →
      A.live (witness i j k) (marks k) (marks l) := by
    unfold Table.live Table.lt Table.le
    decide +kernel
  refine ⟨⟨fun i => (A.cut_lt _ _).mpr (q.1.1 i),
    fun i j h => (A.cut_lt _ _).mpr (q.1.2 i j h)⟩, ?_, ?_⟩
  · intro i j k ij jk
    obtain ⟨hs,ht⟩ := triples i j k ij jk
    exact ⟨⟨_,hs⟩, (A.cut_three _ _ _ _).mpr ht⟩
  · intro i j k l ij jk kl
    obtain ⟨hs,ht⟩ := triples i j k ij jk
    exact ⟨⟨_,hs⟩, (A.cut_three _ _ _ _).mpr ht,
      A.cut_live _ _ _ (live i j k l ij jk kl)⟩

/-- The marks 3,2,8,16 have levels 0,1,3,4. Row 5 sends both of the
earlier marks below 16, but the unmarked label 4 goes to the top. Even
changing the row cannot repair this particular quadruple. -/
theorem unmarked_obstruction :
    A.short 5 ∧ A.three 5 3 2 8 ∧ A.lt (mul 5 3) 16 ∧ A.lt (mul 5 2) 16 ∧
    A.short 4 ∧ A.lt 2 4 ∧ A.lt 4 8 ∧ mul 5 4 = 0 ∧
    ∀ x, A.three x 3 2 8 → mul x 4 = 0 := by
  unfold Table.short Table.three Table.tie Table.lt Table.le
  decide +kernel

def alt (i : Fin 4) : Fin 32 := ![3, 2, 8, 16] i

def badMarks (i : Fin 4) : {x // A.short x} :=
  ⟨alt i, (show ∀ j, A.short (alt j) by unfold Table.short; decide +kernel) i⟩

theorem no_live_row : ¬ A.cutTable.IsF badMarks := by
  intro h
  obtain ⟨x,t,l⟩ := h.2.2 0 1 2 3 (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,_,s,_,low,_,out⟩ := unmarked_obstruction
  let z : {x // A.short x} := ⟨4,s⟩
  have a : A.three x.val 3 2 8 := (A.cut_three x (badMarks 0) (badMarks 1) (badMarks 2)).mp t
  have b : A.lt (mul x.val 4) 16 :=
    (A.cut_lt (A.shortOp x z) (badMarks 3)).mp (l z ((A.cut_lt z (badMarks 2)).mpr low))
  exact b ((out x.val a).symm ▸ (show A.le 16 0 from A.le_e 16))

/-- Relabel 0,2,...,31 by 0,1,...,30 for the direct checker. -/
def skip (i : Fin 31) : Fin 32 := ⟨if i.val = 0 then 0 else i.val+1, by split <;> omega⟩
def back (x : Fin 32) : Fin 31 := ⟨x.val-1, by omega⟩

def sample (m : Fin 4 → Fin 32) : Checker.Input 31 4 :=
  ⟨0,fun x y => back (mul (skip x) (skip y)),back ∘ m⟩

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem four_in_PA : 𝗣𝗔 ⊢ (Code.presentation false).instanceAt 4 := by
  apply sigma_one_completeness ((Code.presentation false).sigmaOne 4)
  apply ((Code.presentation false).models_instance_iff 4).mpr
  exact (Code.standard false 4).mpr (A.cutTable.finF f)

end Cardinals.Triples.Small
