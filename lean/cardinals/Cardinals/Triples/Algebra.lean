module

public import Cardinals.Triples.Basic

/-!
The action on levels and the direct cut of U3–U4 in the F upper report.
Labels are kept distinct. In particular, the cut fixes lower levels
only up to a tie. All proofs work without finiteness of the carrier.
-/

@[expose] public section

namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r) {a b c x y z : α}

theorem le_refl (x : α) : T.le x x := T.refl x

theorem le_trans (h : T.le a b) (k : T.le b c) : T.le a c :=
  T.trans h k

theorem le_of_lt (h : T.lt a b) : T.le a b := (T.total a b).resolve_right h

theorem lt_of_le_of_lt (h : T.le a b) (k : T.lt b c) : T.lt a c :=
  fun q => k (T.le_trans q h)

theorem lt_of_lt_of_le (h : T.lt a b) (k : T.le b c) : T.lt a c :=
  fun q => h (T.le_trans k q)

theorem lt_trans (h : T.lt a b) (k : T.lt b c) : T.lt a c :=
  T.lt_of_le_of_lt (T.le_of_lt h) k

theorem tie_refl (x : α) : T.tie x x := ⟨T.refl x, T.refl x⟩

theorem tie_symm (h : T.tie x y) : T.tie y x := ⟨h.2, h.1⟩

theorem tie_trans (h : T.tie x y) (k : T.tie y z) : T.tie x z :=
  ⟨T.le_trans h.1 k.1, T.le_trans k.2 h.2⟩

theorem le_e (x : α) : T.le x T.e := Function.iterate_fixed (T.zero_right x) r

theorem e_le_iff (x : α) : T.le T.e x ↔ x = T.e := by
  unfold le
  rw [Function.iterate_fixed (T.unit_left x)]

theorem lt_e_iff (x : α) : T.lt x T.e ↔ x ≠ T.e := not_congr (T.e_le_iff x)

theorem tie_ne_of_le (h : T.le x y) (hy : y ≠ T.e) : x ≠ T.e :=
  (T.lt_e_iff x).mp (T.lt_of_le_of_lt h ((T.lt_e_iff y).mpr hy))

theorem tie_ne (h : T.tie x y) (hy : y ≠ T.e) : x ≠ T.e :=
  (T.lt_e_iff x).mp (T.lt_of_le_of_lt h.1 ((T.lt_e_iff y).mpr hy))

/-- Every word in left translations preserves the table, including its zero. -/
structure End (f : α → α) : Prop where
  map_e : f T.e = T.e
  map_op : ∀ x y, f (T.op x y) = T.op (f x) (f y)

theorem left_end (x : α) : T.End (T.op x) := ⟨T.zero_right x, T.ld x⟩

namespace End
variable {T} {f g : α → α}

theorem comp (hf : T.End f) (hg : T.End g) : T.End (f ∘ g) where
  map_e := (congrArg f hg.map_e).trans hf.map_e
  map_op x y := (congrArg f (hg.map_op x y)).trans (hf.map_op _ _)

theorem iterate (hf : T.End f) (n : ℕ) : T.End (f^[n]) := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih => exact ih.comp hf

theorem transport (hf : T.End f) (x : α) (n : ℕ) (y : α) :
    f ((T.op x)^[n] y) = (T.op (f x))^[n] (f y) :=
  Function.Semiconj.iterate_right (hf.map_op x) n y

theorem le (hf : T.End f) (h : T.le x y) : T.le (f x) (f y) :=
  (hf.transport x r y).symm.trans ((congrArg f h).trans hf.map_e)

theorem tie (hf : T.End f) (h : T.tie x y) : T.tie (f x) (f y) :=
  ⟨hf.le h.1, hf.le h.2⟩

end End

def cut (x : α) : α → α := (T.op x)^[r]

theorem cut_end (x : α) : T.End (T.cut x) := (T.left_end x).iterate r

theorem cut_left (x y : α) : T.cut x (T.op x y) = T.cut x y := by
  rw [(T.cut_end x).map_op, show T.cut x x = T.e from T.refl x, T.unit_left]

theorem cut_le_absorb (h : T.le x y) (z : α) : T.cut x (T.cut y z) = T.cut x z := by
  have e : T.cut x y = T.e := h
  exact ((T.cut_end x).transport y r z).trans (by
    rw [e, Function.iterate_fixed (T.unit_left _)])

theorem le_iff_cut_absorb (x y : α) : T.le x y ↔ ∀ z, T.cut x (T.cut y z) = T.cut x z := by
  refine ⟨T.cut_le_absorb, fun h => ?_⟩
  have e : T.cut y y = T.e := T.refl y
  have eq := h y
  rw [e, (T.cut_end x).map_e] at eq
  exact eq.symm

theorem cut_tie (h : T.lt x y) : T.tie (T.cut y x) x := by
  have idm := T.cut_le_absorb (T.le_refl y) x
  have below : T.lt (T.cut y x) y :=
    fun k => h (idm.symm.trans k)
  exact ⟨(T.cut_le_absorb (T.le_of_lt below) x).symm.trans (T.refl _),
    (T.cut_le_absorb (T.le_of_lt h) x).trans (T.refl _)⟩

theorem End.lt {T : Table α r} {f : α → α} (hf : T.End f)
    (h : T.lt x y) (hx : f x ≠ T.e) : T.lt (f x) (f y) :=
  fun k => T.tie_ne (hf.tie (T.cut_tie h)) hx ((hf.transport y r x).trans k)

theorem cut_extensive (x y : α) : T.le y (T.cut x y) := by
  by_cases h : T.le x y
  · rw [show T.cut x y = T.e from h]
    exact T.le_e _
  exact (T.cut_tie h).2

theorem cut_le_of_op_le (h : T.le (T.op x y) y) : T.le (T.cut x y) y := by
  have p : ∀ n : ℕ, T.le ((T.op x)^[n] y) y := by
    intro n
    induction n with
    | zero => exact T.le_refl _
    | succ n ih => exact T.le_trans (((T.left_end x).iterate n).le h) ih
  exact p r

/-- A decrease would force every subsequent iterate to stay below the input,
contradicting extensivity of the cut. No finite-chain argument is needed. -/
theorem extensive (x y : α) : T.le y (T.op x y) := by
  rcases T.total y (T.op x y) with h | h
  · exact h
  have k := T.cut_le_of_op_le ((T.left_end x).le h)
  rw [T.cut_left] at k
  exact T.le_trans (T.cut_extensive x y) k

theorem fix_below (h : T.lt y x) : T.tie (T.op x y) y := by
  have k := T.cut_extensive x (T.op x y)
  rw [T.cut_left] at k
  exact ⟨T.le_trans k (T.cut_tie h).1, T.extensive _ _⟩

theorem raise (h : T.le x y) (hy : y ≠ T.e) : T.lt y (T.op x y) := by
  intro k
  have q := T.cut_le_of_op_le k
  rw [show T.cut x y = T.e from h] at q
  exact hy ((T.e_le_iff y).mp q)

theorem End.three {T : Table α r} {f : α → α} (hf : T.End f)
    (h : T.three x a b c) : T.three (f x) (f a) (f b) (f c) := by
  have k := hf.tie h.2.1
  have l := hf.tie h.2.2
  rw [hf.map_op] at k
  rw [hf.map_op, hf.map_op] at l
  exact ⟨hf.tie h.1, k, l⟩

theorem End.four {T : Table α r} {f : α → α} (hf : T.End f) {d : α}
    (h : T.four x a b c d) : T.four (f x) (f a) (f b) (f c) (f d) := by
  have k := hf.tie h.2
  rw [hf.map_op, hf.map_op, hf.map_op] at k
  exact ⟨hf.three h.1, k⟩

theorem three_congr {a' b' c' : α} (h : T.three x a b c)
    (ha : T.tie a a') (hb : T.tie b b') (hc : T.tie c c') : T.three x a' b' c' :=
  ⟨T.tie_trans h.1 ha, T.tie_trans h.2.1 hb, T.tie_trans h.2.2 hc⟩

theorem live_congr {c' d d' : α} (h : T.live x c d)
    (hc : T.tie c c') (hd : T.tie d d') : T.live x c' d' :=
  fun y hy => T.lt_of_lt_of_le (h y (T.lt_of_lt_of_le hy hc.2)) hd.1

/-- The extra F inequality protects two applications at every lower input,
including unmarked ones. This is the estimate needed for the second copy. -/
theorem live_twice {d : α} (h : T.three x a b c) (hl : T.live x c d)
    (hc : c ≠ T.e) (hy : T.lt y b) : T.lt (T.op x (T.op x y)) d := by
  have k := T.lt_of_lt_of_le hy h.2.1.2
  have p : T.op x y ≠ T.e :=
    T.tie_ne_of_le ((T.left_end x).le (T.le_of_lt k)) (T.tie_ne h.2.2 hc)
  exact hl _ (T.lt_of_lt_of_le ((T.left_end x).lt k p) h.2.2.1)

section DirectCut
variable (T : Table α 4)

/-- The order-three subalgebra of an order-four table. -/
def short (x : α) : Prop := T.op x (T.op x (T.op x x)) = T.e

theorem short_e : T.short T.e := Function.iterate_fixed (T.unit_left T.e) 3

theorem short_end {f : α → α} (hf : T.End f) (h : T.short x) : T.short (f x) :=
  (hf.transport x 3 x).symm.trans ((congrArg f h).trans hf.map_e)

theorem short_op (x : α) (hy : T.short y) : T.short (T.op x y) :=
  T.short_end (T.left_end x) hy

theorem short_four_eq_three (hx : T.short x) (y : α) :
    T.cut x y = T.op x (T.op x (T.op x y)) := by
  change (T.op x)^[3] (T.op x y) = (T.op x)^[3] y
  rw [((T.left_end x).iterate 3).map_op, show (T.op x)^[3] x = T.e from hx,
    T.unit_left]

def shortOp (x y : {x // T.short x}) : {x // T.short x} :=
  ⟨T.op x.val y.val, T.short_op _ y.property⟩

def shortE : {x // T.short x} := ⟨T.e, T.short_e⟩

theorem short_iff (x y : {x // T.short x}) :
    (T.shortOp x)^[3] y = T.shortE ↔ T.le x.val y.val := by
  change _ ↔ T.cut x.val y.val = T.e
  rw [T.short_four_eq_three x.property]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Keep every short label, even if several such labels belong to the same level. -/
def cutTable : Table {x // T.short x} 3 where
  e := T.shortE
  op := T.shortOp
  unit_left x := Subtype.ext (T.unit_left x.val)
  zero_right x := Subtype.ext (T.zero_right x.val)
  ld x y z := Subtype.ext (T.ld x.val y.val z.val)
  refl x := (T.short_iff x x).mpr (T.le_refl _)
  trans {x y z} h k := (T.short_iff x z).mpr
    (T.le_trans ((T.short_iff x y).mp h) ((T.short_iff y z).mp k))
  total x y := (T.total x.val y.val).imp (T.short_iff x y).mpr (T.short_iff y x).mpr

theorem cut_le (x y : {x // T.short x}) : T.cutTable.le x y ↔ T.le x.val y.val :=
  T.short_iff x y

theorem cut_lt (x y : {x // T.short x}) : T.cutTable.lt x y ↔ T.lt x.val y.val :=
  not_congr (T.cut_le y x)

theorem cut_tied (x y : {x // T.short x}) : T.cutTable.tie x y ↔ T.tie x.val y.val :=
  and_congr (T.cut_le x y) (T.cut_le y x)

theorem cut_three (x a b c : {x // T.short x}) :
    T.cutTable.three x a b c ↔ T.three x.val a.val b.val c.val :=
  and_congr (T.cut_tied x a)
    (and_congr (T.cut_tied (T.shortOp x x) b) (T.cut_tied (T.shortOp x (T.shortOp x x)) c))

theorem cut_live (x c d : {x // T.short x}) (h : T.live x.val c.val d.val) :
    T.cutTable.live x c d :=
  fun y hy => (T.cut_lt (T.shortOp x y) d).mpr (h y.val ((T.cut_lt y c).mp hy))

/-- A row realizing an ordinary fourth point is already live up to the third. -/
theorem four_live {d : α} (hz : T.four z a b c d) (hd : d ≠ T.e) : T.live z c d := by
  intro y hy
  have h := T.lt_of_lt_of_le hy hz.1.2.2.2
  have p : T.op z y ≠ T.e :=
    T.tie_ne_of_le ((T.left_end z).le (T.le_of_lt h)) (T.tie_ne hz.2 hd)
  exact T.lt_of_lt_of_le ((T.left_end z).lt h p) hz.2.1

/-- U4. Cutting at the fourth point preserves the first three levels and
all inputs strictly below the third. The resulting row is short. -/
theorem cut_row {d : α} (hz : T.four z a b c d) (hab : T.lt a b)
    (hbc : T.lt b c) (hcd : T.lt c d) (hd : d ≠ T.e) :
    ∃ x, T.short x ∧ T.three x a b c ∧ T.live x c d := by
  have hbd := T.lt_trans hbc hcd
  have had := T.lt_trans hab hbd
  have he := T.cut_end d
  refine ⟨T.cut d z, ?_, T.three_congr (he.three hz.1)
    (T.cut_tie had) (T.cut_tie hbd) (T.cut_tie hcd), ?_⟩
  · exact (he.transport z 3 z).symm.trans hz.2.2
  · intro y hy
    have hv := T.four_live hz hd y hy
    have k := ((T.left_end (T.cut d z)).tie (T.cut_tie (T.lt_trans hy hcd))).2
    rw [← he.map_op] at k
    exact T.lt_of_le_of_lt (T.le_trans k (T.cut_tie hv).1) hv

end DirectCut
end Cardinals.Triples.Table
