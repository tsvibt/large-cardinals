module

public import Cardinals.Triples.Algebra

/-! U3. Overlapping windows of length four suffice for the full Q condition. -/

@[expose] public section
namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r)
  {p a b c d x y : α}

/-- Application carries a step to the images of its endpoints. -/
theorem transport_step (h : T.tie (T.op x a) b)
    (k : T.tie (T.op y a) c) (l : T.tie (T.op y b) d) :
    T.tie (T.op (T.op y x) c) d := by
  have j := (T.left_end (T.op y x)).tie (T.tie_symm k)
  rw [← T.ld] at j
  exact T.tie_trans j (T.tie_trans ((T.left_end y).tie h) l)

theorem four_congr {a' b' c' d' : α} (h : T.four x a b c d)
    (ha : T.tie a a') (hb : T.tie b b') (hc : T.tie c c') (hd : T.tie d d') :
    T.four x a' b' c' d' :=
  ⟨T.three_congr h.1 ha hb hc, T.tie_trans h.2 hd⟩

theorem four_steps (h : T.four y a b c d) :
    T.tie (T.op y a) b ∧ T.tie (T.op y b) c ∧ T.tie (T.op y c) d :=
  ⟨T.tie_trans ((T.left_end y).tie (T.tie_symm h.1.1)) h.1.2.1,
   T.tie_trans ((T.left_end y).tie (T.tie_symm h.1.2.1)) h.1.2.2,
   T.tie_trans ((T.left_end y).tie (T.tie_symm h.1.2.2)) h.2⟩

/-- The three missing quadruples are witnessed by explicit terms. The
maps acting on the first window start respectively at a, b and c. -/
theorem five_points (hpa : T.lt p a) (hab : T.lt a b) (hbc : T.lt b c)
    (h : T.four x p a b c) (k : T.four y a b c d) :
    T.four (T.op y x) p b c d ∧
    T.four (T.op (T.op y y) x) p a c d ∧
    T.four (T.op (T.op y (T.op y y)) x) p a b d := by
  obtain ⟨ya, yb, yc⟩ := T.four_steps k
  have vb := T.transport_step ya ya yb
  have vc := T.transport_step yb yb yc
  have wc := T.transport_step vb yb yc
  have pa := T.lt_of_lt_of_le hpa k.1.1.2
  have ab := T.lt_of_lt_of_le hab k.1.2.1.2
  have bc := T.lt_of_lt_of_le hbc k.1.2.2.2
  refine ⟨T.four_congr ((T.left_end _).four h) (T.fix_below pa) ya yb yc,
    T.four_congr ((T.left_end _).four h) (T.fix_below (T.lt_trans hpa ab))
      (T.fix_below ab) vb vc, ?_⟩
  have ac := T.lt_trans hab bc
  exact T.four_congr ((T.left_end _).four h) (T.fix_below (T.lt_trans hpa ac))
    (T.fix_below ac) (T.fix_below bc) wc

variable {n : ℕ} {m : Fin n → α}

def Consecutive (m : Fin n → α) : Prop :=
  ∀ i j k l : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → l.val = k.val + 1 →
    ∃ x, T.four x (m i) (m j) (m k) (m l)

theorem fill_five (hm : T.Marked m) {i j k l s : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h : ∃ x, T.four x (m i) (m j) (m k) (m l))
    (g : ∃ y, T.four y (m j) (m k) (m l) (m s)) :
    (∃ x, T.four x (m i) (m k) (m l) (m s)) ∧
    (∃ x, T.four x (m i) (m j) (m l) (m s)) ∧
    (∃ x, T.four x (m i) (m j) (m k) (m s)) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := g
  obtain ⟨u,v,w⟩ := T.five_points (hm.2 i j hij) (hm.2 j k hjk) (hm.2 k l hkl) hx hy
  exact ⟨⟨_,u⟩, ⟨_,v⟩, ⟨_,w⟩⟩

/-- Fill a gap with one intervening mark. Both windows of the resulting
five marks have strictly smaller span than the requested quadruple. -/
theorem q_of_consecutive (hm : T.Marked m) (windows : T.Consecutive m) : T.IsQ m := by
  refine ⟨hm, ?_⟩
  suffices ∀ (b : ℕ) (i j k l : Fin n), i < j → j < k → k < l → l.val - i.val ≤ b →
      ∃ x, T.four x (m i) (m j) (m k) (m l) from
    fun i j k l u v w => this _ i j k l u v w (Nat.le_refl _)
  intro b
  induction b with
  | zero => intro i j k l hij hjk hkl hl; omega
  | succ b ih =>
    intro i j k l hij hjk hkl hl
    by_cases u : j.val = i.val + 1
    · by_cases v : k.val = j.val + 1
      · by_cases w : l.val = k.val + 1
        · exact windows i j k l u v w
        let s : Fin n := ⟨k.val + 1, by omega⟩
        have hs : s.val = k.val + 1 := rfl
        have ks : k < s := by omega
        have sl : s < l := by omega
        exact (T.fill_five hm hij hjk ks
          (ih i j k s hij hjk ks (by omega)) (ih j k s l hjk ks sl (by omega))).2.2
      let s : Fin n := ⟨j.val + 1, by omega⟩
      have hs : s.val = j.val + 1 := rfl
      have js : j < s := by omega
      have sk : s < k := by omega
      exact (T.fill_five hm hij js sk
        (ih i j s k hij js sk (by omega)) (ih j s k l js sk hkl (by omega))).2.1
    let s : Fin n := ⟨i.val + 1, by omega⟩
    have hs : s.val = i.val + 1 := rfl
    have is' : i < s := by omega
    have sj : s < j := by omega
    exact (T.fill_five hm is' sj hjk
      (ih i s j k is' sj hjk (by omega)) (ih s j k l sj hjk hkl (by omega))).1

end Cardinals.Triples.Table
