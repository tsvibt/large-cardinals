module

public import Cardinals.GreedyWords.Extract

@[expose] public section

namespace Cardinals.GreedyWords
open Finset

def stageBound (m d n : ℕ) : ℕ → ℕ
  | 0 => 2*m
  | i+1 =>
    let r := stageBound m d n i
    r + m + r^2 + d*r^d + m*i + m*n^2*r

def bound (m d n : ℕ) : ℕ :=
  let r := stageBound m d n n
  r + 2*(d+1)*r^d

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {d m n k : ℕ}

noncomputable def grow (T : Table α) (s : Scan (Word α d)) (A : Rows α m)
    (n k : ℕ) (F : Finset α) : Finset α :=
  F ∪ eraseNone ((F ×ˢ F).image fun z => T z.1 z.2) ∪
    ((univ ×ˢ power d F).image fun z => ofLex (s.rep z.2) z.1) ∪
    ((univ ×ˢ range k).image fun z => A z.1 z.2 k) ∪
    eraseNone ((((univ ×ˢ range n) ×ˢ range n) ×ˢ F).image fun z =>
      T (A z.1.1.1 z.1.1.2 z.1.2) z.2)

variable {T : Table α} {s : Scan (Word α d)} {A : Rows α m} {F : Finset α}

theorem mem_grow {z : α} :
    z ∈ grow T s A n k F ↔
    (((z ∈ F ∨ (∃ x ∈ F, ∃ y ∈ F, T x y = some z)) ∨
      (∃ l w, Over F w ∧ ofLex (s.rep w) l = z)) ∨
      (∃ c i, i < k ∧ A c i k = z)) ∨
      (∃ c i j x, i < n ∧ j < n ∧ x ∈ F ∧ T (A c i j) x = some z) := by
  simp only [grow, mem_union, mem_eraseNone, mem_image, Prod.exists, mem_product, mem_univ,
    true_and, mem_power, mem_range, and_assoc, exists_and_left]

theorem grow_old : F ⊆ grow T s A n k F :=
  fun _ h => mem_grow.mpr (.inl (.inl (.inl (.inl h))))

theorem grow_prod {x y z : α} (hx : x ∈ F) (hy : y ∈ F) (e : T x y = some z) :
    z ∈ grow T s A n k F :=
  mem_grow.mpr (.inl (.inl (.inl (.inr ⟨x, hx, y, hy, e⟩))))

theorem grow_rep {w : Word α d} (hw : Over F w) : Over (grow T s A n k F) (s.rep w) :=
  fun l => mem_grow.mpr (.inl (.inl (.inr ⟨l, w, hw, rfl⟩)))

theorem grow_name {i : ℕ} (c : Fin m) (hi : i < k) : A c i k ∈ grow T s A n k F :=
  mem_grow.mpr (.inl (.inr ⟨c, i, hi, rfl⟩))

theorem grow_image {i j : ℕ} {c : Fin m} {x y : α} (hi : i < n) (hj : j < n)
    (hx : x ∈ F) (e : T (A c i j) x = some y) : y ∈ grow T s A n k F :=
  mem_grow.mpr (.inr ⟨c, i, j, x, hi, hj, hx, e⟩)

theorem card_grow (T : Table α) (s : Scan (Word α d)) (A : Rows α m) (n k : ℕ)
    (F : Finset α) {r : ℕ} (h : F.card ≤ r) :
    (grow T s A n k F).card ≤ r + r^2 + d*r^d + m*k + m*n^2*r := by
  unfold grow
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans ?_))
    · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans ?_))
      · refine (card_union_le _ _).trans (Nat.add_le_add h
          ((card_eraseNone_le _).trans (card_image_le.trans ?_)))
        rw [card_product, Nat.pow_two]
        exact Nat.mul_le_mul h h
      · rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ ((card_power _).trans (Nat.pow_le_pow_left h _))
    · simp
  · refine (card_eraseNone_le _).trans (card_image_le.trans ?_)
    simp only [card_product, card_univ, Fintype.card_fin, card_range, Nat.pow_two,
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h

end Cardinals.GreedyWords
