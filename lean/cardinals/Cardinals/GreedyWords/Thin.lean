module

public import Cardinals.GreedyWords.Grow

@[expose] public section

namespace Cardinals.GreedyWords
open Finset

universe u
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {d m n : ℕ}
    {P : Test d} {T : Table α} {B : Layout α m} {s : Scan (Word α d)}
    {X : Stages α} {b : Peaks α m} {A : Rows α m} {D : Set (Word α d)}

/-- Intersecting each step with the old stage lets us budget all row images
uniformly. Only the final step needs to retain the required ones. -/
noncomputable def thin (B : Layout α m) (T : Table α) (s : Scan (Word α d)) (n : ℕ)
    (X : Stages α) (b : Peaks α m) (A : Rows α m) : Stages α
  | 0 => X 0 ∩ (univ.image B.base ∪ univ.image (b 0))
  | k+1 => X (k+1) ∩ (grow T s A n k (thin B T s n X b A k) ∪ univ.image (b (k+1)))

theorem thin_sub (i : ℕ) : thin B T s n X b A i ⊆ X i := by
  cases i <;> rw [thin] <;> exact inter_subset_left

theorem thin_card (i : ℕ) : (thin B T s n X b A i).card ≤ stageBound m d n i := by
  have aux (f : Fin m → α) : (univ.image f).card ≤ m :=
    card_image_le.trans (by simp)
  induction i with
  | zero =>
    rw [thin, stageBound, Nat.two_mul]
    exact (card_le_card inter_subset_right).trans
      ((card_union_le _ _).trans (Nat.add_le_add (aux _) (aux _)))
  | succ i ih =>
    rw [thin, stageBound]
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans ?_)
    have g := card_grow T s A n i _ ih
    have f := aux (b (i+1))
    dsimp only
    omega

theorem Run.thin (h : Run B T s n X b A) :
    Run B T s n (thin B T s n X b A) b A := by
  let Y := GreedyWords.thin B T s n X b A
  have sub (i : ℕ) : Y i ⊆ X i := thin_sub _
  have add (i : ℕ) {x : α} (hx : x ∈ X (i+1)) (g : x ∈ grow T s A n i (Y i)) :
      x ∈ Y (i+1) := by
    unfold Y
    rw [GreedyWords.thin]
    exact mem_inter.mpr ⟨hx, mem_union_left _ g⟩
  have nest : ∀ {i j}, i ≤ j → j ≤ n → Y i ⊆ Y j := by
    intro i j ij
    induction j, ij using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ j _ ih =>
      intro jn x hx
      have y := ih (by omega) hx
      exact add _ (h.nested (Nat.le_succ j) jn (sub j y)) (grow_old y)
  have peak (i : ℕ) (hi : i ≤ n) (c : Fin m) : b i c ∈ Y i := by
    have old := (h.peak i hi c).1
    unfold Y
    cases i <;> rw [GreedyWords.thin] <;>
      exact mem_inter.mpr ⟨old, mem_union_right _ (mem_image_of_mem _ (mem_univ c))⟩
  refine ⟨h.laws, fun w hw => h.full w (hw.mono (sub n)), nest, ?_, ?_, h.rise,
    ?_, ?_, ?_, ?_⟩
  · intro c
    rw [GreedyWords.thin]
    exact mem_inter.mpr ⟨h.start c, mem_union_left _ (mem_image_of_mem _ (mem_univ c))⟩
  · intro i hi c
    exact ⟨peak i hi c, (h.peak i hi c).2.1, fun x hx => (h.peak i hi c).2.2 x (sub i hx)⟩
  · intro i hi x hx y hy z e
    exact add i (h.prod i hi x (sub i hx) y (sub i hy) z e) (grow_prod hx hy e)
  · intro i hi w hw l
    exact add i (h.reps i hi w (hw.mono (sub i)) l) (grow_rep hw l)
  · intro c i j ij jn
    exact add j (h.name c i j ij jn) (grow_name c ij)
  · intro c i j ij jn
    have params : prev Y i ⊆ prev X i := by
      unfold prev
      split
      · exact empty_subset _
      · exact sub _
    have endY (k : ℕ) (hk : k ≤ j) : b k c ∈ Y (n-1) :=
      nest (by omega : k ≤ n-1) (by omega) (peak k (by omega) c)
    have jump := h.jump c i j ij jn
    refine jump.transfer (fun _ hx => ⟨sub _ hx.1, hx.2⟩) params
      ⟨endY i ij.le, (h.rise i j ij jn.le c).le⟩ ⟨endY j le_rfl, le_rfl⟩
      (fun _ hx => nest (Nat.sub_le n 1) le_rfl hx.1) (prev_sub (by omega) nest)
      ?_ (fun _ _ => Iff.rfl)
    intro x hx
    obtain ⟨y, hy, e⟩ := jump.total x ⟨sub _ hx.1, hx.2⟩
    refine ⟨y, ?_, e, e⟩
    have en : n-1+1 = n := by omega
    have yi := add (n-1) (show y ∈ X (n-1+1) by rwa [en])
      (grow_image (ij.trans jn) jn hx.1 e)
    rwa [en] at yi

theorem Run.bounded (h : Run B T (P.scan T D) n X b A) :
    let Y := GreedyWords.thin B T (P.scan T D) n X b A
    let E := saved (P.scan T D) (Y n)
    let L := letters P T (Y n) E
    Witness P n L B (cut T L) E Y b A ∧ L.card ≤ bound m d n := by
  obtain ⟨w, l⟩ := h.thin.extract
  have r := thin_card (B := B) (T := T) (s := P.scan T D) (n := n)
    (X := X) (b := b) (A := A) n
  exact ⟨w, l.trans (Nat.add_le_add r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r d)))⟩

theorem Run.solve (h : Run B T (P.scan T D) n X b A) :
    Solves.{u} m n P (· ≤ bound m d n) :=
  ⟨α, inferInstance, inferInstance, _, B, _, _, _, b, A, h.bounded⟩

theorem thinning : Solves.{u} m n P (fun _ => True) ↔ Solves.{u} m n P (· ≤ bound m d n) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, w, _⟩
    exact w.toRun.solve
  · rintro ⟨α, lo, wf, L, B, T, D, X, b, A, w, _⟩
    exact ⟨α, lo, wf, L, B, T, D, X, b, A, w, trivial⟩

end Cardinals.GreedyWords
