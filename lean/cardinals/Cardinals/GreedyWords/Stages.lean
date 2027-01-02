module

public import Cardinals.GreedyWords.Thin

/-! Assemble the stages from cofinally available points admitting jumps
on the entire initial segment. The greedy relation is never recomputed here. -/

@[expose] public section

namespace Cardinals.GreedyWords
open Finset
noncomputable section

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {d m : ℕ}
    {B : Layout α m} {T : Table α} {s : Scan (Word α d)}

structure Prefix (B : Layout α m) (T : Table α) (s : Scan (Word α d))
    (a p q : α) (c : Fin m) (Z : Finset α) : Prop where
  total : ∀ x ≤ q, ∃ y, T a x = some y
  fixes : ∀ x < p, T a x = some x
  past : ∃ u v, T a p = some u ∧ T a q = some v ∧ q < u ∧ u ≤ v ∧ B.color v = c
  preserves : ∀ w v, Moves T a (· ≤ q) Z w v → (s.kept w ↔ s.kept v)

def Good (B : Layout α m) (T : Table α) (s : Scan (Word α d))
    (Z : Finset α) (c : Fin m) (p : α) : Prop :=
  ∀ q, B.color q = c → p < q → ∃ a, Prefix B T s a p q c Z

def Supply (B : Layout α m) (T : Table α) (s : Scan (Word α d)) : Prop :=
  ∀ Z F : Finset α, ∀ c, ∃ p, B.color p = c ∧
    (∀ x ∈ F, B.color x = c → x < p) ∧ Good B T s Z c p

namespace Supply
variable (h : Supply B T s)

structure Level (α : Type*) (m : ℕ) where
  letters : Finset α
  peak : Fin m → α
  params : Finset α

def top (Z F : Finset α) (c : Fin m) := (h Z F c).choose

def level (Z F : Finset α) : Level α m :=
  ⟨F ∪ univ.image (top h Z F), top h Z F, Z⟩

open Classical in
def row (B : Layout α m) (T : Table α) (s : Scan (Word α d)) (c : Fin m)
    (u v : Level α m) : α :=
  if e : ∃ a, Prefix B T s a (u.peak c) (v.peak c) c u.params then e.choose else B.base c

def names (B : Layout α m) (T : Table α) (s : Scan (Word α d))
    (Y : ℕ → Level α m) : Rows α m := fun c i j => row B T s c (Y i) (Y j)

def nextSet (B : Layout α m) (T : Table α) (s : Scan (Word α d))
    (Y : ℕ → Level α m) : ℕ → Finset α
  | 0 => univ.image B.base
  | k+1 => grow T s (names B T s Y) (k+1) k (Y k).letters

def earlierSet (Y : ℕ → Level α m) : ℕ → Finset α
  | 0 => ∅
  | k+1 => (Y k).letters

/-- An extensional recursion principle with an arbitrary default on the future. -/
theorem history {β : Type*} (initial : β) (G : ℕ → (ℕ → β) → β)
    (locality : ∀ i u v, (∀ j < i, u j = v j) → G i u = G i v) :
    ∃ Y, ∀ i, Y i = G i Y := by
  let step := fun (i : ℕ) (f : ∀ j, j < i → β) =>
    G i (fun j => if e : j < i then f j e else initial)
  let Y := wellFounded_lt.fix (C := fun _ : ℕ => β) step
  refine ⟨Y, fun i => ?_⟩
  unfold Y
  rw [WellFounded.fix_eq]
  apply locality
  intro j hj
  simp [hj]

include h in
theorem levels :
    ∃ Y : ℕ → Level α m, ∀ i, Y i = level h (earlierSet Y i) (nextSet B T s Y i) := by
  apply history (level h ∅ ∅)
  intro i u v agree
  cases i with
  | zero => rfl
  | succ k =>
    simp only [earlierSet, nextSet, agree k (Nat.lt_succ_self _)]
    congr 1
    ext z
    simp only [mem_grow, names]
    have eq (i j : ℕ) (hi : i < k+1) (hj : j < k+1) (c : Fin m) :
        row B T s c (u i) (u j) = row B T s c (v i) (v j) := by rw [agree i hi, agree j hj]
    apply or_congr
    · apply or_congr Iff.rfl
      exact exists_congr fun c => exists_congr fun i => and_congr_right fun hi => by
        rw [eq i k (by omega) (by omega)]
    · exact exists_congr fun c => exists_congr fun i => exists_congr fun j =>
        exists_congr fun x => and_congr_right fun hi => and_congr_right fun hj => by
          rw [eq i j hi hj]

include h in
theorem run (laws : Laws T) (all : ∀ w, w ∈ s.dict) (n : ℕ) :
    ∃ X b A, Run B T s n X b A := by
  obtain ⟨Y, recY⟩ := h.levels
  let X : Stages α := fun i => (Y i).letters
  let b : Peaks α m := fun i => (Y i).peak
  let A := names B T s Y
  let F := nextSet B T s Y
  have params (i : ℕ) : (Y i).params = prev X i := by
    rw [recY]
    change earlierSet Y i = prev X i
    cases i <;> rfl
  have shape (i : ℕ) : X i = F i ∪ univ.image (b i) := by
    unfold X b
    rw [recY]
    rfl
  have spec (i : ℕ) (c : Fin m) : B.color (b i c) = c ∧
      (∀ x ∈ F i, B.color x = c → x < b i c) ∧ Good B T s (Y i).params c (b i c) := by
    unfold b
    rw [recY]
    exact (h _ _ c).choose_spec
  have peaks (i : ℕ) (c : Fin m) : b i c ∈ X i ∧ B.color (b i c) = c ∧
      ∀ x ∈ X i, B.color x = c → x ≤ b i c := by
    rw [shape]
    refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ c)), (spec i c).1, ?_⟩
    intro x hx col
    rcases mem_union.mp hx with z | z
    · exact ((spec i c).2.1 _ z col).le
    obtain ⟨j, _, rfl⟩ := mem_image.mp z
    rw [(spec i j).1] at col
    exact le_of_eq (congrArg (b i) col)
  have inc (i : ℕ) : grow T s A (i+1) i (X i) ⊆ X (i+1) := by
    rw [shape (i+1)]
    exact subset_union_left
  have nest {i j : ℕ} (ij : i ≤ j) : X i ⊆ X j := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ e => e
    | succ j _ ih => exact fun _ e => inc j (grow_old (ih e))
  have rise (i j : ℕ) (ij : i < j) (c : Fin m) : b i c < b j c := by
    cases j with
    | zero => omega
    | succ j =>
      exact (spec _ c).2.1 _ (grow_old (nest (by omega : i ≤ j) (peaks i c).1)) (spec i c).1
  refine ⟨X, b, A, laws, fun w _ => all w, fun ij _ => nest ij, ?_,
    fun i _ => peaks i, fun i j ij _ => rise i j ij,
    fun i _ _ hx _ hy _ e => inc i (grow_prod hx hy e),
    fun i _ _ hw => (grow_rep hw).mono (inc i),
    fun c _ j ij _ => inc j (grow_name c ij), ?_⟩
  · intro c
    rw [shape]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ c))
  · intro c i j ij jn
    have e := (spec i c).2.2 _ (spec j c).1 (rise i j ij c)
    have jump : Prefix B T s (A c i j) (b i c) (b j c) c (prev X i) := by
      rw [← params]
      unfold A names row b
      rw [dite_eq_left e]
      exact e.choose_spec
    refine ⟨?_, fun x _ l => jump.fixes x l, jump.past, ?_⟩
    · intro x hx
      obtain ⟨y, ey⟩ := jump.total x hx.2
      refine ⟨y, ?_, ey⟩
      have img := inc (n-1) (grow_image (by omega) (by omega) hx.1 ey)
      rwa [show n-1+1 = n by omega] at img
    · intro w v move
      apply jump.preserves
      intro l
      exact (move l).imp (fun e => ⟨e.1.2, e.2⟩) id

end Supply

universe u
theorem from_prefixes {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {B : Layout α m} {T : Table α} (P : Test d) (laws : Laws T)
    (jumps : Supply B T (P.scan T Set.univ)) (n : ℕ) :
    Solves.{u} m n P (· ≤ bound m d n) := by
  obtain ⟨_, _, _, run⟩ := jumps.run laws (fun _ => Set.mem_univ _) n
  exact run.solve

end
end Cardinals.GreedyWords
