module

public import Cardinals.Triples.Edges
public import Cardinals.Triples.Windows
public import Mathlib.Order.Nat

/-!
# The fresh edge lemma for F

This proves the construction in L1 of the lower report, including the
second application on *every* input below the new bound. The column and
mark indices here are ordinary natural numbers. The carrier may be infinite.
-/

@[expose] public section
namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r)

/-- A fresh edge with the given first image and final strict bound. -/
def Fresh (h : ℕ) (S : ℕ → α) (b top : α) : Prop :=
  ∃ p, T.tie p (S 0) ∧ T.tie (T.op p (S 0)) b ∧ T.Edge h S (T.op p ∘ S) ∧
    ∀ x, T.lt x b → T.lt (T.op p (T.op p x)) top

/-- The initial row A and the auxiliary rows Rᵢ, indexed from zero.
The first auxiliary row starts at the image of the *second* input. -/
structure FreshData (h : ℕ) (S M N R : ℕ → α) (A b c d : α) : Prop where
  pos : 0 < h
  col : T.Column h S
  sb : T.lt (S h) b
  cd : T.lt c d
  dm : ∀ i < h, T.lt d (M i)
  mn : ∀ i < h, T.lt (M i) (N i)
  nm : ∀ i, i + 1 < h → T.lt (N (i+1)) (M i)
  first : T.three A (S 0) b c
  live : T.live A c d
  start : ∀ i < h, T.tie (R i) (T.op A (S (i+1)))
  hit : ∀ i < h, T.tie (T.op (R i) (R i)) (M i)
  cap : ∀ i < h, T.lt (T.op (R i) (M i)) (N i)

/-- The prefix product Dᵢ of the first i auxiliary translations, with
the newest factor acting first. -/
def prod (R : ℕ → α) : ℕ → α → α
  | 0 => id
  | n+1 => prod R n ∘ T.op (R n)

theorem prod_word (R : ℕ → α) (i : ℕ) : T.Word (T.prod R i) := by
  induction i with
  | zero => exact .nil
  | succ i ih => exact ih.comp (.single _)

namespace FreshData
variable {T : Table α r} {h i j k : ℕ} {S M N R : ℕ → α} {A b c d x : α}
    (p : T.FreshData h S M N R A b c d)
include p

theorem through (ih : i ≤ h) : T.lt (S i) b :=
  T.lt_of_le_of_lt (p.col.mono ih le_rfl) p.sb

theorem visible : c ≠ T.e := T.ne_of_lt p.cd

theorem below (ih : i ≤ h) : T.lt (T.op A (S i)) c := by
  have h' := T.lt_of_lt_of_le (p.through ih) p.first.2.1.2
  exact T.lt_of_lt_of_le ((T.left_end A).strict h' (T.tie_ne p.first.2.2 p.visible))
    p.first.2.2.1

theorem earlier (ki : k ≤ i) (ih : i < h) : T.lt (T.op A (S k)) (R i) :=
  T.lt_of_lt_of_le ((T.left_end A).strict
    (p.col.strict (Nat.lt_succ_of_le ki) ih) (T.ne_of_lt (p.below ih))) (p.start i ih).2

theorem fix (ih : i ≤ h) (hx : T.le x b) : T.tie (T.prod R i x) x := by
  induction i with
  | zero => exact T.tie_refl _
  | succ i ind =>
    have g := p.earlier (Nat.zero_le i) ih
    have b0 := T.le_trans p.first.2.1.2 ((T.left_end A).le p.first.1.1)
    have k := T.lt_of_le_of_lt (T.le_trans hx b0) g
    exact T.tie_trans ((T.prod_word R i).map.tie (T.fix_below k)) (ind (by omega))

theorem stabilize (ki : k ≤ i) (ih : i ≤ h) :
    T.tie (T.prod R i (T.op A (S k))) (T.prod R k (T.op A (S k))) := by
  induction i with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact T.tie_refl _
  | succ i ind =>
    rcases Nat.eq_or_lt_of_le ki with rfl | l
    · exact T.tie_refl _
    exact T.tie_trans ((T.prod_word R i).map.tie (T.fix_below (p.earlier (i := i) (by omega) ih)))
      (ind (by omega) (by omega))

theorem upper_succ (ih : i < h) (hx : T.le x (M i)) : T.lt (T.prod R (i+1) x) (N 0) := by
  induction i generalizing x with
  | zero => exact T.lt_of_le_of_lt ((T.left_end _).le hx) (p.cap 0 ih)
  | succ i ind =>
    have q := T.lt_of_le_of_lt ((T.left_end _).le hx) (p.cap _ ih)
    exact ind (by omega) (T.le_of_lt (T.lt_trans q (p.nm i ih)))

theorem upper (ih : i < h) : T.lt (T.prod R i (M i)) (N 0) := by
  cases i with
  | zero => exact p.mn 0 ih
  | succ i => exact p.upper_succ (by omega) (T.le_of_lt (T.lt_trans (p.mn _ ih) (p.nm _ ih)))

theorem final (hx : T.lt x d) : T.lt (T.prod R h x) (N 0) := by
  cases h with
  | zero => exact False.elim (Nat.lt_irrefl 0 p.pos)
  | succ i =>
    exact p.upper_succ (Nat.lt_succ_self i)
      (T.le_of_lt (T.lt_trans hx (p.dm i (Nat.lt_succ_self i))))

/-- The translated row acts just like Dᵢ after A on the old inputs.
Only the old inputs have to be below b. -/
theorem step (ih : i ≤ h) (hx : T.lt x b) :
    T.tie (T.op (T.prod R i A) x) (T.prod R i (T.op A x)) := by
  rw [(T.prod_word R i).map.map_op]
  exact (T.left_end _).tie (T.tie_symm (p.fix ih (T.le_of_lt hx)))

theorem twice (ih : i ≤ h) (hx : T.lt x b) :
    T.tie (T.op (T.prod R i A) (T.op (T.prod R i A) x))
      (T.prod R i (T.op A (T.op A x))) := by
  rw [(T.prod_word R i).map.map_op]
  exact (T.left_end _).tie (p.step ih hx)

theorem second (hx : T.lt x b) : T.lt (T.op (T.prod R h A) (T.op (T.prod R h A) x)) (N 0) :=
  T.lt_of_le_of_lt (p.twice le_rfl hx).1 (p.final (T.live_twice p.first p.live p.visible hx))

theorem coord (ki : k ≤ i) (ih : i ≤ h) :
    T.tie (T.op (T.prod R i A) (S k)) (T.prod R k (T.op A (S k))) :=
  T.tie_trans (p.step ih (p.through (ki.trans ih))) (p.stabilize ki ih)

theorem match_coord (ki : k ≤ i) (ih : i ≤ h) :
    T.tie (T.op (T.prod R i A) (S k)) (T.op (T.prod R h A) (S k)) :=
  T.tie_trans (p.coord ki ih) (T.tie_symm (p.coord (ki.trans ih) le_rfl))

theorem first_level (ih : i ≤ h) : T.tie (T.prod R i A) (S 0) := by
  have hb := T.le_of_lt (p.through (Nat.zero_le h))
  exact T.tie_trans (p.fix ih (T.le_trans p.first.1.1 hb)) p.first.1

/-- At position i+1 the newly added factor sends the first image to Mᵢ.
The preceding factors remain visible there. -/
theorem next_coord (ih : i < h) : T.tie (T.prod R i (M i))
    (T.op (T.prod R h A) (S (i+1))) := by
  have k := T.tie_trans (T.tie_symm (p.hit i ih))
    ((T.left_end (R i)).tie (p.start i ih))
  exact T.tie_trans ((T.prod_word R i).map.tie k)
    (T.tie_symm (p.coord (k := i+1) ih le_rfl))

theorem target : T.Column h (T.op (T.prod R h A) ∘ S) :=
  p.col.image (.single _) (T.ne_of_lt (T.lt_of_le_of_lt (T.extensive _ _)
    (p.second (p.through le_rfl))))

theorem pos_bound (ih : i < h) :
    T.lt (T.op (T.prod R i A) (T.op (T.prod R h A) (S i)))
      (T.op (T.prod R h A) (S (i+1))) := by
  have q := (T.left_end (T.prod R i A)).tie (T.tie_symm (p.match_coord le_rfl ih.le))
  have k := T.tie_trans q (p.twice ih.le (p.through ih.le))
  have lo := T.lt_trans (T.live_twice p.first p.live p.visible (p.through ih.le)) (p.dm i ih)
  have hi := (T.prod_word R i).map.strict lo (T.ne_of_lt (p.upper ih))
  exact T.lt_of_le_of_lt k.1 (T.lt_of_lt_of_le hi (p.next_coord ih).1)

theorem fresh : T.Fresh h S b (N 0) := by
  have b0 : T.tie (T.op (T.prod R h A) (S 0)) b :=
    T.tie_trans (p.coord (Nat.zero_le h) le_rfl)
      (T.tie_trans ((T.left_end A).tie (T.tie_symm p.first.1)) p.first.2.1)
  refine ⟨_, p.first_level le_rfl, b0, ⟨p.col, p.target, T.lt_of_lt_of_le p.sb b0.2, ?_⟩,
    fun _ => p.second⟩
  intro i j ij jh
  have ih := ij.trans_le jh
  refine ⟨T.op (T.prod R i A), .single _, T.left_fix (p.first_level ih.le).2,
    fun _ ki => p.match_coord ki ih.le, ?_⟩
  exact T.le_trans (T.le_of_lt (p.pos_bound ih)) (p.target.mono ij jh)

end FreshData

section Auxiliary
variable {a b c d s t m n A Y Z : α}

theorem three_steps (h : T.three A a b c) :
    T.tie (T.op A a) b ∧ T.tie (T.op A b) c :=
  ⟨T.tie_trans ((T.left_end A).tie (T.tie_symm h.1)) h.2.1,
   T.tie_trans ((T.left_end A).tie (T.tie_symm h.2.1)) h.2.2⟩

/-- The spare mark t is used as an extra live input to A. -/
theorem auxiliary_row (ha : T.three A a b c) (live : T.live A c d)
    (hz : T.three Z s b t) (hy : T.three Y c m n)
    (sb : T.lt s b) (tc : T.lt t c) (cd : T.lt c d) (dm : T.lt d m) (hn : n ≠ T.e) :
    let R := T.op Y (T.op A Z)
    T.tie R (T.op A s) ∧ T.tie (T.op R R) m ∧ T.lt (T.op R m) n := by
  have ab := (T.three_steps ha).2
  have as' := T.lt_of_lt_of_le
    ((T.left_end A).strict sb (T.tie_ne ab (T.ne_of_lt cd))) ab.1
  have hz' := T.three_congr ((T.left_end A).three hz) (T.tie_refl _) ab (T.tie_refl _)
  obtain ⟨yc, ym⟩ := T.three_steps hy
  have h₀ := T.fix_below (T.lt_of_lt_of_le as' hy.1.2)
  have hr := T.three_congr ((T.left_end Y).three hz') h₀ yc (T.tie_refl _)
  have at' := T.lt_trans (live t tc) dm
  have below := (T.left_end Y).strict at' (T.tie_ne ym hn)
  exact ⟨hr.1, hr.2.1, T.lt_of_le_of_lt (T.three_steps hr).2.1
    (T.lt_of_lt_of_le below ym.1)⟩

end Auxiliary

section Marked
variable {ι : Type*} [LinearOrder ι] {T : Table α r} {m : ι → α} {h : ℕ}

theorem Marked.column (hm : T.Marked m) {S : ℕ → ι}
    (inc : ∀ i j, i < j → j ≤ h → S i < S j) : T.Column h (m ∘ S) :=
  ⟨fun i j ij jh => hm.2 _ _ (inc i j ij jh), (T.lt_e_iff _).mp (hm.1 _)⟩

/-- Any h+1 marked inputs and the next 2h+4 marks in order supply a fresh
edge. The inputs and the reserve need not exhaust their respective intervals. -/
theorem IsF.fresh_edge (hf : T.IsF m) (pos : 0 < h) {S W : ℕ → ι}
    (old : ∀ i j, i < j → j ≤ h → S i < S j)
    (new : ∀ i j, i < j → j < 2*h+4 → W i < W j)
    (gap : S h < W 0) :
    T.Fresh h (m ∘ S) (m (W 0)) (m (W (2*h+3))) := by
  have inS (i : ℕ) (ih : i ≤ h) : S i < W 0 := by
    rcases lt_or_eq_of_le ih with l | rfl
    · exact (old i h l le_rfl).trans gap
    exact gap
  have bt := new 0 1 (by decide) (by omega)
  have tc := new 1 2 (by decide) (by omega)
  have cd := new 2 3 (by decide) (by omega)
  have bc := bt.trans tc
  obtain ⟨A, ha, live⟩ := hf.2.2 _ _ _ _ (inS 0 (Nat.zero_le h)) bc cd
  let M := fun i => W (2*h+2-2*i)
  let N := fun i => W (2*h+3-2*i)
  have dm (i) (l : i < h) : W 3 < M i := new _ _ (by omega) (by omega)
  have mn (i) (l : i < h) : M i < N i := new _ _ (by omega) (by omega)
  have nm (i) (l : i+1 < h) : N (i+1) < M i := new _ _ (by omega) (by omega)
  have aux (i : ℕ) : ∃ R, i < h →
      T.tie R (T.op A (m (S (i+1)))) ∧ T.tie (T.op R R) (m (M i)) ∧
        T.lt (T.op R (m (M i))) (m (N i)) := by
    by_cases ih : i < h
    · have sb := inS (i+1) ih
      obtain ⟨Z, hz⟩ := hf.2.1 _ _ _ sb bt
      obtain ⟨Y, hy⟩ := hf.2.1 _ _ _ (cd.trans (dm i ih)) (mn i ih)
      exact ⟨_, fun _ => T.auxiliary_row ha live hz hy (hf.1.2 _ _ sb)
        (hf.1.2 _ _ tc) (hf.1.2 _ _ cd) (hf.1.2 _ _ (dm i ih))
        ((T.lt_e_iff _).mp (hf.1.1 _))⟩
    exact ⟨T.e, fun l => (ih l).elim⟩
  obtain ⟨R, hr⟩ := Classical.axiomOfChoice aux
  have p : T.FreshData h (m ∘ S) (m ∘ M) (m ∘ N) R A (m (W 0)) (m (W 2)) (m (W 3)) :=
    ⟨pos, hf.1.column old, hf.1.2 _ _ gap, hf.1.2 _ _ cd,
      fun i l => hf.1.2 _ _ (dm i l), fun i l => hf.1.2 _ _ (mn i l),
      fun i l => hf.1.2 _ _ (nm i l), ha, live,
      fun i l => (hr i l).1, fun i l => (hr i l).2.1, fun i l => (hr i l).2.2⟩
  exact p.fresh

end Marked
end Cardinals.Triples.Table
