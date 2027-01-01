module

public import Cardinals.Triples.Fresh
public import Mathlib.Order.Fin.Basic

/-!
# Chains and paired columns from F

The lower audit L1 and *Two copies* §6A. Lengths and heights are ordinary
natural numbers. No third application of the new row is required.
-/
@[expose] public section
namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r)
    {h l : ℕ} {S U V : ℕ → α} {f : α → α}

/-- A chain of l edges at height h, including both endpoints. -/
inductive Chain (T : Table α r) (h : ℕ) : ℕ → (ℕ → α) → (ℕ → α) → Prop
  | nil {S : ℕ → α} : T.Column h S → Chain T h 0 S S
  | cons {l : ℕ} {S U V : ℕ → α} : T.Edge h S U → Chain T h l U V → Chain T h (l+1) S V

namespace Chain
variable {T : Table α r}

theorem source (c : T.Chain h l S V) : T.Column h S := by
  cases c with
  | nil p => exact p
  | cons e _ => exact e.source

theorem target (c : T.Chain h l S V) : T.Column h V := by
  induction c with
  | nil p => exact p
  | cons _ _ ih => exact ih

theorem end_le (c : T.Chain h l S V) : T.le (S h) (V h) := by
  induction c with
  | nil => exact T.le_refl _
  | cons e _ ih => exact T.le_trans (T.le_of_lt (e.sep le_rfl le_rfl)) ih

theorem image (c : T.Chain h l S V) (w : T.Word f) (live : f (V h) ≠ T.e) :
    T.Chain h l (f ∘ S) (f ∘ V) := by
  induction c with
  | nil p => exact .nil (p.image w live)
  | cons e g ih => exact .cons (e.image w (T.tie_ne_of_le (w.map.le g.end_le) live)) (ih live)

theorem truncate (c : T.Chain h l S V) {k : ℕ} (kh : k ≤ h) : T.Chain k l S V := by
  induction c with
  | nil p => exact .nil (p.truncate kh)
  | cons e _ ih => exact .cons (e.truncate kh) ih

theorem split (c : T.Chain h (l+1) S V) :
    ∃ U, T.Edge h S U ∧ T.Chain h l U V := by
  cases c with | cons e g => exact ⟨_,e,g⟩

theorem next (c : T.Chain h l U V) (e : T.Edge h S U) : T.Edge h S V := by
  induction c generalizing S with
  | nil => exact e
  | cons a _ ih => exact ih (e.trans a)

end Chain

/-- The two edges into the present U come from O and its image. This does
not require that the image of U itself be visible. -/
def Pair (h l : ℕ) (S : ℕ → α) (p : α) (U V : ℕ → α) : Prop :=
  T.tie p (S 0) ∧ T.Edge h S (T.op p ∘ S) ∧
  T.Edge h (T.op p ∘ S) U ∧ T.Edge h (T.op p ∘ (T.op p ∘ S)) U ∧ T.Chain h l U V

namespace Pair
variable {T : Table α r} {p : α}

/-- Use one fresh row twice on the old chain. -/
theorem create (g : T.Chain h (l+1) S V) (head : T.tie p (S 0))
    (edge : T.Edge h S (T.op p ∘ S)) (live : T.op p (T.op p (V h)) ≠ T.e) :
    ∃ U, T.Pair h l S p U (T.op p ∘ (T.op p ∘ V)) := by
  obtain ⟨D, e, tail⟩ := g.split
  have w : T.Word (T.op p) := .single p
  have chain := tail.image (w.comp w) live
  have first := chain.source.visible
  have q := e.image w (T.tie_ne_of_le (T.extensive _ _) first)
  exact ⟨_, head, edge, (edge.trans q).image w first, e.image (w.comp w) first, chain⟩

theorem image (pair : T.Pair h l S p U V) (w : T.Word f) (live : f (V h) ≠ T.e) :
    T.Pair h l (f ∘ S) (f p) (f ∘ U) (f ∘ V) := by
  obtain ⟨tie, a, b, c, g⟩ := pair
  have image := g.image w live
  have s := b.image w image.source.visible
  have t := c.image w image.source.visible
  have k := a.image w s.source.visible
  have eq (D : ℕ → α) : f ∘ (T.op p ∘ D) = T.op (f p) ∘ (f ∘ D) :=
    funext fun _ => w.map.map_op _ _
  rw [eq] at s k
  rw [eq, eq] at t
  exact ⟨w.map.tie tie, k, s, t, image⟩

/-- The pairing translation fixes all levels strictly below the first
coordinate. -/
theorem fix (pair : T.Pair h l S p U V) : T.Fix (T.op p) (S 0) :=
  T.left_fix pair.1.2

theorem past (pair : T.Pair h l S p U V) :
    T.Edge h (T.op p ∘ S) (T.op p ∘ (T.op p ∘ S)) :=
  pair.2.1.image (.single p) pair.2.2.2.1.source.visible

end Pair

/-- Index of the last allocated mark, numbering from zero. -/
def lastMark (h l : ℕ) : ℕ := h + l * (2*h+4)

theorem lastMark_step (h l : ℕ) : lastMark h (l+1) = lastMark h l + (2*h+4) := by
  unfold lastMark
  rw [Nat.succ_mul, Nat.add_assoc]

theorem lastMark_mono (h l : ℕ) : lastMark h l ≤ lastMark h (l+1) := by
  rw [lastMark_step]
  exact Nat.le_add_right _ _

namespace IsF
variable {T : Table α r} {ι : Type*} [LinearOrder ι] {m : ι → α} {I : ℕ → ι}

/-- Allocate the next 2h+4 marks above a supplied endpoint. -/
theorem allocate (hf : T.IsF m) (pos : 0 < h)
    (inc : ∀ i j, i < j → j ≤ lastMark h (l+1) → I i < I j)
    {x : α} (bound : T.le x (m (I (lastMark h l)))) :
    ∃ p, T.tie p (m (I 0)) ∧ T.Edge h (m ∘ I) (T.op p ∘ (m ∘ I)) ∧
      T.lt (T.op p (T.op p x)) (m (I (lastMark h (l+1)))) := by
  let W := fun i => I (lastMark h l + 1 + i)
  have base : h ≤ lastMark h l := Nat.le_add_right _ _
  have old (i j) (ij : i < j) (jh : j ≤ h) := inc i j ij (jh.trans (base.trans (lastMark_mono h l)))
  have new (i j) (ij : i < j) (jl : j < 2*h+4) : W i < W j :=
    inc _ _ (by omega) (by rw [lastMark_step]; omega)
  have gap : I h < W 0 := inc _ _ (by omega) (by rw [lastMark_step]; omega)
  have lt : I (lastMark h l) < W 0 := inc _ _ (by omega) (by rw [lastMark_step]; omega)
  have eq : W (2*h+3) = I (lastMark h (l+1)) := by
    unfold W
    rw [lastMark_step]
    congr 1
    omega
  obtain ⟨p, head, _, edge, live⟩ := hf.fresh_edge pos old new gap
  have result := live x (T.lt_of_le_of_lt bound (hf.1.2 _ _ lt))
  rw [eq] at result
  exact ⟨p, head, edge, result⟩

/-- h + 1 + l(2h + 4) marks suffice to build a chain of length l. -/
theorem chain (hf : T.IsF m) (pos : 0 < h)
    (inc : ∀ i j, i < j → j ≤ lastMark h l → I i < I j) :
    ∃ V, T.Chain h l (m ∘ I) V ∧ T.le (V h) (m (I (lastMark h l))) := by
  induction l with
  | zero =>
    have eq : lastMark h 0 = h := by simp [lastMark]
    rw [eq] at inc ⊢
    exact ⟨_, .nil (hf.1.column inc), T.le_refl _⟩
  | succ l ind =>
    obtain ⟨V, g, le⟩ := ind (fun _ _ ij jd => inc _ _ ij (jd.trans (lastMark_mono _ _)))
    obtain ⟨p, _, edge, live⟩ := hf.allocate pos inc le
    have bound := T.lt_of_le_of_lt (T.extensive p (T.op p (V h))) live
    exact ⟨_, .cons edge (g.image (.single p) (T.ne_of_lt bound)), T.le_of_lt bound⟩

/-- The first extra allocation supplies both past columns. The second
shifts every coordinate above the original base. -/
theorem paired (hf : T.IsF m) (pos : 0 < h)
    (inc : ∀ i j, i < j → j ≤ lastMark h (l+3) → I i < I j) :
    ∃ S p U V, T.Edge h (m ∘ I) S ∧ T.Pair h l S p U V ∧
      T.lt (V h) (m (I (lastMark h (l+3)))) := by
  have prev (i j) ij (jd : j ≤ lastMark h (l+2)) :=
    inc i j ij (jd.trans (lastMark_mono _ _))
  obtain ⟨V, g, le⟩ := hf.chain (l := l+1) pos
    (fun _ _ ij jd => prev _ _ ij (jd.trans (lastMark_mono _ _)))
  obtain ⟨p, head, edge, live⟩ := hf.allocate pos prev le
  obtain ⟨U, pair⟩ := Pair.create g head edge (T.ne_of_lt live)
  obtain ⟨q, _, eq, limit⟩ := hf.allocate pos inc (T.le_of_lt live)
  have bound := T.lt_of_le_of_lt (T.extensive _ _) limit
  exact ⟨_, _, _, _, eq, pair.image (.single q) (T.ne_of_lt bound), bound⟩

/-- The numerical paired-seed bound from the lower audit. -/
theorem paired_fin {n : ℕ} {m : Fin n → α} (hf : T.IsF m) (pos : 0 < h)
    (enough : h+1 + (l+3)*(2*h+4) ≤ n) :
    ∃ B S p U V, (∀ i ≤ h, ∃ hi : i < n, B i = m ⟨i, hi⟩) ∧
      T.Edge h B S ∧ T.Pair h l S p U V := by
  let I : ℕ → Fin n := fun i => if hi : i < n then ⟨i,hi⟩ else ⟨0, by omega⟩
  have inc (i j) (ij : i < j) (lim : j ≤ lastMark h (l+3)) : I i < I j := by
    unfold lastMark at lim
    have jn : j < n := by omega
    simp [I, jn, ij.trans jn, ij]
  obtain ⟨S,p,U,V,e,pair,_⟩ := hf.paired pos inc
  refine ⟨_,_,_,_,_,?_,e,pair⟩
  intro i ih
  have hi : i < n := by omega
  exact ⟨hi, by simp [I, hi]⟩

end IsF
end Cardinals.Triples.Table
