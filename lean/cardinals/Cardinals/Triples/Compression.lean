module

public import Cardinals.Triples.Restart

/-!
# The geometry of one-edge compression

L2 and L4 of the lower report. The source of the position witness is
either the current column or the earlier column O. Only the indicated
prefix of the final column has to remain visible. Transport of label
slots, qualifications and signs is not part of this lemma.
-/

@[expose] public section
namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} {T : Table α r} {h l i : ℕ}
    {S U V D X : ℕ → α} {p : α} {f : α → α}

/-- Drop the last edge while retaining a matching prefix. The original
last column V can disappear above position i+1 under f. -/
theorem Edge.pullback (e : T.Edge h X V) (last : T.Edge h D V)
    (ih : i < h) (wf : T.Word f) (live : f (V (i+1)) ≠ T.e) :
    ∃ Q, T.Word Q ∧ T.Fix Q (X 0) ∧
      (∀ j ≤ i, T.tie (f (Q (X j))) (f (V j))) ∧ T.lt (f (Q (D h))) (f (V (i+1))) := by
  obtain ⟨Q,w,fix,eq,cap⟩ := e.at_pos (Nat.lt_succ_self i) ih
  have mid := T.le_trans (w.map.le (e.target.mono (Nat.zero_le i) ih.le)) cap
  have small := T.tie_ne_of_le (wf.map.le mid) live
  have low := (wf.comp w).map.strict last.gap small
  exact ⟨Q,w,fix,fun j ji => wf.map.tie (eq j ji),T.lt_of_lt_of_le low (wf.map.le mid)⟩

theorem Chain.unsnoc (g : T.Chain h (l+1) U V) :
    ∃ D, T.Chain h l U D ∧ T.Edge h D V := by
  obtain ⟨D,c,e⟩ := g.split_at (Nat.le_succ l)
  rw [Nat.add_sub_cancel_left] at e
  obtain ⟨_,a,b⟩ := e.split
  exact ⟨D,c,b.next a⟩

theorem Chain.edge (g : T.Chain h (l+1) U V) : T.Edge h U V := by
  obtain ⟨_,e,c⟩ := g.split
  exact c.next e

/-- Common transport step. The earlier pair is carried along with the
surviving chain, including the transported target column. -/
theorem Pair.pullback (pair : T.Pair h (l+1) S p U V) (e : T.Edge h X V)
    (ih : i < h) (wf : T.Word f) (live : f (V (i+1)) ≠ T.e) :
    ∃ D Q, T.Chain h l U D ∧ T.Edge h D V ∧ T.Word Q ∧ T.Fix Q (X 0) ∧
      (∀ j ≤ i, T.tie (f (Q (X j))) (f (V j))) ∧
      T.lt (f (Q (D h))) (f (V (i+1))) ∧
      T.Pair h l (f ∘ Q ∘ S) (f (Q p)) (f ∘ Q ∘ U) (f ∘ Q ∘ D) := by
  obtain ⟨tie,a,b,c,g⟩ := pair
  obtain ⟨D,tail,last⟩ := g.unsnoc
  obtain ⟨Q,w,fix,eq,bound⟩ := e.pullback last ih wf live
  have shorter : T.Pair h l S p U D := ⟨tie,a,b,c,tail⟩
  exact ⟨D,Q,tail,last,w,fix,eq,bound,shorter.image (wf.comp w) (T.ne_of_lt bound)⟩

/-- L2. A final witness at an image of the end has its query prefix
matched at the new start. The word Q fixes the old parameters below U₀. -/
theorem Pair.compress (pair : T.Pair h (l+1) S p U V)
    (ih : i < h) (wf : T.Word f) (live : f (V (i+1)) ≠ T.e) :
    ∃ D Q, T.Chain h l U D ∧ T.Edge h D V ∧ T.Word Q ∧ T.Fix Q (U 0) ∧
      (∀ j ≤ i, T.tie (f (Q (U j))) (f (V j))) ∧
      T.lt (f (Q (D h))) (f (V (i+1))) ∧
      T.Pair h l (f ∘ Q ∘ S) (f (Q p)) (f ∘ Q ∘ U) (f ∘ Q ∘ D) :=
  pair.pullback pair.2.2.2.2.edge ih wf live

/-- L4. Use the position-seven witness *from O*, rather than from U.
The six-coordinate cell and its cutoff are fixed in level. The target
of the pair is transported and need not stay fixed. -/
theorem Pair.copy_geometry (pair : T.Pair h (l+1) S p U V) (height : 7 ≤ h) :
    ∃ D Q, T.Chain h l U D ∧ T.Edge h D V ∧ T.Word Q ∧ T.Fix Q (T.op p (S 0)) ∧
      (∀ j ≤ h, T.tie (Q (S j)) (S j)) ∧
      (∀ j ≤ 6, T.tie (Q (T.op p (S j))) (V j)) ∧ T.lt (Q (D h)) (V 7) ∧
      T.Pair h l (Q ∘ S) (Q p) (Q ∘ U) (Q ∘ D) := by
  have e := pair.2.2.2.2.next pair.2.2.1
  have live := (e.target.truncate height).visible
  obtain ⟨D,Q,c,last,w,fix,eq,bound,image⟩ :=
    pair.pullback e (show 6 < h from height) .nil live
  exact ⟨D,Q,c,last,w,fix,fun j jh => fix _ (pair.2.1.sep jh bot_le),eq,bound,image⟩

end Cardinals.Triples.Table
