module

public import Cardinals.Triples.Words
public import Mathlib.Order.BoundedOrder.Basic

/-! Column edges in the lower audit L1. A column is specified up to a height,
so truncation never changes the underlying coordinates. We ask for a
position witness for each pair of positions i < j. On discrete indices
this is equivalent to testing j = i+1, by monotonicity of the column. -/
@[expose] public section

namespace Cardinals.Triples.Table
universe u v
variable {α : Type u} {ι : Type v} [LinearOrder ι] {r : ℕ} (T : Table α r)
  {S U V : ι → α} {h k i j : ι} {f : α → α}

structure Column (h : ι) (S : ι → α) : Prop where
  strict : ∀ ⦃i j⦄, i < j → j ≤ h → T.lt (S i) (S j)
  visible : S h ≠ T.e

namespace Column
variable {T : Table α r}

theorem mono (c : T.Column h S) (ij : i ≤ j) (jh : j ≤ h) : T.le (S i) (S j) := by
  rcases lt_or_eq_of_le ij with lt | rfl
  · exact T.le_of_lt (c.strict lt jh)
  · exact T.le_refl _

theorem truncate (c : T.Column h S) (kh : k ≤ h) : T.Column k S :=
  ⟨fun _ _ ij jk => c.strict ij (jk.trans kh),
   T.tie_ne_of_le (c.mono kh (_root_.le_refl h)) c.visible⟩

theorem image (c : T.Column h S) (w : T.Word f) (live : f (S h) ≠ T.e) :
    T.Column h (f ∘ S) where
  strict _ _ ij jh := w.map.strict (c.strict ij jh)
    (T.tie_ne_of_le (w.map.le (c.mono jh (_root_.le_refl _))) live)
  visible := live

end Column

variable [OrderBot ι]

structure Edge (h : ι) (S U : ι → α) : Prop where
  source : T.Column h S
  target : T.Column h U
  gap : T.lt (S h) (U ⊥)
  at_pos : ∀ ⦃i j⦄, i < j → j ≤ h → ∃ P, T.Word P ∧ T.Fix P (S ⊥) ∧
    (∀ k ≤ i, T.tie (P (S k)) (U k)) ∧ T.le (P (U i)) (U j)

namespace Edge
variable {T : Table α r}

theorem sep (e : T.Edge h S U) (ih : i ≤ h) (jh : j ≤ h) : T.lt (S i) (U j) :=
  T.lt_of_le_of_lt (e.source.mono ih (_root_.le_refl _))
    (T.lt_of_lt_of_le e.gap (e.target.mono bot_le jh))

theorem truncate (e : T.Edge h S U) (kh : k ≤ h) : T.Edge k S U where
  source := e.source.truncate kh
  target := e.target.truncate kh
  gap := e.sep kh bot_le
  at_pos _ _ ij jk := e.at_pos ij (jk.trans kh)

theorem image (e : T.Edge h S U) (w : T.Word f) (live : f (U h) ≠ T.e) :
    T.Edge h (f ∘ S) (f ∘ U) where
  source := e.source.image w (T.ne_of_lt (w.map.strict (e.sep (_root_.le_refl _) (_root_.le_refl _)) live))
  target := e.target.image w live
  gap := w.map.strict e.gap (T.tie_ne_of_le (w.map.le (e.target.mono bot_le (_root_.le_refl _))) live)
  at_pos i j ij jh := by
    obtain ⟨P, p, fixed, eqs, cap⟩ := e.at_pos ij jh
    obtain ⟨Q, q, g, eq⟩ := w.transport p fixed
    refine ⟨Q, q, g, ?_, ?_⟩
    · intro k ki
      simp only [Function.comp_apply, eq]
      exact w.map.tie (eqs k ki)
    · simp only [Function.comp_apply, eq]
      exact w.map.le cap

theorem trans (e : T.Edge h S U) (d : T.Edge h U V) : T.Edge h S V where
  source := e.source
  target := d.target
  gap := T.lt_trans e.gap (d.sep bot_le bot_le)
  at_pos i j ij jh := by
    obtain ⟨P, p, fp, pu, cap⟩ := e.at_pos ij jh
    obtain ⟨Q, q, fq, qv, cap'⟩ := d.at_pos ij jh
    obtain ⟨R, w, fr, eq⟩ := q.transport p fp
    refine ⟨R, w, fr.mono (q.extensive _), ?_, ?_⟩
    · intro k ki
      have fk := fq (S k) (e.sep (ki.trans (ij.le.trans jh)) bot_le)
      apply T.tie_trans (w.map.tie (T.tie_symm fk))
      rw [eq]
      exact T.tie_trans (q.map.tie (pu k ki)) (qv k ki)
    · apply T.le_trans (w.map.le (qv i (_root_.le_refl i)).2)
      rw [eq]
      have mid := T.le_of_lt (d.sep jh (ij.le.trans jh))
      exact T.le_trans (q.map.le (T.le_trans cap mid)) cap'

end Edge
end Cardinals.Triples.Table
