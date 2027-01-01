module

public import Cardinals.Triples.InternalChains

/-!
# Numerical support at the bottom cell

Work in an arbitrary PA model. A level has a natural number code given by
the initial segment of labels it cuts out of the carrier. Applying this to
the last entries of a path bounds its length without assuming that the
carrier is externally finite. This gives a uniform bound and an exact
initial segment of numbers present at each time (lower report, L3).
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h n l i j k S U W B C d d' : V}
    {t : Valid q g e s} {x y : Labels s}

namespace Bottom

/-- The code uses **all** the labels tied at the boundary. -/
def Segment (_ : Valid q g e s) (x d : V) : Prop :=
  ∀ z, z ∈ d ↔ z ∈ s ∧ cmp q g e z x

instance segment_arith (t : Valid q g e s) : ℒₒᵣ-relation (Segment t) := by
  unfold Segment
  apply Definable.all
  apply Definable.biconditional
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := cmp q) <;> infer_instance

theorem segment_exists (t : Valid q g e s) (x : Labels s) : ∃ d, Segment t x d := by
  have a : 𝚺ᴬ₁-Predicate[V] (fun z => z ∈ s ∧ cmp q g e z x) := by
    have : 𝚺ᴬ₁-Relation₄[V] (cmp q) := (cmp_defined q).to_definable.of_zero
    apply Bounding.HierarchySymbol.Definable.and
    · definability
    apply Bounding.HierarchySymbol.DefinableRel₄.comp this <;> definability
  exact (finite_comprehension₁! a ⟨s, fun _ h => lt_of_mem h.1⟩).exists

theorem Segment.mem (u : Segment t x d) (z : Labels s) : z.val ∈ d ↔ t.table.le z x :=
  (u z).trans ((and_iff_right z.property).trans (t.rep.le z x))

theorem Segment.lt (u : Segment t x d) (v : Segment t y d') (xy : t.table.lt x y) :
    d < d' := by
  have sub : d ⊆ d' := by
    intro z hz
    let a : Labels s := ⟨z,((u z).mp hz).1⟩
    exact (v.mem a).mpr (t.table.le_trans ((u.mem a).mp hz) (t.table.le_of_lt xy))
  apply lt_of_le_of_ne (le_of_subset sub)
  intro eq
  have yy := (v.mem y).mpr (t.table.le_refl y)
  rw [← eq] at yy
  exact xy ((u.mem y).mp yy)

theorem Segment.bound (u : Segment t x d) (live : x ≠ t.table.e) : d < s := by
  have top : Segment t t.table.e s := by
    intro z
    exact ⟨fun hz => ⟨hz,(t.rep.le ⟨z,hz⟩ t.table.e).mpr (t.table.le_e _)⟩, And.left⟩
  exact u.lt top ((t.table.lt_e_iff _).mpr live)

end Bottom

open Bottom

/-- The index is bounded by the code of the level at that position.
We induct on a formula about the fixed path array, with internal indices. -/
theorem Path.index_le_segment (p : Path t h l C) :
    ∀ i ≤ l, ∀ d, Segment t (coord t (zget C i) h) d → i ≤ d := by
  refine Descent.induction ?_ (by simp) ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Segment t)
      · apply DefinableFunction₂.comp (F := coord t)
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        · infer_instance
      · infer_instance
    apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  intro i ih hi d v
  obtain ⟨a,u⟩ := segment_exists t (point t (zget C i) h)
  have edge := p.2 i (i+1) (lt_add_one _) hi
  exact lt_iff_succ_le.mp (lt_of_le_of_lt (ih ((lt_add_one i).le.trans hi) a u)
    (u.lt (y := point t (zget C (i+1)) h) v (edge.sep le_rfl le_rfl)))

theorem Chain.length_lt_carrier_code (c : Chain t h l S U) : l < s := by
  obtain ⟨C,p,rfl,rfl⟩ := c
  obtain ⟨d,u⟩ := segment_exists t (point t (zget C l) h)
  exact lt_of_le_of_lt (p.index_le_segment l le_rfl d u) (u.bound (p.1 l le_rfl).visible)

theorem Present.bound {v : V} (p : Present t H B v n) : n < s := by
  obtain ⟨_,c,_⟩ := p
  exact c.length_lt_carrier_code

/-- The domain of bottom numbers is an internally finite initial segment,
including at times where no number is present. -/
theorem present_cut (t : Valid q g e s) (H B : V) (y : Labels s) :
    ∃ k ≤ s, ∀ n, Present t H B y n ↔ n < k := by
  have first : ∀ m : V, Present t H B y m ∨
      ∃ k ≤ m, ¬Present t H B y k ∧ ∀ n < k, Present t H B y n := by
    refine Descent.induction ?_ ?_ ?_
    · apply Definable.or
      · apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
      apply Definable.exs
      apply Definable.and
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply Definable.and
      · apply Definable.not
        apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
      apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
    · by_cases p : Present t H B y 0
      · exact .inl p
      · exact .inr ⟨0,le_rfl,p,by simp⟩
    intro m ih
    rcases ih with old | ⟨k,km,stop,past⟩
    · by_cases p : Present t H B y (m+1)
      · exact .inl p
      · exact .inr ⟨m+1,le_rfl,p,fun _ lt => old.down (lt_succ_iff_le.mp lt)⟩
    exact .inr ⟨k,km.trans (lt_add_one m).le,stop,past⟩
  obtain ⟨k,ks,stop,past⟩ := (first s).resolve_left (fun p => (_root_.lt_irrefl s) p.bound)
  exact ⟨k,ks,fun n => ⟨fun p => lt_of_not_ge fun h => stop (p.down h),past n⟩⟩

theorem Available.zero_present (a : Available t H h B S) (base : Column t H B) :
    Present t H B (coord t S 0) 0 := by
  exact (present_iff t H B 0 (point t S 0)).mpr
    ⟨B,.nil (base.truncate tsub_le_self),t.table.lt_of_le_of_lt
      (base.mono tsub_le_self le_rfl) a.start⟩

/-- A successor is already available at the first point of the next
full-height column. The support chain itself need not use admissible words. -/
theorem Available.next_present (a : Available t (h+1) (h+1) B S)
    (edge : Edge t (h+1) S U) (p : Present t (h+1) B (coord t S 0) n) :
    Present t (h+1) B (coord t U 0) (n+1) :=
  (a.successor p).mono (y := point t S (h+1)) (y' := point t U 0) (t.table.le_of_lt edge.gap)

end Cardinals.Triples.Code.Internal
end
