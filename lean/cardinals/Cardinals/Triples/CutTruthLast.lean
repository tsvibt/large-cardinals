module

public import Cardinals.Triples.CutTruthModel
public import Cardinals.Triples.LabelPresent

/-!
# Each numerical cut has a last element and can gain a successor
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

/-- The bound from the label enumeration only uses the first three
entries of its own world code. -/
theorem number_bound {g a s B H : M} (t : Valid false g a s)
    (seen : Present t H B x n) (hx : x ∈ s) : n ≤ s := by
  have pack : ∃ u : M, LabelsPA.graph u = g ∧ LabelsPA.unit u = a ∧ LabelsPA.carrier u = s := by
    refine ⟨⟪g,a,s,(0 : M)⟫,?_⟩
    simp [LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier]
  obtain ⟨u,rfl,rfl,rfl⟩ := pack
  exact LabelsPA.Ground.present_bound (w := u) t seen hx

theorem zero_here (t : Good w) (av : Active t S) : here w S 0 := by
  apply (here_iff t).mpr
  apply (present_iff t (π₁ w) (base w) 0 (point t S 0)).mpr
  exact ⟨base w,.nil (av.edge.source.truncate tsub_le_self),av.edge.sep tsub_le_self zero_le⟩

theorem last_value (cap : Space h l w S) :
    ∃ n, here w S n ∧ ¬here w S (n+1) := by
  obtain ⟨_,t,av,_⟩ := space_iff.mp cap
  have := here_def (M := M)
  have ar : ℒₒᵣ-predicate[M] (fun i => ¬here w S i) := by
    apply Definable.not
    apply DefinableRel₃.comp (P := here) <;> infer_instance
  have miss : ¬here w S (carrier w+1) := by
    intro seen
    exact (lt_add_one (carrier w)).not_ge
      (number_bound t ((here_iff t).mp seen) (point t S 0).property)
  obtain ⟨k,bad,prior⟩ := least_arith ar ⟨_,miss⟩
  rcases zero_or_succ k with rfl | ⟨n,rfl⟩
  · exact (bad (zero_here t av)).elim
  exact ⟨n,Classical.byContradiction (prior n (lt_add_one _)),bad⟩

theorem advance_number {g a s B H : M} {t : Valid false g a s}
    (av : Available t H H B S) (pos : 0 < H) (step : Edge t H S U)
    (seen : Present t H B (coord t S 0) n) : Present t H B (coord t U 0) (n+1) := by
  rcases zero_or_succ H with rfl | ⟨r,rfl⟩
  · exact (_root_.lt_irrefl _ pos).elim
  exact Present.mono (y := point t S (r+1)) (y' := point t U 0)
    (av.successor seen) (t.table.le_of_lt step.gap)

theorem gains (t : Good w) (av : Active t S) (pos : 0 < π₁ w)
    (step : Edge t (π₁ w) S U) (seen : here w S n) : here w U (n+1) :=
  (here_iff t).mpr (advance_number av pos step ((here_iff t).mp seen))

end Cardinals.Triples.Selection.CutTruth
end
