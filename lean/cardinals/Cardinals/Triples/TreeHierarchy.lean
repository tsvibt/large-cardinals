module

public import Cardinals.Triples.TreeMoves
public import Cardinals.Triples.TreeRow
public import Cardinals.Triples.CollapsedRows

/-!
# The concrete tree hierarchy and the remaining two target statements

There is a legal hierarchy at every source width. For the old trajectories
it suffices to transfer at the *old* width. Padding is performed inside
the target, without assuming uniformity in the choice of transferred rows.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V}

theorem Trees.hierarchy (d : V) [IsOrdinal d] : Nonempty (Internal.Hierarchy row d) := by
  have hs := mem_succ_self (succ d)
  obtain ⟨E,a⟩ := concrete_forest (I := succ (succ d)) IsOrdinal.succ
  obtain ⟨M,ops⟩ := a.operations
  have op := ops.2.2 _ hs
  obtain ⟨c,b,val⟩ := a.moves hs op
  refine ⟨⟨_,E,M,∅,_,c,hs,a.as_family ops,b,?_⟩⟩
  intro x i j k l r
  obtain ⟨hx,run⟩ := (a.realized_iff hs).mp (row_iff.mp r)
  exact a.tracks hs op b val hx run

namespace Huge.Witness
open Trees
variable (H : Witness k l d U)

/-- Copy only the four ordinary points at the same width. -/
def OldRows : Prop :=
  ∀ x a b c t : V, Realized (succ d) x a b c t → H.RowAt row d a b c t

theorem pad_row {a b c t : V} (h : H.RowAt row d a b c t) :
    H.RowAt row (H.J d) a b c t := by
  obtain ⟨D,A,B,C,T,x,e,ea,eb,ec,et,r⟩ := h
  let D' := H.ultra.embed H.well d
  have od' : IsOrdinal D' := ((H.ultra.embed_elementary H.well).ordinal_iff _).mp H.last.1
  have lt : D ∈ D' := by
    change D.val ∈ H.J d
    rw [e]
    exact H.critical_sequence.2.2.2
  have od := IsOrdinal.of_mem lt
  have os : IsOrdinal (succ D') := IsOrdinal.succ
  have sub : succ D ⊆ succ D' := os.transitive _ (WindowInduction.next_mem lt)
  exact ⟨D',A,B,C,T,x,rfl,ea,eb,ec,et,row_iff.mpr ((row_iff.mp r).pad sub)⟩

theorem preserves_of_old (copy : H.OldRows) : H.PreservesRows row := by
  intro x a b c t _ _ _ _ h
  exact H.pad_row (copy _ _ _ _ _ (row_iff.mp h))

end Huge.Witness

/-- The two remaining obligations involve only the collapsed target. -/
theorem upper_of_target_trees
    (build : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, ∀ H : Huge.Witness k l d U,
        H.OldRows ∧ H.RowAt Trees.row (H.J d) k l d (H.J d)) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply upper_of_collapsed_rows Trees.row
  intro V _ _ _ k l d U H
  have od := H.last.1
  obtain ⟨old,new⟩ := build V k l d U H
  exact ⟨Trees.hierarchy d,H.preserves_of_old old,new⟩

end Cardinals.Triples
end
