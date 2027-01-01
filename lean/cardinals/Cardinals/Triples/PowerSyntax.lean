module

public import Cardinals.Triples.PowerLower

/-!
# Uniform codes for ordinary formulas in the predecessor relation
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {α : Type*} {Q G : (V → V → Prop) → (α → V) → Prop}

/-- One code works in every sufficiently large fragment. The map f assigns
each variable its index in the combined bound and free address array. -/
def Written {α : Type*} (Q : (V → V → Prop) → (α → V) → Prop) :=
  ∀ (n : V) (f : α → V), ∃ c k, IsSemiformula ℒₛₑₜ n c ∧ c ≤ k ∧
    ∀ (M : V) (P : V → Prop), k ≤ M → Compositional M P → ∀ I,
      P ⟪c,n,I⟫ ↔ Q (interp P 1) (fun i => zget I (f i))

theorem slot_term (n i : V) : ∃ u, IsSemiterm ℒₛₑₜ n u ∧ position n u = i := by
  rcases lt_or_ge i n with h|h
  · exact ⟨qqBvar i,by simp [h],bound_position n i⟩
  obtain ⟨j,rfl⟩ := le_iff_exists_add.mp h
  exact ⟨qqFvar j,by simp,by rw [free_position,add_comm]⟩

theorem Written.edge (i j : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => E (ρ i) (ρ j)) := by
  intro n f
  obtain ⟨u,hu,eu⟩ := slot_term n (f i)
  obtain ⟨v,hv,ev⟩ := slot_term n (f j)
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) n ?[u,v] := by simp [hu,hv]
  have rel := binary_rel (V := V) (r := 1) (.inr rfl)
  refine ⟨_,qqRel 2 1 ?[u,v]+n,IsSemiformula.rel.mpr ⟨rel,vec⟩,le_self_add,?_⟩
  intro M P h sat I
  simpa only [nth_adjoin_zero,nth_adjoin_one,addrVal,eu,ev] using sat.atoms.rel _ _ _ _ I rel vec h

theorem Written.conj (l : Written Q) (r : Written G) :
    Written (fun E ρ => Q E ρ ∧ G E ρ) := by
  intro n f
  obtain ⟨u,b,hu,_,p⟩ := l n f
  obtain ⟨v,d,hv,_,q⟩ := r n f
  refine ⟨_,qqAnd u v+n+(b+d),IsSemiformula.and.mpr ⟨hu,hv⟩,le_self_add.trans le_self_add,?_⟩
  intro M P h sat I
  exact (sat.booleans.conj _ _ _ _ (le_self_add.trans h) hu hv).trans
    (and_congr (p M P (le_self_add.trans (le_add_self.trans h)) sat I)
      (q M P (le_add_self.trans (le_add_self.trans h)) sat I))

theorem Written.disj (l : Written Q) (r : Written G) :
    Written (fun E ρ => Q E ρ ∨ G E ρ) := by
  intro n f
  obtain ⟨u,b,hu,_,p⟩ := l n f
  obtain ⟨v,d,hv,_,q⟩ := r n f
  refine ⟨_,qqOr u v+n+(b+d),IsSemiformula.or.mpr ⟨hu,hv⟩,le_self_add.trans le_self_add,?_⟩
  intro M P h sat I
  exact (sat.booleans.disj _ _ _ _ (le_self_add.trans h) hu hv).trans
    (or_congr (p M P (le_self_add.trans (le_add_self.trans h)) sat I)
      (q M P (le_add_self.trans (le_add_self.trans h)) sat I))

theorem Written.negative (l : Written Q) : Written (fun E ρ => ¬Q E ρ) := by
  intro n f
  obtain ⟨u,b,hu,_,p⟩ := l n f
  refine ⟨_,neg ℒₛₑₜ u+n+(u+n+b),hu.neg,le_self_add.trans le_self_add,?_⟩
  intro M P h sat I
  exact (sat.dual hu (le_self_add.trans (le_add_self.trans h)) (le_self_add.trans h) I).trans
    (not_congr (p M P (le_add_self.trans (le_add_self.trans h)) sat I))

theorem Written.arrow (l : Written Q) (r : Written G) :
    Written (fun E ρ => Q E ρ → G E ρ) := by
  simpa only [or_iff_not_imp_left,not_not] using l.negative.disj r

theorem Written.both (l : Written Q) (r : Written G) :
    Written (fun E ρ => Q E ρ ↔ G E ρ) := by
  have eq : (fun E ρ => Q E ρ ↔ G E ρ) = (fun E ρ => (Q E ρ → G E ρ) ∧ (G E ρ → Q E ρ)) :=
    funext fun _ => funext fun _ => propext ⟨fun h => ⟨h.mp,h.mpr⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [eq]
  exact (l.arrow r).conj (r.arrow l)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
