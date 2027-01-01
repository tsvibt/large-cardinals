module

public import Cardinals.Triples.TreeAdmission
public import Cardinals.Triples.TreeCardUpper

/-!
# The two-huge upper bound for full-domain triples

H2 is the single measure sentence of Cardinals.Triples.Huge. The two
derivations use arithmetic interpreted on internal ω. Standardness enters
only in the separate corollary about ordinary finite tables.
-/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Trees

theorem local_tree_comparison : LocalTreeComparison := by
  intro V _ _ _ k l d U H E f t ht _ member eq
  exact H.level_eq f ht eq member

/-- For every internal width including the last one, the old family
in the target consists of exactly the original labels. -/
theorem Huge.Witness.same_families
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l d U E : V} (H : Huge.Witness k l d U) (f : Forest (succ (succ d)) E Interaction) :
    H.SameFamilies E :=
  H.same_of_local f (fun _ ht _ member eq => H.level_eq f ht eq member)

/-- The exponent-four, quadruple version. -/
theorem twoHuge_proves_Q : twoHuge ⊢ Omega.translation.translate Q :=
  upper_Q_of_local_tree_comparison local_tree_comparison

/-- The exponent-three, full-domain version. -/
theorem twoHuge_proves_F : twoHuge ⊢ Omega.translation.translate F :=
  upper_of_q base_subset twoHuge_proves_Q

/-- The measure assumption can also be placed inside the sentence. -/
theorem zfc_H2_implies_F : 𝗭𝗙𝗖 ⊢ H2 🡒 Omega.translation.translate F := by
  apply SetTheory.complete.{0}
  intro V _ _ z
  apply Semantics.Imp.models_imply.mpr
  intro h
  have m : V↓[ℒₛₑₜ] ⊧* twoHuge := Semantics.ModelsSet.insert_iff.mpr ⟨h,z⟩
  exact models_of_provable m twoHuge_proves_F

/-- For a membership model with standard natural numbers the derivation
gives tables over ordinary finite types, with no set-theoretic structure
in the conclusion. -/
theorem finite_tables_of_twoHuge
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l d U : V} (H : Huge.Witness k l d U) (std : Omega.Standard V) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ T : Table (Fin m) 3, ∃ p : Fin n → Fin m, T.IsF p := by
  have model : V↓[ℒₛₑₜ] ⊧* twoHuge :=
    Semantics.ModelsSet.insert_iff.mpr ⟨(models_H2_iff V).mpr ⟨k,l,d,U,H⟩,inferInstance⟩
  exact F_iff.mp ((Omega.translate_iff std F).mp (models_of_provable model twoHuge_proves_F))

end Cardinals.Triples
end
