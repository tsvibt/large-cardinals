module

public import Cardinals.Triples.ConstructZFC
public import Cardinals.Triples.ConstructArithmetic

/-! Arithmetic reflection for ZFC with arbitrarily large Mahlo cardinals. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
set_option maxHeartbeats 3500000

namespace Construct

/-- The PA sentence uses one additional first-order axiom about
outputs of the fixed enumeration. -/
theorem pa_reflection : 𝗣𝗔 ⊢ F 🡒 extensionReflection {premise} :=
  f_implies_sequence_reflection uniform_enumeration

def Interpreted (T : SetTheory) : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    V↓[ℒₛₑₜ] ⊧ premise → (Inner V)↓[ℒₛₑₜ] ⊧* T

/-- The ambient theory proves every arithmetic consequence of the
inner theory. Completeness here is external, one derivation at a time. -/
theorem Interpreted.transfer {T : SetTheory} (h : Interpreted T) (σ : ArithmeticSentence)
    (der : T ⊢ Omega.translation.translate σ) :
    extendZF {premise} ⊢ Omega.translation.translate σ := by
  have sub : 𝗭𝗙 ⊆ extendZF {premise} := Set.subset_union_left
  let : 𝗘𝗤 ℒₛₑₜ ⪯ extendZF {premise} := Entailment.weakerThan_iff.mpr fun h =>
    Entailment.Axiomatized.weakening sub (Entailment.WeakerThan.pbl h)
  apply SetTheory.complete.{0}
  intro V _ _ model
  have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := Semantics.ModelsSet.of_subset model sub
  have ax : V↓[ℒₛₑₜ] ⊧ premise :=
    models_theory_iff.mp model _ (Or.inr (Finset.mem_singleton_self _))
  have := inner_zfc V
  exact ((inner_class V).arithmetic_iff σ).mp (models_of_provable (h V ax) der)

theorem Interpreted.reflects {T : SetTheory} (h : Interpreted T)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ S : Table (Fin k) 3, ∃ p : Fin n → Fin k, S.IsF p) :
    ArithmeticReflection T := by
  have r := (extensionReflection_iff {premise}).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance pa_reflection)) (F_iff.mpr f))
  exact fun σ hs der => r σ hs (h.transfer σ der)

theorem Interpreted.satisfiable {T : SetTheory} (h : Interpreted T)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ S : Table (Fin k) 3, ∃ p : Fin n → Fin k, S.IsF p) :
    Satisfiable T := by
  obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
  exact satisfiable_intro (Inner W)
    (h W (SequenceReflection.consequence uniform_enumeration U W Q j i w D a))

end Construct

open Construct

def mahloTheory : SetTheory := insert mahloAssertion 𝗭𝗙𝗖

theorem mahlo_interpreted : Interpreted mahloTheory := fun V _ _ _ => inner_mahlo V

theorem mahlo_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection mahloTheory :=
  mahlo_interpreted.reflects f

theorem mahlo_satisfiable_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable mahloTheory :=
  mahlo_interpreted.satisfiable f

theorem zfc_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection 𝗭𝗙𝗖 :=
  fun σ hs der => mahlo_reflection_of_triples f σ hs
    (Entailment.Axiomatized.weakening (Set.subset_insert _ _) der)

end Cardinals.Triples
end
