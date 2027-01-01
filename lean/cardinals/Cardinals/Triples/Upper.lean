module

public import Cardinals.Triples.Standard
public import Cardinals.Triples.Huge

/-!
# The precise remaining set-theoretic obligation

Work directly with the internal natural numbers. The arithmetic structure
used by the graph codes and the one from the interpretation agree.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples
open Cardinals.Omega

def twoHuge : SetTheory := insert H2 𝗭𝗙𝗖

theorem base_subset : 𝗭𝗙𝗖 ⊆ twoHuge := Set.subset_insert _ _

namespace Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The operations of the interpretation, packaged for the arithmetic library. -/
scoped instance numbers : ORingStructure (translation.Model V) where
  zero := (@Semiterm.Operator.Zero.zero ℒₒᵣ _).val ![]
  one := (@Semiterm.Operator.One.one ℒₒᵣ _).val ![]
  add a b := (@Semiterm.Operator.Add.add ℒₒᵣ _).val ![a,b]
  mul a b := (@Semiterm.Operator.Mul.mul ℒₒᵣ _).val ![a,b]
  lt a b := (@Semiformula.Operator.LT.lt ℒₒᵣ _).val ![a,b]

section
local instance (priority := high) : Tarski.Structure ℒₒᵣ (translation.Model V) :=
  DirectTranslation.Model.struc translation V
theorem same : DirectTranslation.Model.struc translation V = standardModel (translation.Model V) :=
  standardModel_unique' _ (DirectTranslation.Model.struc translation V)
    ⟨rfl⟩ ⟨rfl⟩ ⟨fun _ _ => rfl⟩ ⟨fun _ _ => rfl⟩
    inferInstance ⟨fun _ _ => Iff.rfl⟩

end

scoped instance pa :
    (@Language.str (translation.Model V) _ ℒₒᵣ (standardModel _)) ⊧* 𝗣𝗔 := by
  rw [← same]
  exact Omega.Internal.models_pa

def Realizes (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (q : Bool) : Prop :=
  ∀ n : translation.Model V, ∃ w, Code.Check q n w

theorem realizes_iff (q : Bool) :
    (V↓[ℒₛₑₜ] ⊧ translation.translate (Code.presentation q).sentence) ↔ Realizes V q := by
  rw [DirectTranslation.Model.translate_iff, same]
  exact Code.sentence_iff (V := translation.Model V) q

end Internal

/-- This quantifies over all models, including models with nonstandard ω.
The countable-language completeness theorem allows Type 0. -/
theorem upper_iff (q : Bool) :
    Upper (Code.presentation q) twoHuge ↔
      ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
        ∀ k l n U : V, Huge.Witness k l n U → Internal.Realizes V q := by
  constructor
  · intro d V _ _ _ k l n U w
    apply (Internal.realizes_iff q).mp
    have ht : V↓[ℒₛₑₜ] ⊧* twoHuge :=
      Semantics.ModelsSet.insert_iff.mpr ⟨(models_H2_iff V).mpr ⟨k,l,n,U,w⟩, inferInstance⟩
    exact models_of_provable ht d
  · intro f
    let : 𝗘𝗤 ℒₛₑₜ ⪯ twoHuge := Entailment.weakerThan_iff.mpr fun h =>
      Entailment.Axiomatized.weakening base_subset (Entailment.WeakerThan.pbl h)
    apply SetTheory.complete.{0}
    intro V _ _ ht
    obtain ⟨h2,base⟩ := Semantics.ModelsSet.insert_iff.mp ht
    let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := base
    obtain ⟨k,l,n,U,w⟩ := (models_H2_iff V).mp h2
    exact (Internal.realizes_iff q).mpr (f V k l n U w)

/-- Sufficient task for the 2-huge proof. No arithmetic soundness assumption. -/
theorem upper_of_internal_Q
    (build : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l n U : V, Huge.Witness k l n U → Internal.Realizes V true) :
    twoHuge ⊢ translation.translate F :=
  upper_of_q base_subset ((upper_iff true).mpr build)

universe u v w

/-- The external extraction and the arithmetic cut compose on standard inputs. -/
theorem FilterFamily.realizes_F {β : Type v} [LinearOrder β]
    {ι : Type w} {X : ι → Type u}
    (G : FilterFamily ι X) (i : ι) (A : FilterAction (G.e i) (G.op i) β)
    (cuts : A.HasCuts) {α' γ : Type*} [LinearOrder γ]
    {e' : α'} {op' : α' → α' → α'} {B : FilterAction e' op' γ}
    {p : β → γ} {a b c : β} {d : γ}
    (P : FilterAction.Padding A B p)
    (ab : a < b) (bc : b < c) (ct : c < A.marker)
    (cd : p c < d) (dt : d < B.marker)
    (last : ∃ z, B.Window z (p a) (p b) (p c) d)
    (reflect : ∀ r, B.Ends r (p b) (p c) d → A.Ends r a b c) :
    ℕ↓[ℒₒᵣ] ⊧ F := by
  apply F_iff.mpr
  intro n
  exact cut_witness n (G.extract_of_reflection i A cuts P ab bc ct cd dt last reflect (n+3))

end Cardinals.Triples
end
