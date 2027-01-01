module

public import Cardinals.Triples.AmbientModel
public import Cardinals.Triples.AmbientSize
public import Cardinals.Triples.ExtensionAmbient

/-! Arithmetic reflection for finite consequences of the ambient comparison -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

theorem f_implies_ambient_reflection (S : Finset SetTheorySentence)
    (h : ∀ σ ∈ S, AmbientConsequence σ) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S :=
  extension_criterion S fun _ _ _ _ big f => ambient_models f big S h

theorem ambient_reflection_of_triples (S : Finset SetTheorySentence)
    (h : ∀ σ ∈ S, AmbientConsequence σ)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (extendZF S) :=
  (extensionReflection_iff S).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance (f_implies_ambient_reflection S h))) (F_iff.mpr f))

/-- The two elementary regions in a *single* ambient structure. -/
theorem ambient_pair_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (U W Q : Type) (_ : SetStructure U) (_ : SetStructure W) (_ : SetStructure Q)
      (_ : Nonempty U) (_ : Nonempty W) (_ : Nonempty Q)
      (_ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (_ : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (_ : Q↓[ℒₛₑₜ] ⊧* 𝗭)
      (j : U → W) (i : W → Q) (w : W) (D : Q), AmbientPair j i w D := by
  have pa : ℕ↓[ℒₒᵣ] ⊧* insert F 𝗣𝗔 :=
    Semantics.ModelsSet.insert_iff.mpr ⟨F_iff.mpr f,inferInstance⟩
  obtain ⟨B,_,_,model,k,large⟩ := Unbounded.extend pa (Set.subset_insert _ _)
  obtain ⟨_,_,_,_,_,_,_,K,_,zf,wide,z,w,D,pair⟩ :=
    ambient_model (Semantics.ModelsSet.insert_iff.mp model).1 large 0 0
  exact ⟨K.Sets,K.Wide,K.system.world.Sets,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,zf,wide,z,K.into,(fun u => u.val),w,D,pair⟩

open TwinRegions

/-- All conclusions use one κ and λ. All inequalities, power sets and
function codes here are those of the same model of Zermelo theory. -/
theorem indiscernibles_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (Q : Type) (_ : SetStructure Q) (_ : Nonempty Q) (_ : Q↓[ℒₛₑₜ] ⊧* 𝗭)
      (A D κ μ : Q), TwinRegions A D ∧ κ = height A ∧ μ = height D ∧
      Huge.UncountableCardinal κ ∧ κ ∈ μ ∧ IsOrdinal μ ∧ Cardinals.Twins κ μ ∧
      (∀ X ∈ A, ¬CardLE κ X ∧ ∀ f, ¬Height.Onto f X κ) ∧
      (∀ α ∈ κ, ¬CardLE κ (℘ α)) ∧
      (∀ α ∈ κ, ∀ p ∈ κ, ∀ f ∈ κ ^ α, Cardinals.Twins.Chosen κ p f →
        ∃ d ∈ κ, ∀ x ∈ α, f ‘ x ∈ d) ∧
      ∀ L : Cardinals.Twins.ClassOrder Q,
        L.Through κ κ ∧ ∀ C : Q, L.Certified C → Iteration.Club κ C →
          ∀ a ∈ κ, ∃ t ∈ C, a ∈ t ∧ L.Through t t := by
  obtain ⟨_,_,Q,_,_,_,_,_,_,_,_,_,_,i,w,D,p⟩ := ambient_pair_of_triples f
  have h := p.regions
  have := h.ordinal
  have ord : IsOrdinal (height D) := by
    have e := h.indiscernible IsOrdinal.dfn ![] (fun t => Fin.elim0 t)
    simpa using e.mp (by simpa)
  exact ⟨Q,inferInstance,inferInstance,inferInstance,i w,D,_,_,h,rfl,rfl,h.uncountable,
    h.lt,ord,h.indiscernible,fun _ hx => ⟨h.no_injection hx,h.no_onto hx⟩,
    fun _ ha => h.no_injection (h.power _ (mem_height.mp ha).1),
    fun _ ha _ hp _ hf cf => h.indiscernible.bounded h.lt hp ha cf hf,
    fun L => ⟨h.through_height L,fun _ => h.club_diagonal L⟩⟩

end Cardinals.Triples
end
