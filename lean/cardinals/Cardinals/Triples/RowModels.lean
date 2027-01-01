module

public import Cardinals.Triples.RowReflection
public import Cardinals.Triples.AssignmentLower

/-!
# Zermelo and ZF on the row quotient

Separation uses a single segment. Replacement is obtained under the
two-segment comparison for the translated matrices. Neither conclusion
requires Choice. The last theorem exposes the separate Choice assumption
when using this quotient directly as the target of the F proof checker.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

variable {X C : Type*} {F : Rows X C} {D : Names M} {A : Logic ℒₛₑₜ M}
    {R : M → M → M → Prop}

namespace Rows
namespace Naming
variable (p : F.Naming D R) (h : F.Codes) (a : D.Reads A R)
    {x y z w t u : M} {b c : X}

include h a

theorem valid_sep (cuts : p.Cuts A) {q : M} (hq : q ∈ (𝗦𝗘𝗣).axiomClass) :
    ∀ e, A.sat e q := by
  obtain ⟨v,hv,c⟩ := (sepTest_iff q).mp ((present_iff _ _ sep_mem q).mp hq)
  exact (a.separation hv c).mpr (p.separation h a cuts hv)

theorem valid_repl (filters : p.Filters A) (coll : p.Collection A) {q : M}
    (hq : q ∈ (𝗥𝗘𝗣𝗟).axiomClass) : ∀ e, A.sat e q := by
  obtain ⟨v,hv,c⟩ := (replTest_iff q).mp ((present_iff _ _ repl_mem q).mp hq)
  exact (a.replacement hv c).mpr fun _ => p.replacement h a filters coll hv

variable [Nonempty h.World]

theorem zermelo (B : F.Bottom) (cuts : p.Cuts A) : h.World↓[ℒₛₑₜ] ⊧* 𝗭 := by
  refine Semantics.ModelsSet.union_iff.mpr ⟨B.basic h,models_theory_iff.mpr ?_⟩
  intro φ hp
  apply ((p.presents h).sentence a φ 0).mp
  exact p.valid_sep h a cuts (Theory.quote_mem_axiomClass hp) 0

variable {Y K : Type*} {G : Rows Y K}

theorem zf (B : F.Bottom) (cuts : p.Cuts A) (filters : p.Filters A)
    (j : Cut F G) (comp : j.Compares p A) : h.World↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine Semantics.ModelsSet.union_iff.mpr ⟨p.zermelo h a B cuts,models_theory_iff.mpr ?_⟩
  intro φ hp
  apply ((p.presents h).sentence a φ 0).mp
  exact p.valid_repl h a filters (j.collection p comp) (Theory.quote_mem_axiomClass hp) 0

end Naming

variable {Q : Requests M} {T : Trials M} {J : Compiler ℒₛₑₜ Q T ∅}
    {hs : T.Open ∅} {x d : M}

/-- A direct route when Choice holds on the row quotient. The separate
constructible-universe route would require a new interpretation. -/
theorem obligations (h : F.Codes) (B : F.Bottom) [Nonempty h.World]
    (p : F.Naming D R) (a : D.Reads (J.logic hs) R) (cuts : p.Cuts (J.logic hs))
    (filters : p.Filters (J.logic hs)) (coll : p.Collection (J.logic hs))
    (choice : h.World↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (tasks : letI : h.World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
        (p.presents h).model a (B.basic h) choice (p.schemes h a cuts filters coll)
      Tasks J hs x d (p.presents h) a) :
    Nonempty (Obligations J hs x d) := by
  let _ : h.World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
    (p.presents h).model a (B.basic h) choice (p.schemes h a cuts filters coll)
  exact ⟨tasks.obligations (p.schemes h a cuts filters coll)⟩

end Rows

end Cardinals.Triples.Selection
end
