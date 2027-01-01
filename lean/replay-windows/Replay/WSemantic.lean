module
public import Replay.WCollection
public import Replay.WCountable
public import Replay.WStrong
public import Replay.WClosed

@[expose] public section

/-! A model-theoretic interface for the one external input. This version
does not require a derivation in our calculus, a bound on its depth, or
any assertion about acceptance by the numerical prover. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Logic Product.Family Host Host.Arith Coded

variable {X S : Type} [LinearOrder X] (M : Model X S)

/-- The coded membership relation obeys the eight fixed axioms and
has a Woodin. Separation and Collection apply to all internal predicates
with arbitrary parameters. The frame and satisfaction tables belong
to the set sort, which may be a proper subcollection of all subsets. -/
def realization (b : M.Basic) : Prop :=
  ∃ (r g e v : S) (σ : X → X → X),
    Frame M v e g r σ ∧ Satisfaction M v e ∧
    Sets.Fixed (relation M r) ∧ (∃ δ, Woodin (relation M r) δ) ∧
    Schemes (Coded.initial b) v r σ

variable {M}

/-- Read a coded structure as the two-sorted model sentence. Neither
the fixed axioms nor the schemas are supplied as axiom-test clauses. -/
theorem realizes {b : M.Basic} (h : realization M b) :
    M.eval hasModel [] [] := by
  obtain ⟨r,g,e,v,σ,F,T,Z,hw,U⟩ := h
  apply (model_eval M [] [] nonlogical).mpr
  refine ⟨r,g,e,v,σ,F,T.init,T.reject,?_,T.impl,T.all,fun w i =>
    (F.ed w i w).mpr fun _ _ => rfl⟩
  intro a ha w
  simp only [nonlogical,Sets.axioms,disj_sat] at ha
  rcases ha with (hsep|hcoll)|list
  · obtain ⟨c,rfl⟩ := scheme (Coded.initial b) _ _ hsep
    exact separation_valid (Coded.initial b) F T U c w
  · obtain ⟨c,rfl⟩ := scheme (Coded.initial b) _ _ hcoll
    exact collection_valid (Coded.initial b) F T U c w
  obtain ⟨f,hf,rfl⟩ := (catalog_initial (Coded.initial b) _ _).mp list
  apply (Coded.standard_truth (Coded.initial b) F T f w).mpr
  rcases List.mem_append.mp hf with mem|mem
  · let _ : Nonempty X := ⟨M.ops.base⟩
    exact (Sets.models_fixed _).mpr Z f mem _
  obtain rfl := List.mem_singleton.mp mem
  exact (sentence_eval _ _).mpr hw

/-- Model form of the Koellner–Woodin input for T. In particular
this includes models whose natural numbers are nonstandard. -/
def KWmodels : Prop :=
  ∀ {X S : Type} [LinearOrder X] (M : Model X S) (b : M.Basic),
    Source.Satisfies M Theory → realization M b

theorem semantic_input (kw : KWmodels) : Source.Consequence Theory hasModel := by
  intro X S ord M h
  have b := M.basic_of_axioms (h _ ⟨.arithmetic,rfl⟩ [] [])
    (h _ ⟨.order,rfl⟩ [] []) (h _ ⟨.binary,rfl⟩ [] [])
  exact realizes (kw M b h)

/-- Both versions of the black box enter the same compactness and
nonstandard-soundness argument. -/
theorem semantic_lower (h : Source.Consequence Theory hasModel) :
    PA.Derivable (.imp PA.feedback conW) ∧
    PA.Derivable (.imp PA.feedbackOften conW) ∧
    ∃ d, (RWd d → countable_model) ∧
      (∀ fixed, PA.Derivable (.imp (PA.feedbackAt fixed (max d 50)) conW)) ∧
      (∀ r, ∃ m, PA.Derivable (PA.translate (eventuallyAbove m
        (Width.exclude (max d 50) r refutation)))) := by
  obtain ⟨d,q⟩ := Source.compact h
  have hs := Coded.supported_semantic h
  have hx : Width.ExcludesAt (max d 50) refutation := Coded.exclude_semantic q
  exact ⟨hs.lower,hs.cofinal,d,fixed_model q,PA.feedbackAt_noCode hx,PA.feedbackAt_exclusion hx⟩

theorem lower_of_models (kw : KWmodels) :
    PA.Derivable (.imp PA.feedback conW) :=
  (semantic_lower (semantic_input kw)).1

theorem one_woodin (kw : KWmodels) :
    (∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback ↔ RW) ∧
    (∀ ρ, Fm.raw standard standardBinary.key ρ conW ↔ ¬ Proof theory Infer .bot) ∧
    PA.Derivable (.imp PA.feedback conW) ∧
    (RW → countable_model) :=
  ⟨PA.feedback_standard,conW_standard,lower_of_models kw,model_of_RW (semantic_input kw)⟩

end Replay.Refutation.Hilbert.W
