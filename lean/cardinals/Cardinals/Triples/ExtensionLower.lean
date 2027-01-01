module

public import Cardinals.Triples.ExtensionCriterion

/-!
# Reflection for every fixed finite family of consequences of coded pairs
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- Restrict the budget and retain the same domain and predicate. -/
theorem Interior.Interpretation.restrict_bound {P : V → Prop} {H : V → V → V → Prop}
    {K : Interior P s a d b} (R : K.Interpretation N H) (lt : l ≤ N) :
    K.Interpretation l H := by
  refine ⟨R.domain,?_,fun c sf bd => R.separate c sf (bd.trans lt),
    fun c sf bd => R.replace c sf (bd.trans lt)⟩
  have t := R.truth
  exact ⟨t.defined,fun _ _ _ _ _ hr hv h => t.rel _ _ _ _ _ hr hv (h.trans lt),
    fun _ _ _ _ _ hr hv h => t.nrel _ _ _ _ _ hr hv (h.trans lt),
    fun _ _ h => t.top _ _ (h.trans lt),fun _ _ h => t.bot _ _ (h.trans lt),
    fun _ _ _ _ h => t.conj _ _ _ _ (h.trans lt),fun _ _ _ _ h => t.disj _ _ _ _ (h.trans lt),
    fun _ _ _ h => t.all _ _ _ (h.trans lt),fun _ _ _ h => t.exs _ _ _ (h.trans lt)⟩

/-- Retain the numerical interpretation on the ambient quotient while
constructing the two marked regions at any requested proof budget. -/
theorem extension_models (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k)
    (S : Finset SetTheorySentence) (extra : ∀ σ ∈ S, PairConsequence σ) :
    ExtensionModels S V := by
  intro l s
  obtain ⟨r,reopen⟩ := reopen_budget k
  obtain ⟨N,hn,valid⟩ := Interior.axiom_budget (k+r+l)
  have qn := (lt_add_one _).le.trans hn
  have openRoom := reopen N (le_add_self.trans (le_self_add.trans qn))
  obtain ⟨C⟩ := templates_exist (V := V)
  obtain ⟨T,tab⟩ := C.restricted.table (N+1)
  change InnerTable C N T at tab
  obtain ⟨g,hg⟩ := output_test (V := V)
  obtain ⟨j,room⟩ := code_room T g
  let F₀ := (limitTest+1)+(rangeCode+(1+1))+(rowCode C+1)
  let L := T+(N+1)+F₀+j
  obtain ⟨M,hm,b,P,_,A,_,raw,_,K,_,sep,_,repl⟩ := model_with_schemes f L s
  obtain ⟨B,data,sat,mb⟩ := A.origin
  have lm := (lt_add_one L).le.trans hm
  have lb := lm.trans mb
  have fl : F₀ ≤ L := le_add_self.trans le_self_add
  have lim : limitTest+1 ≤ L := le_self_add.trans (le_self_add.trans fl)
  have range : rangeCode+(1+1) ≤ M := le_add_self.trans (le_self_add.trans (fl.trans lm))
  have cost : rowCode C+1 ≤ B := le_add_self.trans (fl.trans lb)
  have tm : T+(N+1) ≤ M := le_self_add.trans (le_self_add.trans lm)
  have big := tm.trans mb
  have sp : K.Separates j := by
    rintro R ⟨u,hu,h⟩
    exact sep R ⟨u,hu.trans le_add_self,h⟩
  have rp : K.Replaces j := by
    rintro R ⟨u,hu,h⟩
    exact repl R ⟨u,hu.trans le_add_self,h⟩
  have R := K.interpret (C := C) tab sat big hg room (le_add_self.trans lb) sp rp
  have zf := R.standard_zf (fun i => (large i).trans (le_self_add.trans le_self_add)) qn (valid R)
  have el := K.elementary tab sat big data.agreement openRoom large
  have rows := K.rows_below sat (A.range_rows range) data.filter raw
    ((lt_add_one _).le.trans lim) (lim.trans lb)
  obtain ⟨w,code⟩ := K.range_set C sat data.agreement cost rows
  have wide := K.wide_zf el zf
  have : K.Wide↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset wide Set.subset_union_left
  have pair : CodedPair K.into w :=
    ⟨el,K.into_transitive,K.into_subsets,code,fun h => mem_irrefl w ((code w).mpr h)⟩
  have ln : l ≤ N := le_add_self.trans qn
  have nm : N ≤ M := le_self_add.trans (le_add_self.trans tm)
  refine ⟨M,ln.trans nm,b,P,_,_,A,K,R.restrict_bound ln,?_⟩
  intro σ hσ
  have eq : (K.Sets↓[ℒₛₑₜ] ⊧ σ) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ σ) := by
    simpa [Matrix.empty_eq] using el σ ![]
  exact eq.mpr (extra σ hσ K.Sets K.Wide K.into w pair)

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

theorem f_implies_extension_reflection (S : Finset SetTheorySentence)
    (h : ∀ σ ∈ S, PairConsequence σ) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S :=
  extension_criterion S fun _ _ _ _ big f => extension_models f big S h

theorem extension_reflection_of_triples (S : Finset SetTheorySentence)
    (h : ∀ σ ∈ S, PairConsequence σ)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (extendZF S) :=
  (extensionReflection_iff S).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance (f_implies_extension_reflection S h))) (F_iff.mpr f))

end Cardinals.Triples
end
