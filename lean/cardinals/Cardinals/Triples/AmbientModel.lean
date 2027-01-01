module

public import Cardinals.Triples.AmbientLift

/-!
# Joint construction of the three structures with arbitrary proof budgets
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

theorem ambient_model (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (l s : V) :
    ∃ M ≥ l, ∃ b, ∃ P : V → Prop, ∃ G H : V → V → V → Prop,
      ArithmeticModel M s b P G ∧
      ∃ K : Interior P s (s+1) (s+1+1) b, K.Interpretation l H ∧
      (K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ (K.Wide↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧
      ∃ _ : K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
      ∃ w : K.Wide, ∃ d : K.system.world.Sets, AmbientPair K.into (fun t => t.val) w d := by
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
  obtain ⟨u,hk,sepBud⟩ := budgets k
  obtain ⟨J,outer⟩ := outer_budget k
  obtain ⟨U,ambient⟩ := C.table J
  obtain ⟨v,wrap⟩ := wrapper_budget C U
  let costA := (U+J)+v+(withRow C qqVerum+1)+u
  let L := T+(N+1)+F₀+j+costA
  obtain ⟨M,hm,b,P,_,A,_,raw,_,K,_,sep,_,repl⟩ := model_with_schemes f L s
  obtain ⟨B,data,sat,mb⟩ := A.origin
  have lm := (lt_add_one L).le.trans hm
  have lb := lm.trans mb
  have pl : T+(N+1)+F₀+j ≤ L := le_self_add
  have fl : F₀ ≤ L := le_add_self.trans (le_self_add.trans pl)
  have lim : limitTest+1 ≤ L := le_self_add.trans (le_self_add.trans fl)
  have range : rangeCode+(1+1) ≤ M := le_add_self.trans (le_self_add.trans (fl.trans lm))
  have cost : rowCode C+1 ≤ B := le_add_self.trans (fl.trans lb)
  have tm : T+(N+1) ≤ M := le_self_add.trans (le_self_add.trans (pl.trans lm))
  have big := tm.trans mb
  have sp : K.Separates j := by
    rintro R ⟨u,hu,h⟩
    exact sep R ⟨u,hu.trans (le_add_self.trans pl),h⟩
  have rp : K.Replaces j := by
    rintro R ⟨u,hu,h⟩
    exact repl R ⟨u,hu.trans (le_add_self.trans pl),h⟩
  have R := K.interpret (C := C) tab sat big hg room (le_add_self.trans (pl.trans lb)) sp rp
  have zf := R.standard_zf (fun i => (large i).trans (le_self_add.trans le_self_add)) qn (valid R)
  have el := K.elementary tab sat big data.agreement openRoom large
  have rows := K.rows_below sat (A.range_rows range) data.filter raw
    ((lt_add_one _).le.trans lim) (lim.trans lb)
  have ln : l ≤ N := le_add_self.trans qn
  have nm : N ≤ M := le_self_add.trans (le_add_self.trans tm)
  have am : costA ≤ M := le_add_self.trans lm
  have um : u ≤ M := le_add_self.trans am
  have ab := am.trans mb
  have tb : withRow C qqVerum+1 ≤ B := le_add_self.trans (le_self_add.trans ab)
  have vb : v ≤ B := le_add_self.trans (le_self_add.trans (le_self_add.trans ab))
  have ub : U+J ≤ B := le_self_add.trans (le_self_add.trans (le_self_add.trans ab))
  obtain ⟨⟨x,xd,hx⟩,y,hy⟩ := two_rows C sat data.agreement K.region cost tb rows
  have tw := region_twins ambient sat ub data.agreement (fun i hi => (wrap i hi).trans vb)
    outer K.system.world K.arithmetic hx hy (K.region.numbers 0 zero_le) large
  have z : K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := by
    apply models_theory_iff.mpr
    rintro φ (basic | sp)
    · exact models_theory_iff.mp A.model.basic _ basic
    have bd : (⌜φ⌝ : V) ≤ k := by
      rw [Sentence.quote_eq_encode]
      exact large _
    obtain ⟨t,⟨sf,cl⟩,r,h⟩ := sepBud _ bd (Theory.quote_mem_axiomClass sp)
    have size := bd.trans ((lt_add_one _).le.trans (hk.trans um))
    exact (A.model.truth.sentence A.system.world φ size 0).mp
      (A.model.truth.close cl (by rwa [add_zero]) (h.trans um)
        (A.model.body sf (r.trans um) (h.trans um)) 0)
  have wide := K.wide_zf el zf
  have : K.Wide↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset wide Set.subset_union_left
  have : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset zf Set.subset_union_left
  exact ⟨M,ln.trans nm,b,P,_,_,A,K,R.restrict_bound ln,zf,wide,z,K.build_pair el xd hx hy tw⟩

theorem ambient_models (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k)
    (S : Finset SetTheorySentence) (extra : ∀ σ ∈ S, AmbientConsequence σ) :
    ExtensionModels S V := by
  intro l s
  obtain ⟨M,bm,b,P,G,H,A,K,R,zf,wide,z,w,t,pair⟩ := ambient_model f large l s
  refine ⟨M,bm,b,P,G,H,A,K,R,?_⟩
  intro σ hσ
  have eq : (K.Sets↓[ℒₛₑₜ] ⊧ σ) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ σ) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary σ ![]
  exact eq.mpr (extra σ hσ K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair)

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
