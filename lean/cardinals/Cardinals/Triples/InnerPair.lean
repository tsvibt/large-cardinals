module

public import Cardinals.Triples.InnerRange
public import Cardinals.Triples.NumUnbounded

/-!
# A proper elementary pair of ZF models from the finite table principle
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

namespace Profile.Bottom

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- The same pair also agrees on internally coded formulas of arity
and complexity within k, for every old assignment. -/
theorem elementary_regions (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (s : V) :
    ∃ b, ∃ P : V → Prop, ∃ K : Interior P s (s+1) (s+1+1) b,
      (K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ (K.Wide↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ Cardinals.Elementary K.into ∧
      (∃ w : K.Wide, ∀ v : K.Wide, v ∈ w ↔ ∃ u, K.into u = v) ∧
      ∃ N ≥ k, ∃ H G : V → V → V → Prop, K.Interpretation N H ∧
        Truth N (interp P 1) G (Inside P (s+1+1)) ∧
        ∀ n c I, IsSemisentence ℒₛₑₜ n c → c+n ≤ k → OldArgs P (s+1) I → (H c n I ↔ G c n I) := by
  obtain ⟨r,reopen⟩ := reopen_budget k
  obtain ⟨N,hn,valid⟩ := Interior.axiom_budget (k+r)
  have qn := (lt_add_one _).le.trans hn
  have openRoom := reopen N (le_add_self.trans qn)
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
  have big : T+(N+1) ≤ B := le_self_add.trans (le_self_add.trans lb)
  have sp : K.Separates j := by
    rintro R ⟨u,hu,h⟩
    exact sep R ⟨u,hu.trans le_add_self,h⟩
  have rp : K.Replaces j := by
    rintro R ⟨u,hu,h⟩
    exact repl R ⟨u,hu.trans le_add_self,h⟩
  have R := K.interpret (C := C) tab sat big hg room (le_add_self.trans lb) sp rp
  have zf := R.standard_zf (fun i => (large i).trans le_self_add) qn (valid R)
  have el := K.elementary tab sat big data.agreement openRoom large
  have rows := K.rows_below sat (A.range_rows range) data.filter raw
    ((lt_add_one _).le.trans lim) (lim.trans lb)
  exact ⟨b,P,K,zf,K.wide_zf el zf,el,K.range_set C sat data.agreement cost rows,
    N,openRoom.1,_,_,R,tab.truth sat big (s+1+1),
    fun _ _ _ sf bd old => tab.compare sat big data.agreement openRoom sf bd old⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

/-- A transitive, subset-closed elementary range coded by a set of the
target. The two membership structures may be externally ill-founded. -/
theorem elementary_pair_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (U W : Type) (_ : SetStructure U) (_ : SetStructure W) (_ : Nonempty U) (_ : Nonempty W),
      (U↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ (W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ ∃ j : U → W, Elementary j ∧
      (∀ u v, v ∈ j u → ∃ z, j z = v) ∧ (∀ u v, v ⊆ j u → ∃ z, j z = v) ∧
      ∃ w : W, (∀ v : W, v ∈ w ↔ ∃ u, j u = v) ∧ ¬∃ u, j u = w := by
  have pa : ℕ↓[ℒₒᵣ] ⊧* insert F 𝗣𝗔 :=
    Semantics.ModelsSet.insert_iff.mpr ⟨F_iff.mpr f,inferInstance⟩
  obtain ⟨B,_,_,model,k,large⟩ := Unbounded.extend pa (Set.subset_insert _ _)
  obtain ⟨_,_,K,zf,wide,el,⟨w,code⟩,_⟩ :=
    elementary_regions (Semantics.ModelsSet.insert_iff.mp model).1 large 0
  have : K.Wide↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset wide Set.subset_union_left
  exact ⟨K.Sets,K.Wide,inferInstance,inferInstance,inferInstance,inferInstance,
    zf,wide,K.into,el,K.into_transitive,K.into_subsets,w,code,
    fun h => mem_irrefl w ((code w).mpr h)⟩

end Cardinals.Triples
end
