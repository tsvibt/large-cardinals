module

public import Cardinals.Triples.StageBoundsInduction

/-!
# Uniform soundness at every arithmetic bound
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- Include the stage budget before compiling the table or choosing the ambient pair. -/
theorem allStages_evaluation (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (D s limit : V) :
    ∃ E : Reflection.Evaluation D,
      (∀ q < D, q ∈ (𝗭𝗙𝗖).axiomClass → ∀ I, E.ok I → E.sat I q) ∧
      (∀ i < limit, ∀ I, E.sat I (StageUnion.code i)) ∧
      ((∀ I, E.ok I → E.sat I (application assertion s)) →
        Reflection.Holds syntaxTests.partialTrue s) := by
  obtain ⟨extraCost,fit⟩ := StageUnion.budget limit
  obtain ⟨reserve,close⟩ := enumerationClosure V
  obtain ⟨u,_,sep⟩ := budgets D
  obtain ⟨v,_,rep⟩ := replacement_budgets D
  obtain ⟨r,shift⟩ := shift_budget D
  let N := extraCost+u+v+(r+1)+application assertion s
  have room := shift N (le_add_self.trans le_self_add)
  have un : u ≤ N := le_add_self.trans <| le_self_add.trans (le_self_add.trans le_self_add)
  have vn : v ≤ N := le_add_self.trans (le_self_add.trans le_self_add)
  obtain ⟨T,tab⟩ := (ops (⌜listedFormula⌝ : V)).table N
  obtain ⟨m,cost⟩ := output_bound listedFormula T
  let B := T+N+m+reserve N T+((⌜listedFormula⌝ : V)+1)
  have big : T+N ≤ B := le_self_add.trans (le_self_add.trans le_self_add)
  have nb : N ≤ B := le_add_self.trans big
  have extra : outputRoom listedFormula T B :=
    fun u hu => (cost u hu).trans (le_add_self.trans (le_self_add.trans le_self_add))
  obtain ⟨M,_,b,P,S,G,A,K,R,zf,wide,z,w,t,pair⟩ := ambient_model f large B s
  have same : (K.Sets↓[ℒₛₑₜ] ⊧ Construct.premise) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ Construct.premise) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary Construct.premise ![]
  have prem := same.mpr (SequenceReflection.consequence Construct.uniform_enumeration
    K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair)
  obtain ⟨dd,sat,sch⟩ := compiled R tab big le_add_self extra
  have ok := allowed_zero (K := K) A
  have := Construct.inner_zfc K.Sets
  let σ := StageSupport.assertion Construct.enumeration
  have lift : (K.Sets↓[ℒₛₑₜ] ⊧ σ) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ σ) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary σ ![]
  have rich := StageSupport.inner_rich K.Sets (lift.mpr
    (StageSupport.consequence Construct.uniform_enumeration
      K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair))
  have cap := fit N (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have stages := StageUnion.internal_stages (restrict K.presentation _) sat cap dd rich
  have listed := close N B T s b P G K (le_add_self.trans le_self_add) tab big extra R prem dd sat
  have schemesOK := sch listed
  refine ⟨sat.evaluation dd room,?_,stages,fun h =>
    readback A R (Construct.inner_class K.Sets) dd sat le_rfl nb
      (by rw [add_zero]; exact le_add_self) (h 0 ok)⟩
  intro q hq base I allowed
  have bd := room.bound hq
  have fixed (σ : SetTheorySentence) (h : (Construct.Inner K.Sets)↓[ℒₛₑₜ] ⊧ σ)
      (eq : q = ⌜σ⌝) : translated T G q 0 I := by
    subst q
    have names : NamesFor (restrict K.presentation (Construct.Member Construct.operations)) I ![] :=
      fun i => Fin.elim0 i
    have read := sat.read_standard σ names (by simpa using bd)
    rw [Nat.cast_zero] at read
    exact read.mpr h
  have baseAx (σ : SetTheorySentence) (h : σ ∈ 𝗭𝗙𝗖) := fixed σ (models_theory_iff.mp this σ h)
  rcases (Theory.mem_axiomClass_union (T := 𝗭𝗙) (U := 𝗔𝗖)).mp base with zf|ac
  · rcases (Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).mp zf with z|rp
    · rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp z with basic|sp
      · obtain ⟨σ,mem,e⟩ := (Reflection.finite_iff _ basic_finite _).mp basic
        exact baseAx σ (.inl (.inl (.inl mem))) e
      obtain ⟨t,⟨sf,cl⟩,a,b⟩ := sep q hq.le sp
      exact sat.close_allowed dd cl bd (b.trans un)
        (fun _ h => separation sat schemesOK sf (a.trans un) (b.trans un) h) I allowed
    obtain ⟨t,⟨sf,cl⟩,cost⟩ := rep q hq.le rp
    have h := cost.weaken vn
    exact sat.close_allowed dd cl bd h.2.2.2.2.1
      (fun _ yes => replacement sat schemesOK sf h yes) I allowed
  exact baseAx Axiom.choice (.inr rfl) ((Reflection.singleton_iff _ _).mp ac)
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples.StageUnion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Reflection Selection
open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom
open Restriction

set_option maxHeartbeats 3000000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : V}

theorem sound_all (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (n : V) :
    SoundBelow n := by
  intro x d s der ends
  have df : ℒₒᵣ-function₁[V] code :=
    FFL.FirstOrder.Defined.to_definable ⟨code_defined.df⟩
  obtain ⟨t,ht⟩ := finite_range df (n : V)
  obtain ⟨E,valid,stages,read⟩ := allStages_evaluation f large (d+t) x n
  have lines := E.lines 𝗭𝗙𝗖 (by
    intro a p w h hp _ hw e ok
    exact ⟨p,hp,valid p ((p_lt_axm a p w).trans_le h)
      (Theory.mem_axiomClass_iff.mpr ⟨w,hw⟩) e ok⟩)
  have yes := lines d le_self_add der.2
  rw [der.1] at yes
  apply read
  intro e he
  obtain ⟨p,hp,truth⟩ := yes e he
  rcases ends p hp with rfl | ⟨i,hi,rfl⟩
  · exact truth
  have small : code i < d+t := (lt_of_mem ((ht _).mpr ⟨i,hi,rfl⟩)).trans_le le_add_self
  have denied := Evaluation.member_lt_in (D := d+t) 𝗭𝗙𝗖 der le_self_add hp
  exact ((E.complement e he _ small (code_sentence i).isSemiformula denied).mp truth
    (stages i hi e)).elim

theorem f_implies_all_bounds : 𝗣𝗔 ⊢ F 🡒 (∀¹ belowFormula) := by
  apply Unbounded.complete
  intro M _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  have all : ∀ b : M, SoundBelow b := sound_all f large
  simpa [belowFormula,SoundBelow,Holds] using all

theorem f_implies_reflection : 𝗣𝗔 ⊢ F 🡒 reflection := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro f
  exact Semantics.Imp.models_imply.mp
    (models_of_provable (M := M) inferInstance all_bounds_imply_reflection)
    (Semantics.Imp.models_imply.mp (models_of_provable (M := M) inferInstance f_implies_all_bounds) f)

end Cardinals.Triples.StageUnion
