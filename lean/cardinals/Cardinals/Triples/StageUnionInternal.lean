module

public import Cardinals.Triples.StageUnion

/-!
# A common evaluation for all standard stages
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

/-- One evaluation works before a list of levels is selected. Its ZFC
axioms include internal schemes. The second disjunct is external. -/
theorem stageUnion_evaluation (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (D s : V) :
    ∃ E : Reflection.Evaluation D,
      (∀ q < D, (q ∈ (𝗭𝗙𝗖).axiomClass ∨ ∃ i : ℕ, q = ⌜Construct.stageAssertion i⌝) →
        ∀ I, E.ok I → E.sat I q) ∧
      ((∀ I, E.ok I → E.sat I (application assertion s)) →
        Reflection.Holds syntaxTests.partialTrue s) := by
  obtain ⟨reserve,close⟩ := enumerationClosure V
  obtain ⟨u,_,sep⟩ := budgets D
  obtain ⟨v,_,rep⟩ := replacement_budgets D
  obtain ⟨r,shift⟩ := shift_budget D
  let N := u+v+(r+1)+application assertion s
  have room := shift N (le_add_self.trans le_self_add)
  have un : u ≤ N := le_self_add.trans (le_self_add.trans le_self_add)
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
  have listed := close N B T s b P G K (le_add_self.trans le_self_add) tab big extra R prem dd sat
  have schemesOK := sch listed
  refine ⟨sat.evaluation dd room,?_,fun h =>
    readback A R (Construct.inner_class K.Sets) dd sat le_rfl nb
      (by rw [add_zero]; exact le_add_self) (h 0 ok)⟩
  intro q hq ax I allowed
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
  rcases ax with base | ⟨level,eq⟩
  · rcases (Theory.mem_axiomClass_union (T := 𝗭𝗙) (U := 𝗔𝗖)).mp base with zf|ac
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
  have lift : (K.Sets↓[ℒₛₑₜ] ⊧ (stagePremise level)) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ (stagePremise level)) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary (stagePremise level) ![]
  have model := stage_interpreted level K.Sets (lift.mpr (StageReflection.consequence level
    Construct.uniform_enumeration K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair))
  exact fixed _ (Semantics.ModelsSet.insert_iff.mp model).1 eq

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix Profile.Bottom Profile.Bottom.Restriction

variable (levels : List ℕ)

def stageListTheory : SetTheory :=
  𝗭𝗙𝗖 ∪ {σ | σ ∈ levels.map Construct.stageAssertion}

noncomputable instance stageListPresentation : (stageListTheory levels).Presentation 𝚺 1 :=
  Theory.Presentation.add zfc (Theory.Presentation.ofList (levels.map Construct.stageAssertion))

theorem stageList_axioms {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (p : V) :
    p ∈ (stageListTheory levels).axiomClass ↔
      p ∈ (𝗭𝗙𝗖).axiomClass ∨ ∃ i ∈ levels, p = ⌜Construct.stageAssertion i⌝ := by
  let := Theory.Presentation.ofList (levels.map Construct.stageAssertion)
  refine (Theory.mem_axiomClass_union (T := 𝗭𝗙𝗖)
    (U := {σ | σ ∈ levels.map Construct.stageAssertion})).trans (or_congr Iff.rfl ?_)
  refine (Reflection.list_iff _ _).trans ?_
  constructor
  · rintro ⟨σ,h,e⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨i,hi,e⟩
  rintro ⟨i,hi,e⟩
  exact ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,e⟩

noncomputable def stageListReflection := sentence syntaxTests (proofTest (stageListTheory levels))

theorem stageListReflection_iff :
    (ℕ↓[ℒₒᵣ] ⊧ stageListReflection levels) ↔ ArithmeticReflection (stageListTheory levels) :=
  reflection_iff (fun _ h => Or.inl (Or.inl (Or.inl h)))

/-- The list is external. The PA sentence quantifies over arbitrary
internal proof codes, even when the list is empty or has repetitions. -/
theorem f_implies_stageListReflection : 𝗣𝗔 ⊢ F 🡒 stageListReflection levels := by
  apply Unbounded.complete
  intro V _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,h⟩
  obtain ⟨D,pr⟩ := (proofTest_iff (stageListTheory levels) n).mp h
  obtain ⟨E,valid,read⟩ := stageUnion_evaluation f large D n
  apply read
  refine E.proof_sound (stageListTheory levels) ?_ le_rfl pr
  intro q hq _ ax
  apply valid q hq
  rcases (stageList_axioms levels q).mp ax with base | ⟨i,_,eq⟩
  · exact .inl base
  exact .inr ⟨i,eq⟩

end Cardinals.Triples
