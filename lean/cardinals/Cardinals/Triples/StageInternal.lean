module

public import Cardinals.Triples.ConstructEnumeration
public import Cardinals.Triples.ConstructStage

/-!
# Internal soundness for the each externally fixed diagonal theory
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
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

variable (level : ℕ)

instance stagePresentation : (stageTheory level).Presentation 𝚺 1 := by
  unfold stageTheory
  infer_instance

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable {G H : V → V → V → Prop} {C : α → Prop}

/-- No assumption that the proof, scheme matrices or assignments have
standard codes. The bound can be chosen before the presentation. -/
theorem stage_proof_budget (D : V) : ∃ k, ∀ N ≥ k, ∀ {E : V → V → Prop} {L : V → Prop}
    {H : V → V → V → Prop} {α : Type} [SetStructure α] [Nonempty α],
    α↓[ℒₛₑₜ] ⊧* (stageTheory level) → Matrix.Presentation E L α → Truth N E H L →
    (ℒₒᵣ-predicate L) → Schemes E L H N →
    ∀ l ≤ D, ∀ p, Proof (stageTheory level) l p → ∀ I, Matrix.Allowed L I → H p 0 I := by
  obtain ⟨u,_,sep⟩ := budgets D
  obtain ⟨v,_,rep⟩ := replacement_budgets D
  obtain ⟨w,shift⟩ := shift_budget D
  refine ⟨u+v+(w+1),?_⟩
  intro N big E L H α _ _ model W sat dd sch l hl p pr
  have room := shift N (le_add_self.trans big)
  have un : u ≤ N := le_self_add.trans (le_self_add.trans big)
  have vn : v ≤ N := le_add_self.trans (le_self_add.trans big)
  apply (sat.evaluation dd room).proof_sound (stageTheory level) _ hl pr
  intro q hq _ ax I ok
  have bd := room.bound hq
  have fixed (σ : SetTheorySentence) (h : σ ∈ (stageTheory level)) (eq : q = ⌜σ⌝) : H q 0 I := by
    subst q
    have names : NamesFor W I ![] := fun i => Fin.elim0 i
    have r := sat.read_standard σ names (by simpa using bd)
    rw [Nat.cast_zero] at r
    exact r.mpr (models_theory_iff.mp model σ h)
  rcases (Theory.mem_axiomClass_union (T := 𝗭𝗙𝗖) (U := {(Construct.stageAssertion level)})).mp ax with base|extra
  · rcases (Theory.mem_axiomClass_union (T := 𝗭𝗙) (U := 𝗔𝗖)).mp base with zf|ac
    · rcases (Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).mp zf with z|rp
      · rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp z with basic|sp
        · obtain ⟨σ,mem,e⟩ := (Reflection.finite_iff _ basic_finite _).mp basic
          exact fixed σ (.inr (.inl (.inl (.inl mem)))) e
        obtain ⟨t,⟨sf,cl⟩,a,b⟩ := sep q hq.le sp
        exact sat.close_allowed dd cl bd (b.trans un)
          (fun _ h => separation sat sch sf (a.trans un) (b.trans un) h) I ok
      obtain ⟨t,⟨sf,cl⟩,cost⟩ := rep q hq.le rp
      have h := cost.weaken vn
      exact sat.close_allowed dd cl bd h.2.2.2.2.1
        (fun _ yes => replacement sat sch sf h yes) I ok
    exact fixed Axiom.choice (.inr (.inr rfl)) ((Reflection.singleton_iff _ _).mp ac)
  exact fixed (Construct.stageAssertion level) (.inl rfl) ((Reflection.singleton_iff _ _).mp extra)

/-- Choose the formula table before constructing the model. It works
simultaneously for every proof through D and every reserved input through s
whose application fits in the requested bound. The parent budget may
be enlarged as a function of the bound and the compiled table, before
any of the structures are chosen. -/
theorem stage_internal_model (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (D s L : V)
    (reserve : V → V → V) :
    ∃ N ≥ L, ∃ B ≥ N, ∃ T, reserve N T ≤ B ∧ (ops (⌜listedFormula⌝ : V)).Built N (N+1) T ∧
    T+N ≤ B ∧ outputRoom listedFormula T B ∧
    ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop, ∃ K : Interior P s (s+1) (s+1+1) b,
    ∃ _ : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙, K.Interpretation B G ∧
    (K.Sets↓[ℒₛₑₜ] ⊧ Construct.premise) ∧
    (Construct.Inner K.Sets)↓[ℒₛₑₜ] ⊧* (stageTheory level) ∧
    (ℒₒᵣ-predicate (domain K.presentation (Construct.Member Construct.operations))) ∧
    Truth N (interp P 1) (translated T G) (domain K.presentation (Construct.Member Construct.operations)) ∧
    Matrix.Allowed (domain K.presentation (Construct.Member Construct.operations)) 0 ∧
    (ListedSets K.presentation (Construct.Member Construct.operations) (translated T G) N →
      ∀ l ≤ D, ∀ p, Proof (stageTheory level) l p → translated T G p 0 0) ∧
    (∀ n ≤ s, application assertion n ≤ N →
        translated T G (application assertion n) 0 0 → Reflection.Holds syntaxTests.partialTrue n) := by
  obtain ⟨j,sound⟩ := stage_proof_budget level D
  let N := j+L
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
  have lift : (K.Sets↓[ℒₛₑₜ] ⊧ (stagePremise level)) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ (stagePremise level)) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary (stagePremise level) ![]
  have model := stage_interpreted level K.Sets (lift.mpr (StageReflection.consequence level
    Construct.uniform_enumeration K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair))
  obtain ⟨dd,sat,sch⟩ := compiled R tab big le_add_self extra
  refine ⟨N,le_add_self,B,nb,T,le_add_self.trans le_self_add,tab,big,extra,b,P,G,K,zf,R,prem,model,dd,sat,allowed_zero (K := K) A,?_⟩
  have ok := allowed_zero (K := K) A
  have := Construct.inner_zfc K.Sets
  exact ⟨fun listed l hl p pr => sound N le_self_add model (restrict K.presentation _)
    sat dd (sch listed) l hl p pr 0 ok,
    fun n hn bd => readback A R (Construct.inner_class K.Sets) dd sat hn nb (by rwa [add_zero])⟩

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix Profile.Bottom Profile.Bottom.Restriction

variable (level : ℕ)

noncomputable def stageReflection := sentence syntaxTests (proofTest (stageTheory level))

theorem stageReflection_iff :
    (ℕ↓[ℒₒᵣ] ⊧ stageReflection level) ↔ ArithmeticReflection (stageTheory level) :=
  reflection_iff (fun _ h => Or.inr (Or.inl (Or.inl h)))

theorem stage_of_enumerationClosure (closure : EnumerationClosure) :
    𝗣𝗔 ⊢ F 🡒 stageReflection level := by
  apply Unbounded.complete
  intro V _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,h⟩
  obtain ⟨D,pr⟩ := (proofTest_iff (stageTheory level) n).mp h
  obtain ⟨reserve,close⟩ := closure V
  obtain ⟨N,bd,B,_,T,rb,tab,big,cost,b,P,G,K,_,R,prem,_,dd,sat,_,sound,read⟩ :=
    stage_internal_model level f large D n (application assertion n) reserve
  have listed := close N B T n b P G K rb tab big cost R prem dd sat
  exact read n le_rfl bd (sound listed D le_rfl _ pr)

theorem f_implies_stageReflection : 𝗣𝗔 ⊢ F 🡒 stageReflection level :=
  stage_of_enumerationClosure level enumerationClosure

theorem stage_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (stageTheory level) :=
  (stageReflection_iff level).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance (f_implies_stageReflection level))) (F_iff.mpr f))

theorem f_implies_thirdReflection : 𝗣𝗔 ⊢ F 🡒 stageReflection 2 :=
  f_implies_stageReflection 2

theorem third_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (stageTheory 2) :=
  stage_reflection_of_triples 2 f

end Cardinals.Triples
