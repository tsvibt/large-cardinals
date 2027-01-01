module

public import Cardinals.Triples.ConstructClosureTest

/-!
# Internal soundness for the literal diagonal theory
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

instance diagonalPresentation : diagonalTheory.Presentation 𝚺 1 := by
  unfold diagonalTheory
  infer_instance

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable {G H : V → V → V → Prop} {C : α → Prop}

/-- No assumption that the proof, scheme matrices or assignments have
standard codes. The bound can be chosen before the presentation. -/
theorem proof_budget (D : V) : ∃ k, ∀ N ≥ k, ∀ {E : V → V → Prop} {L : V → Prop}
    {H : V → V → V → Prop} {α : Type} [SetStructure α] [Nonempty α],
    α↓[ℒₛₑₜ] ⊧* diagonalTheory → Matrix.Presentation E L α → Truth N E H L →
    (ℒₒᵣ-predicate L) → Schemes E L H N →
    ∀ l ≤ D, ∀ p, Proof diagonalTheory l p → ∀ I, Matrix.Allowed L I → H p 0 I := by
  obtain ⟨u,_,sep⟩ := budgets D
  obtain ⟨v,_,rep⟩ := replacement_budgets D
  obtain ⟨w,shift⟩ := shift_budget D
  refine ⟨u+v+(w+1),?_⟩
  intro N big E L H α _ _ model W sat dd sch l hl p pr
  have room := shift N (le_add_self.trans big)
  have un : u ≤ N := le_self_add.trans (le_self_add.trans big)
  have vn : v ≤ N := le_add_self.trans (le_self_add.trans big)
  apply (sat.evaluation dd room).proof_sound diagonalTheory _ hl pr
  intro q hq _ ax I ok
  have bd := room.bound hq
  have fixed (σ : SetTheorySentence) (h : σ ∈ diagonalTheory) (eq : q = ⌜σ⌝) : H q 0 I := by
    subst q
    have names : NamesFor W I ![] := fun i => Fin.elim0 i
    have r := sat.read_standard σ names (by simpa using bd)
    rw [Nat.cast_zero] at r
    exact r.mpr (models_theory_iff.mp model σ h)
  rcases (Theory.mem_axiomClass_union (T := 𝗭𝗙𝗖) (U := {Construct.strongAssertion})).mp ax with base|extra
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
  exact fixed Construct.strongAssertion (.inl rfl) ((Reflection.singleton_iff _ _).mp extra)

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
