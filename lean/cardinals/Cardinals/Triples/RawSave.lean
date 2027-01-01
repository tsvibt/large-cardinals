module

public import Cardinals.Triples.RawSeal
public import Cardinals.Triples.NamedResult

/-!
# A new record preserves arithmetic recognition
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m s}

def Test.saved (Q : Test R ar N D C) (c : V) (args : Args V s n) :
    Test R ar N D (save C c args) where
  check o b T X I := Q.check o b T X I ∧
    π₁ (zget (π₁ X) m) = c ∧ π₁ (π₂ (zget (π₁ X) m)) = n ∧
    args.uses D I (tupleOf (π₂ X) m) ∧ labelOf (π₂ X) m = zget I s ∧
    eligible o T (labelOf (π₂ X) m) ∧ named o s T I ∧
    ∀ i < s, ¬leq (worldOf o) (boundary (labelOf (π₂ X) m)) (π₁ (zget I i))
  defined := by
    have := Q.defined
    have := Tokens.uses_def args D
    have := tupleOf_def (V := V)
    have := labelOf_def (V := V)
    apply Definable.and
    · apply DefinableRel₅.comp (P := Q.check) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₂.comp (F := zget)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂)
        apply DefinableFunction₂.comp (F := zget)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := args.uses D)
      · infer_instance
      apply DefinableFunction₂.comp (F := tupleOf)
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := labelOf)
        · apply DefinableFunction₁.comp (F := pi₂); infer_instance
        infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := eligible)
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := labelOf)
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := named) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := boundary)
      apply DefinableFunction₂.comp (F := labelOf)
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  correct := by
    intro o t hb hi b T G E I run
    have prior : Realizes R N (freePage m s) (trial R ar t hb hi) D b ⟨T,G,E,I⟩ :=
      ⟨run.rel,run.baseCol,run.bank,run.av,
        fun _ hk => run.ledger _ (hk.trans (lt_add_one m)),
        fun _ hk => run.below _ (hk.trans (lt_add_one m)),
        fun _ hk => run.names _ (hk.trans (lt_add_one s)),trivial⟩
    rw [Q.correct o t hb hi b T G E I prior,pi₁_pair,pi₂_pair,
        eligible_iff R ar t hb hi,named_iff R ar t hb hi]
    constructor
    · rintro ⟨old,code,dep,param,out,valid,names,lo⟩
      exact ⟨old,code,dep,param,out,valid,names,lo⟩
    rintro ⟨old,ent⟩
    exact ⟨old,ent.formula,ent.depth,ent.params,ent.out,ent.valid,ent.names,ent.range⟩

theorem save_open (op : Open R N (restrict R ar N D C))
    (ok : allowedCode N c n) (args : Args V s n) :
    Open R N (restrict R ar N D (save C c args)) := by
  intro h k
  obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := op.save_record ok args h k
  exact ⟨M,d,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
    run.seen.1.1,run.seen.1.2,run.seen.2⟩,high,path⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
