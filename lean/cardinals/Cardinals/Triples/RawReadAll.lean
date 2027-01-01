module

public import Cardinals.Triples.RawSave

/-!
# The old reference already determines every reading of the next record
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
variable {args : Args V s n} {A : Trial V} {F₀ : Page V}

/-- Even when the arguments have arbitrary padding, the choice can be
made before the trial and the choice holds at every locked page. -/
theorem fixed_sign (m D v : V) (bound : c+n ≤ N) (form : IsSemiformula ℒₛₑₜ n c)
    (args : Args V s n) :
    ∃ yes, ∀ (A : Trial V) (b : V) (F₀ : Page V), (lock N m s v).holds A D b F₀ →
      (sign m c args yes).holds A D b F₀ := by
  have hn : n ≤ N := le_add_self.trans bound
  have pos : 0 < width D n := (zero_le.trans_lt (lt_add_one D)).trans_le le_self_add
  obtain ⟨J,_,small,same⟩ := clip D N s n (args.refs D) hn
    (zero_le.trans_lt (args.bound D 0 pos)) (args.bound D)
  have legal : Tokens.Legal N s ⟪c,n,J⟫ := by
    simp only [Tokens.Legal,pi₁_pair,pi₂_pair]
    exact ⟨bound,form,small⟩
  have chosen : ∃ z : V, ∀ (A : Trial V) (b : V) (F₀ : Page V),
      (lock N m s v).holds A D b F₀ → (Tokens.demand m legal z).holds A D b F₀ := by
    by_cases hit : Tokens.sat N s v ⟪⟪c,n,J⟫,0⟫
    · exact ⟨0,fun _ _ _ keep => (keep _ legal).1 hit⟩
    exact ⟨1,fun _ _ _ keep => (keep _ legal).2 hit⟩
  obtain ⟨z,chosen⟩ := chosen
  refine ⟨Tokens.side z,?_⟩
  intro M b F₀ keep
  obtain ⟨q,sel⟩ := chosen M b F₀ keep
  have changeArgs (x : V) (hx : Tokens.Legal N s x)
      (hc : π₁ x = c) (hn' : π₁ (π₂ x) = n)
      (same' : ∀ i < width D n, zget (π₂ (π₂ x)) i = zget (args.refs D) i)
      (old : Selected M D b (π₁ x) (Tokens.refs hx) (Tokens.side z) F₀.col F₀.names q) :
      Selected M D b c args (Tokens.side z) F₀.col F₀.names q := by
    subst c n
    exact ⟨old.ready,fun i hi => (old.uses i hi).trans
      (congrArg (zget F₀.names) (same' i hi)),old.small,old.hit⟩
  exact ⟨q,changeArgs _ legal (by rw [pi₁_pair]) (by rw [pi₂_pair,pi₁_pair])
    (by rw [pi₂_pair,pi₂_pair]; exact same) sel⟩

/-- The extra address given to the output is not used to decide its
entries on the old names. -/
theorem fixed_read (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (D v : V) (C : Condition V m s) (ok : allowedCode N c n) (args : Args V s n)
    (hi : i < s) (hj : j < s) :
    ∃ yes, ∀ (A : Trial V) (d b : V) (F₀ : Page V) (W Z : V),
      Realizes R N (restrict R ar N D (save (C.both (lock N m s v)) c args)) A d b F₀ →
      Chain A.t A.h (cost A.h+1) F₀.col W → Chain A.t A.h (cost A.h+1) W Z →
      ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names s)
        ⟪zget F₀.names i,zget F₀.names j⟫ yes := by
  obtain ⟨yes,chosen⟩ := fixed_sign m D v ok.1 ok.2 ((args.cons hi).cons hj)
  refine ⟨yes,?_⟩
  intro M d b F₀ W Z run path tail
  have eq : d = D := run.seen.1.1
  subst d
  obtain ⟨q,sel⟩ := chosen M b F₀ run.seen.2.1.2
  have newSel : Selected M D b c (args.query hi hj) yes F₀.col F₀.names q :=
    ⟨sel.ready,sel.uses,sel.small,sel.hit⟩
  exact read (C := C.both (lock N m s v)) (args := args) hi hj
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
      run.seen.2,q,newSel⟩ path tail

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
