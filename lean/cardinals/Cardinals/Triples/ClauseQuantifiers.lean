module

public import Cardinals.Triples.ClauseWitness

/-!
# The two classical quantifier clauses for all in-budget internal bodies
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
    {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}
variable {P : V → Prop}

theorem Realized.from_instance (real : Realized R ar N D C P)
    (op : Quant z c u) (fit : fitsAt N c n)
    (body : IsSemiformula ℒₛₑₜ (n+1) u)
    (instanceChosen : Chosen P z u (n+1) (prepend j I)) :
    Chosen P z c n I := by
  let k := I+1+(j+1)
  have lo : Below (a+k) I := fun i =>
    ((get_le I i).trans_lt (lt_add_one I)).trans_le (le_self_add.trans le_add_self)
  have hj : j < a+k := (lt_add_one j).trans_le (le_add_self.trans le_add_self)
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real k 0 0
  obtain ⟨q,ok,read⟩ := Aligned.make D n lo run.names
  have child := (agreed_bit (fit.body op.lt body) (lo.cons hj) (read.cons j) z eq).mp instanceChosen
  have no := instance_clash run op fit body path (height_blocks M.h 0) ok (run.names _ hj) child
  exact Classical.byContradiction fun fail => no
    ((agreed_bit fit lo read (opposite z) eq).mp (not_chosen.mpr fail))

theorem Progress.quantifier (p : Progress tc (schedule (instanceTask a)) f)
    (size : Enough D N) (op : Quant z c u) (fit : fitsAt N c n)
    (body : IsSemiformula ℒₛₑₜ (n+1) u) (I : V) :
    Chosen (positive N a f) z c n I ↔
      ∃ j, Chosen (positive N a f) z u (n+1) (prepend j I) := by
  constructor
  · intro hit
    obtain ⟨j,_,yes⟩ := p.witness size op fit body hit 0
    exact ⟨j,yes⟩
  rintro ⟨j,yes⟩
  exact (p.realized size).from_instance op fit body yes

structure Quantifiers (N : V) (P : V → Prop) : Prop where
  exs : ∀ (u n I : V), qqExs u+n ≤ N → IsSemiformula ℒₛₑₜ (n+1) u →
    (P ⟪qqExs u,n,I⟫ ↔ ∃ j, P ⟪u,n+1,prepend j I⟫)
  all : ∀ (u n I : V), qqAll u+n ≤ N → IsSemiformula ℒₛₑₜ (n+1) u →
    (P ⟪qqAll u,n,I⟫ ↔ ∀ j, P ⟪u,n+1,prepend j I⟫)

theorem Progress.quantifiers (p : Progress tc (schedule (instanceTask a)) f)
    (size : Enough D N) : Quantifiers N (positive N a f) := by
  constructor
  · intro u n I bound body
    have op : Quant 0 (qqExs u) u := .inl ⟨rfl,rfl⟩
    have hit := p.quantifier size op ⟨bound,by simpa using body⟩ body I
    simpa [Chosen] using hit
  intro u n I bound body
  have op : Quant 1 (qqAll u) u := .inr ⟨by simp,rfl⟩
  have hit := p.quantifier size op ⟨bound,by simpa using body⟩ body I
  simpa [Chosen] using (not_congr hit)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
