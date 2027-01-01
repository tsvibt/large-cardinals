module

public import Cardinals.Triples.NumAddress

/-!
# Reading an entire reserved numerical segment on one trial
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

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}

def amount (G : Page V) (x : V) := LabelsPA.fieldAt (zget G.names x) 5

theorem fixed_input {T : Trial V} {G : Page V} {C : Condition V m l}
    (view : Seen P M l D b G) (run : Realizes Wire.rel M C T D b G) (room : probesFit M)
    (zero : T.Number G.col 0 (zget G.names 0)) (A : ArithmeticModel N s a P S)
    (hs : s < l) (hi : i ≤ s) : amount G i = i := by
  let Q := fun j => j ≤ s → amount G j = j
  have d : ℒₒᵣ-predicate Q := by
    unfold Q amount
    definability
  refine Descent.induction d (fun _ => zero.2.2.2) ?_ i hi
  intro j ih hj
  have small := (lt_add_one j).le.trans hj
  obtain ⟨k,ny,nx⟩ := view.hop_read run room (hj.trans_lt hs) (small.trans_lt hs) (A.consecutive hj)
  exact ny.2.2.2.trans (congrArg (· + 1) (nx.2.2.2.symm.trans (ih small)))

theorem cover (A : ArithmeticModel N s a P S) (r : V) :
    ∃ b : V, ∀ i < r, Tagged P i → ∃ y < b, Hop P y i := by
  let Q (i y : V) := Tagged P i → Hop P y i
  have d : ℒₒᵣ-relation Q := by
    have := A.system.arithmetic
    unfold Q Tagged Hop
    definability
  obtain ⟨b,h⟩ := bounded_image d r (fun i _ => by
    by_cases hi : Tagged P i
    · obtain ⟨y,t⟩ := hi
      exact ⟨y,fun _ => t⟩
    exact ⟨0,fun h => (hi h).elim⟩)
  refine ⟨b,fun i hi num => ?_⟩
  obtain ⟨y,hy,hit⟩ := h i hi
  exact ⟨y,hy,hit num⟩

/-- An actual realization of an internally bounded family. The value of
a later numerical address can still vary when changing this realization. -/
structure Sample (P : V → Prop) (s r h l : V) (T : Trial V) (G : Page V) : Prop where
  source : ∃ M D b m u, ∃ C : Condition V m u,
    r ≤ u ∧ probesFit M ∧ Seen P M u D b G ∧ Realizes Wire.rel M C T D b G
  height : h ≤ T.h
  length : ∃ Y, Chain T.t T.h (blocks T.h (l+1)) G.col Y
  numbered : ∀ i < r, Tagged P i → T.Number G.col (amount G i) (zget G.names i)
  fixed : ∀ i ≤ s, amount G i = i

theorem ArithmeticModel.sample (A : ArithmeticModel N s a P S) (r h l : V) :
    ∃ T G, Sample P s r h l T G := by
  obtain ⟨M,data,_⟩ := A.origin
  obtain ⟨m,u,D,C,root,real⟩ := data.trials
  obtain ⟨B,bound⟩ := cover A r
  let k := r+B+(s+1)
  have rk : r ≤ u+k := le_self_add.trans (le_self_add.trans le_add_self)
  have bk : B ≤ u+k := le_add_self.trans (le_self_add.trans le_add_self)
  have sk : s < u+k := (lt_add_one s).trans_le (le_add_self.trans le_add_self)
  obtain ⟨T,b,G,Y,run,high,path,eq⟩ := real k h l
  have view : Seen P M (u+k) D b G := eq
  have zero := root T D b G run.seen.2
  refine ⟨T,G,⟨M,D,b,m,u+k,_,rk,data.room,view,run⟩,high,⟨Y,path⟩,?_,
    fun _ hi => fixed_input view run data.room zero A sk hi⟩
  intro i hi ni
  obtain ⟨y,hy,t⟩ := bound i hi ni
  obtain ⟨v,_,x⟩ := view.hop_read run data.room (hy.trans_le bk) (hi.trans_le rk) t
  exact ⟨x.1,x.2.1,x.2.2.1,rfl⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
