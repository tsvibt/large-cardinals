module

public import Cardinals.Triples.RawRoom

/-!
# Existence of arbitrarily large certified realizations from F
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D s : V)

/-- Choose the width before the two size demands. The finite trial
from F is recoded without changing its geometric data. -/
theorem initial_path (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    ∀ (floor : V) (spare : V → V),
      ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
        Realizes R N (baseCondition R ar N D s) A D b F₀ ∧ floor ≤ A.h ∧
        Chain A.t A.h (spare A.h) F₀.col Y := by
  intro floor spare
  obtain ⟨bound,make⟩ := supplies R ar D N
  let h := bound+1+(5+1)+floor
  have high : (5+1 : V) ≤ h := le_add_self.trans le_self_add
  have more : bound < h := (lt_add_one _).trans_le (le_self_add.trans le_self_add)
  have large : floor ≤ h := le_add_self
  obtain ⟨g,e,s0,B,⟨t,_⟩,S,x,U,Z,av,paired,seen⟩ := seed_in_model model h (spare h) s
  have pack : ∃ o : V, graph (worldOf o) = g ∧ unit (worldOf o) = e ∧
      carrier (worldOf o) = s0 ∧ start o = B ∧ ht o = h ∧ base (worldOf o) = zget B h := by
    refine ⟨⟪h,B,g,e,s0,zget B h,(0 : V)⟫,?_⟩
    simp [worldOf,tail,start,ht,LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨o,rfl,rfl,rfl,rfl,eqH,eq⟩ := pack
  clear_value h
  subst h
  have hi : 5+1 ≤ ht o := high
  have hb : (point t (start o) (ht o)).val = base (worldOf o) := by
    rw [eq]
    exact av.edge.source.val le_rfl
  let M := trial R ar t hb hi
  obtain ⟨b,ok⟩ := make o t hb hi more
  have bank := sound R ar t hb hi size av.edge.source ok
  obtain ⟨_,_,_,_,_,_,first,into,_,path⟩ := paired
  have nums : ∀ i ≤ s, ∃ u, M.Number U i u := fun _ le => M.number seen le
  obtain ⟨I,get⟩ := array_choice (n := s+1) (numbers_def M U)
    (fun i hl => nums i (lt_succ_iff_le.mp hl))
  have names : Names M (s+1) U I := fun i hl => ⟨(get i hl).1,(get i hl).2.1⟩
  exact ⟨M,b,⟨U,0,0,I⟩,Z,⟨rfl,av.edge.source,bank,(av.next first).next into,
    by simp [Ledger],by simp [TopsBelow],names,
    ⟨rfl,o,t,hb,hi,rfl,ok⟩,fun i le => get i (lt_succ_iff_le.mpr le)⟩,
    large,path⟩

theorem open_base (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    Open R N (baseCondition R ar N D s) := by
  intro floor k
  obtain ⟨M,b,F₀,Y,run,high,path⟩ :=
    initial_path R ar N D s model size floor (fun h => blocks h k)
  exact ⟨M,D,b,F₀,Y,run,high,path⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
