module

public import Cardinals.Triples.SepSatisfaction

/-!
# Truth is independent of the choice of representatives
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

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

def Equivalent (E : V → V → Prop) (I J : V) :=
  ∀ i, Related E (zget I i) (zget J i)

theorem Equivalent.cons (h : Equivalent E I J) (e : Related E x y) :
    Equivalent E (prepend x I) (prepend y J) := by
  intro i
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rwa [hd_addr,hd_addr]
  rw [tl_addr,tl_addr]
  exact h j

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem World.atom_congr (w : Profile.World E) (h : Related E i j) (e : Related E x y) (r : V) :
    Interpreted E r i x ↔ Interpreted E r j y := by
  have eq : Related E i x ↔ Related E j y :=
    ⟨fun l => w.trans h.symm (w.trans l e),fun l => w.trans h (w.trans l e.symm)⟩
  unfold Interpreted
  rw [eq,w.congr h e]

theorem Truth.exchange (truth : Truth N E S Dom) (dE : ℒₒᵣ-relation E) (w : Profile.World E)
    (sf : IsSemiformula ℒₛₑₜ n c) (bd : c+n ≤ N) (eq : Equivalent E I J) :
    S c n I ↔ S c n J := by
  let Q := fun u : V => ∀ m X Y, IsSemiformula ℒₛₑₜ m u → u+m ≤ N →
    Equivalent E X Y → (S u m X ↔ S u m Y)
  have d : ℒₒᵣ-predicate Q := by
    have := truth.defined
    have := related_def dE
    have := sf_def (M := V) ℒₛₑₜ
    unfold Q Equivalent
    definability
  refine Selection.strong d ?_ c n I J sf bd eq
  intro q ih m X Y hq b p
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · rw [truth.rel _ _ _ _ _ hr hv b,truth.rel _ _ _ _ _ hr hv b]
    exact World.atom_congr w (p _) (p _) r
  · rw [truth.nrel _ _ _ _ _ hr hv b,truth.nrel _ _ _ _ _ hr hv b]
    exact not_congr (World.atom_congr w (p _) (p _) r)
  · exact iff_of_true (truth.top _ _ b) (truth.top _ _ b)
  · exact iff_of_false (truth.bot _ _ b) (truth.bot _ _ b)
  · rw [truth.conj _ _ _ _ b hu hv,truth.conj _ _ _ _ b hu hv]
    exact and_congr (ih u (by simp) _ _ _ hu (subBudget b (by simp)) p)
      (ih v (by simp) _ _ _ hv (subBudget b (by simp)) p)
  · rw [truth.disj _ _ _ _ b hu hv,truth.disj _ _ _ _ b hu hv]
    exact or_congr (ih u (by simp) _ _ _ hu (subBudget b (by simp)) p)
      (ih v (by simp) _ _ _ hv (subBudget b (by simp)) p)
  · rw [truth.all _ _ _ b hu,truth.all _ _ _ b hu]
    exact forall_congr' fun x => forall_congr' fun _ =>
      ih u (by simp) _ _ _ hu (bindBudget b (by simp)) (p.cons (w.refl x))
  rw [truth.exs _ _ _ b hu,truth.exs _ _ _ b hu]
  exact exists_congr fun x => and_congr Iff.rfl
    (ih u (by simp) _ _ _ hu (bindBudget b (by simp)) (p.cons (w.refl x)))

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
