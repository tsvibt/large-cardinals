module

public import Cardinals.Triples.ConstructDecode
public import Cardinals.Triples.ConstructInduction

/-!
# Reading the entire stack by induction in the PA model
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

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace Pack
variable {t : V}
variable {A J Z' : V} {E : V → V → Prop} {L : V → Prop} {G : V → V → V → Prop}

variable {α : Type} [SetStructure α] [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Matrix.Presentation E L α}

theorem unroll (plan : Plan n t w) (e : m+(j+1) = n) :
    zget w (j+1) = wrap m (zget w j) := by
  have lt : j < n := lt_iff_succ_le.mpr (e ▸ (show j+1 ≤ m+(j+1) from le_add_self))
  rw [plan.2 j lt,nextCode,← e,add_tsub_cancel_right]

theorem read (sat : Truth B E G L) (room : Stack.Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate (domain W (Construct.Member Construct.operations)))
    (de : ℒₒᵣ-relation E) (world : Profile.World E)
    (plan : Plan n t w) (sf : IsSemiformula ℒₛₑₜ (n+1) t) (size : t+(n+1) ≤ B)
    (big : w+(n+1+1) ≤ B) (I : V) :
    IsSemiformula ℒₛₑₜ 2 (zget w n) ∧
    ∀ A p, Stack.Row W n I A p → ∀ y,
      G (zget w n) 2 (prepend (zget p 0) (prepend y I)) ↔ G t (n+1) (prepend y A) := by
  let Q := fun j => ∀ m, m+j = n →
    IsSemiformula ℒₛₑₜ (m+1+1) (zget w j) ∧
      ∀ A p, Stack.Rows W I n A p → ∀ y J, Matches (m+1) (n+1) J (prepend y A) →
      (G (zget w j) (m+1+1) (prepend (zget p m) J) ↔ G t (n+1) (prepend y A))
  have dp : ℒₒᵣ-predicate Q := by
    have := Stack.row_def W sat room dl dj I
    have := sat.defined
    have := sf_def (M := V) ℒₛₑₜ
    unfold Q Matches
    definability
  have cost (j m : V) (e : m+j = n) : zget w j+(m+1+1) ≤ B :=
    (add_le_add (get_le w j) (add_le_add (add_le_add (le_self_add.trans e.le) le_rfl) le_rfl)).trans big
  have all : ∀ j, Q j := by
    refine Descent.induction dp ?_ ?_
    · intro m e
      rw [add_zero] at e
      subst m
      have b := cost 0 n (add_zero n)
      rw [plan.1] at b ⊢
      exact ⟨sf.subst (start_vec n),fun _ _ _ _ _ h => start_read sat sf size b h _⟩
    intro j ih m e
    have prev : m+1+j = n := by rw [add_assoc,add_comm (1 : V) j,e]
    have lt : m < n := lt_iff_succ_le.mpr (le_self_add.trans prev.le)
    obtain ⟨f,step⟩ := ih (m+1) prev
    have b := cost (j+1) m e
    rw [unroll plan e] at b ⊢
    refine ⟨wrap_form f,?_⟩
    intro A p h y J left
    obtain ⟨D,right⟩ := prefix_exists (m+1+1) (n+1) (prepend y A)
    have hy : L (zget (prepend y A) (m+1)) := by rw [tl_addr]; exact (h.args m).choose
    have pair : W.obj _ (h.path m) = ⟨W.obj _ hy,W.obj _ (h.path (m+1))⟩ₖ := by
      have eq : W.obj _ hy = W.obj _ (h.args m).choose := by
        apply W.obj_eq.mpr
        rw [tl_addr]
        exact world.refl _
      rw [eq]
      exact h.step m lt
    exact (wrap_read sat de world f (cost j _ prev) b left right (h.path m) hy
      (h.path (m+1)) pair).trans (step _ _ h y D right)
  obtain ⟨form,value⟩ := all n 0 (zero_add n)
  rw [zero_add,one_add_one_eq_two] at form
  refine ⟨form,fun A p h y => ?_⟩
  have tail : Matches 0 n I A := ⟨by simp,fun i => by rw [add_zero,h.free]⟩
  have e := value A p h y _ (tail.cons y)
  rw [zero_add,one_add_one_eq_two] at e
  exact e

end Pack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
