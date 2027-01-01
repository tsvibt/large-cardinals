module

public import Cardinals.Triples.ConstructStacks

/-!
# Boolean operations and witness projection for coded stacks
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

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {G H : V → V → V → Prop} {A t : V}

namespace Stack
open Construct
local notation "C" => Construct.Member (V := α) operations
variable (W : Matrix.Presentation E L α)
local notation "J" => domain W C

def Selects (n I : V) (X : α) (R : V → Prop) :=
  ∃ r : α, C r ∧ ∀ A p (h : Row W n I A p), h.input ∈ X → (h.input ∈ r ↔ R A)

/-- A bound is required only when a witness exists. The same definition
applies to witnesses for failure of a universal quantifier. -/
def Bound (n I : V) (X : α) (R : V → Prop) :=
  ∃ Z : α, C Z ∧ ∀ A p (h : Row W n I A p), h.input ∈ X →
    (∃ y, J y ∧ R (prepend y A)) →
      ∃ y, ∃ hy : J y, W.obj _ hy.choose ∈ Z ∧ R (prepend y A)

def Witnesses (N : V) (H : V → V → V → Prop) :=
  ∀ n t, IsSemiformula ℒₛₑₜ (n+1) t → t+(n+1) ≤ N →
    ∀ I, Matrix.Allowed J I → ∀ X, C X →
      Bound W n I X (H t (n+1)) ∧ Bound W n I X (fun A => ¬ H t (n+1) A)

variable {W} {X : α} {R S : V → Prop}

theorem Selects.convert (s : Selects W n I X R) (e : ∀ A, R A ↔ S A) :
    Selects W n I X S := by
  obtain ⟨r,m,t⟩ := s
  exact ⟨r,m,fun A p h a => (t A p h a).trans (e A)⟩

theorem Selects.neg (s : Selects W n I X R) (hx : C X) :
    Selects W n I X (fun A => ¬ R A) := by
  obtain ⟨r,m,t⟩ := s
  refine ⟨_,(adequate α).diff hx m,fun A p h a => ?_⟩
  simp only [mem_sdiff_iff,a,t A p h a,true_and]

theorem Selects.conj (s : Selects W n I X R) (q : Selects W n I X S) :
    Selects W n I X (fun A => R A ∧ S A) := by
  obtain ⟨r,m,t⟩ := s
  obtain ⟨u,l,w⟩ := q
  have ad := adequate α
  refine ⟨_,ad.diff m (ad.diff m l),fun A p h a => ?_⟩
  simp only [mem_sdiff_iff,t A p h a,w A p h a]
  tauto

theorem Selects.disj (s : Selects W n I X R) (q : Selects W n I X S) (hx : C X) :
    Selects W n I X (fun A => R A ∨ S A) :=
  (((s.neg hx).conj (q.neg hx)).neg hx).convert (by intro A; tauto)

theorem project (b : Bound W n I X R) (hx : C X)
    (ih : ∀ Z, C Z → Selects W (n+1) I Z R) :
    Selects W n I X (fun A => ∃ y, J y ∧ R (prepend y A)) := by
  obtain ⟨Z,hZ,wit⟩ := b
  have ad := adequate α
  have prod := ad.prod hZ hx
  obtain ⟨r,m,t⟩ := ih _ prod
  have cut := ad.cut prod m (p := fun u => u ∈ r) (fun _ _ => Iff.rfl)
  obtain ⟨s,ms,mem⟩ := ad.project cut
  refine ⟨s,ms,fun A p h a => ?_⟩
  rw [mem,and_iff_right a]
  have read (y : V) (hy : J y) (z : W.obj _ hy.choose ∈ Z) :
      ⟨W.obj _ hy.choose,h.input⟩ₖ ∈ r ↔ R (prepend y A) := by
    obtain ⟨q,g,e⟩ := h.push hy
    rw [← e]
    exact t _ q g (by rw [e]; exact kpair_mem_iff.mpr ⟨z,a⟩)
  constructor
  · rintro ⟨v,hv,hit⟩
    obtain ⟨y,hy,rfl⟩ := W.onto v
    have j : J y := ⟨hy,down ad.toClosedList hZ hv⟩
    exact ⟨y,j,(read y j hv).mp hit⟩
  intro hit
  obtain ⟨y,hy,z,e⟩ := wit A p h a hit
  exact ⟨_,z,(read y hy z).mpr e⟩

theorem atom (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (de : ℒₒᵣ-relation E) (hx : C X)
    (ok : Matrix.Allowed J I) (hr : (ℒₛₑₜ).IsRel k r) (n i j : V) :
    Selects W n I X (fun A => Interpreted E r (zget A i) (zget A j)) := by
  obtain ⟨u,m,t⟩ := coordinate sat room dl dj de hx ok n i
  obtain ⟨v,l,w⟩ := coordinate sat room dl dj de hx ok n j
  have ad := adequate α
  rcases (Selection.Names.rels hr).2 with rfl|rfl
  · refine ⟨_,operate (ad.tests _ filterEqOp_mem) m l ((filterEqOp_iff ..).mpr rfl),?_⟩
    intro A p h a
    simp [t A p h a,w A p h a,Matrix.Interpreted,Row.valAt,W.obj_eq]
  refine ⟨_,operate (ad.tests _ filterMemOp_mem) m l ((filterMemOp_iff ..).mpr rfl),?_⟩
  intro A p h a
  simp [t A p h a,w A p h a,Matrix.Interpreted,Row.valAt,W.obj_mem]

end Stack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
