module

public import Cardinals.Triples.CapSeed

/-!
# Tuple rollback from a shared guard and projection to the bound slot
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

variable {j₀ : Action A.t (point A.t A.B A.H)}

def Small (T a D n u : V) :=
  (par A D n).valid (point A.t T 0) u ∧ (qual A D n).holds T u ∧
    ∀ i < width D n, mixed A ⟪item u i,a⟫

theorem tuple_roll (L : Layout A S O U T W l p j₀)
    (old : Small A T (A.L.extend (point A.t O 0) (point A.t T 0) p) D n u) :
    Rollback (listOrder (rel A) (width D n)) (point A.t S 0) (point A.t T 0) u := by
  intro f y fix le live i hi
  have hu := old.1.2 i hi
  have lt := (mark_iff A L.small hu).mp (old.2.2 i hi)
  have st := A.t.table.le_of_lt ((L.first.trans L.start).sep zero_le zero_le)
  rw [push_item _ _ _ _ _ hi,extend_item _ _ _ _ hi]
  exact (raw A).ordered.signed.rollback A.t A.hb L.av.start st hu
    (p := topOf A hu) rfl lt f y fix le live

def swap (D n : V) : Projection (A.L.prod (par A D n)) (par A D (n+1)) where
  fn a := ⟪π₂ a,π₁ a⟫
  defined := by
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  valid x a ha := by
    unfold par
    rw [width_next,domain_next]
    exact ((par A D n).prod_valid A.L _ _ _).mpr ⟨ha.2,ha.1⟩
  push f x y a _ _ _ := by
    unfold par
    rw [width_next,domain_next]
    simp only [Cell.push_any,pi₁_pair,pi₂_pair]

theorem append_valid (hu : (par A D n).valid x u) (ha : A.L.valid x a) :
    (par A D (n+1)).valid x ⟪u,a⟫ := by
  unfold par
  rw [width_next,domain_next]
  exact ((par A D n).prod_valid A.L _ _ _).mpr ⟨hu,ha⟩

theorem append_qual (hu : (qual A D n).holds S u) (ha : A.E.holds S a) :
    (qual A D (n+1)).holds S ⟪u,a⟫ := by
  change ∀ i < width D (n+1), A.E.holds S (item ⟪u,a⟫ i)
  rw [width_next,split_all]
  simp only [item_shift,item_zero,pi₁_pair,pi₂_pair]
  exact ⟨hu,ha⟩

theorem pull_iff {R : RankTest (par A D (n+1)) r} :
    ((swap A D n).pull R).holds S ⟪a,u⟫ ↔ R.holds S ⟪u,a⟫ := by
  change R.holds S ⟪π₂ ⟪a,u⟫,π₁ ⟪a,u⟫⟫ ↔ _
  rw [pi₁_pair,pi₂_pair]

theorem pull_inc {R : RankTest (par A D (n+1)) r}
    (inc : R.Increasing (listOrder (rel A) (width D (n+1)))) :
    OnePair.Increasing (listOrder (rel A) (width D n)) ((swap A D n).pull R) := by
  intro S a u v col ha hu hv e hit
  apply (pull_iff A).mpr
  refine inc col (append_valid A hu ha) (append_valid A hv ha) ?_ ((pull_iff A).mp hit)
  change across (rel A) (width D (n+1)) _ ⟪u,a⟫ ⟪v,a⟫
  unfold across
  rw [width_next,split_all]
  simp only [item_shift,item_zero,pi₁_pair,pi₂_pair]
  exact ⟨e,self A _ _⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
