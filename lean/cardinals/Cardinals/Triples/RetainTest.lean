module

public import Cardinals.Triples.RetainCode

/-!
# A saved record is a rank test on its current tuple and label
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

theorem read_after (law : Durable A D b c n T q a) (dst : Column A.t A.h W)
    (g : Word A) (go : Landing g A.h T W) :
    Stable A b c n W
      ((par A D n).push g (point A.t T 0) (point A.t W 0) q)
      (A.L.push g (point A.t T 0) (point A.t W 0) a) :=
  law W dst _ _ g.allowed ((lands_iff A g).mpr go)

theorem carry_record (law : Durable A D b c n T q a)
    (hq : (par A D n).valid (point A.t T 0) q) (ha : A.L.valid (point A.t T 0) a)
    (dst : Column A.t A.h U) (g : Word A) (go : Landing g A.h T U) :
    Durable A D b c n U
      ((par A D n).push g (point A.t T 0) (point A.t U 0) q)
      (A.L.push g (point A.t T 0) (point A.t U 0) a) := by
  intro W endCol k f permit sent
  let j : Word A := ⟨k,f,permit⟩
  have two := (lands_iff A j).mp sent
  obtain ⟨p,eq⟩ := g.compose j
  have result := read_after A law endCol p (go.then_move two eq)
  have cap := go.bound zero_le
  have top := two.bound zero_le
  have tuples := (par A D n).compose g j p _ _ _ _ eq hq cap dst.start top endCol.start
  have labels := A.L.compose g j p _ _ _ _ eq ha cap dst.start top endCol.start
  unfold Slots.push at result
  rw [← tuples,← labels] at result
  exact result

def keep (D b c n : V) : RankTest ((par A D n).prod A.L) A.h where
  holds T p := Durable A D b c n T (π₁ p) (π₂ p)
  defined := by
    have := durable_def A D b
    apply DefinableRel₅.comp (P := Durable A D b)
    · infer_instance
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  image := by
    intro S U p _ dst good g go law
    simpa only [Slots.prod,Slots.push,pi₁_pair,pi₂_pair] using
      carry_record A law good.1 good.2 dst g (.exact_image go)
  grow := by
    intro S U p _ dst good up law
    simpa only [Slots.prod,Slots.extend,Slots.push,pi₁_pair,pi₂_pair] using
      carry_record A law good.1 good.2 dst (.unit _ _) (.raise_only up)

theorem record_pass (law : Durable A D b c n T q a)
    (hq : (par A D n).valid (point A.t T 0) q) (ha : A.L.valid (point A.t T 0) a)
    (av : Available A.t A.H A.h A.B T) (step : Edge A.t A.h T U) :
    Durable A D b c n U (moveOld A D T U n q) (passLabel A T U a) := by
  have seen : (keep A D b c n).holds T ⟪q,a⟫ := by
    simpa only [keep,pi₁_pair,pi₂_pair] using law
  have later := (keep A D b c n).pass step le_rfl av.start
    (((par A D n).prod_valid A.L _ _ _).mpr ⟨hq,ha⟩) seen
  rw [Slots.prod_extend] at later
  simpa only [keep,pi₁_pair,pi₂_pair,moveOld,passLabel] using later

theorem record_read (law : Durable A D b c n T q a)
    (hq : (par A D n).valid (point A.t T 0) q) (ha : A.L.valid (point A.t T 0) a)
    (col : Column A.t A.h T) : Stable A b c n T q a := by
  have ans := read_after A law col (Action.unit _ _) .ident
  change Stable A b c n T ((par A D n).extend _ _ q) (A.L.extend _ _ a) at ans
  rwa [(par A D n).extend_tied hq (A.t.table.tie_refl _) col.start,
    A.L.extend_tied ha (A.t.table.tie_refl _) col.start] at ans

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
