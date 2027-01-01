module

public import Cardinals.Triples.SelectGap

/-!
# A storage boundary enclosing a reflected cutoff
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

/-- A label satisfying the mixed literal is either numerical or
strictly below the top of the bound. -/
theorem under_top (hu : A.L.valid (point A.t T 0) u)
    (hv : A.L.valid (point A.t T 0) v) (hit : mixed A ⟪u,v⟫) :
    topOf A hu = point A.t A.B A.H ∨ A.t.table.lt (topOf A hu) (topOf A hv) := by
  rcases hit with num | inside'
  · left
    have bot : π₁ u = base A.w := by simpa only [pi₁_pair] using num.1
    exact Subtype.ext (bot.trans A.hb.symm)
  rw [pi₁_pair,pi₂_pair,inside_iff A hu hv] at inside'
  exact .inr (A.t.table.lt_of_lt_of_le inside'.2 (spine_bound A hv inside'.1))

theorem choose_boundary (mark : Marks A T S a) (gap : Gap A.w a)
    (hv : A.L.valid (point A.t T 0) v) (old : mixed A ⟪v,a⟫) :
    ∃ b, A.t.table.lt (point A.t A.B A.H) b ∧
      A.t.table.lt b (point A.t S 0) ∧ A.t.table.le (topOf A hv) b := by
  obtain ⟨x,large,low⟩ := (gap_at A mark).mp gap
  by_cases le : A.t.table.le (topOf A hv) x
  · exact ⟨x,large,low,le⟩
  have less : A.t.table.lt x (topOf A hv) := le
  exact ⟨topOf A hv,A.t.table.lt_trans large less,(mark_iff A mark hv).mp old,A.t.table.le_refl _⟩

/-- This weak inequality between the bound's top and the storage boundary
survives later moves. It is enough even when the bound is numerical. -/
def Encloses (w v r : V) := leq w (π₁ v) (boundary r)

instance encloses_def : ℒₒᵣ-relation₃[V] Encloses := by
  unfold Encloses
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := boundary); infer_instance

theorem in_range (hu : A.L.valid (point A.t T 0) u)
    (hv : A.L.valid (point A.t T 0) v) (hr : A.L.valid (point A.t T 0) r)
    (above : ¬leq A.w (boundary r) (base A.w)) (encl : Encloses A.w v r)
    (hit : mixed A ⟪u,v⟫) : ¬leq A.w (boundary r) (π₁ u) := by
  let cut : Labels (carrier A.w) := ⟨boundary r,((raw A).ordered.coherent A.t hr).1⟩
  have h : A.t.table.lt (point A.t A.B A.H) cut := by
    intro bad
    apply above
    rw [← A.hb]
    exact (A.t.rep.le cut (point A.t A.B A.H)).mpr bad
  have lt : A.t.table.lt (topOf A hu) cut := by
    rcases under_top A hu hv hit with bot|low
    · rw [bot]; exact h
    exact A.t.table.lt_of_lt_of_le low ((A.t.rep.le (topOf A hv) cut).mp encl)
  exact fun bad => lt ((A.t.rep.le cut (topOf A hu)).mp bad)

theorem move_encloses {g : Word A} (hv : A.L.valid (point A.t T 0) v)
    (hr : A.L.valid (point A.t T 0) r) (encl : Encloses A.w v r)
    (go : Named.Move A T X g) :
    Encloses A.w (A.L.push g (point A.t T 0) (point A.t X 0) v)
      (A.L.push g (point A.t T 0) (point A.t X 0) r) := by
  have live := go.dst.edge.target.start
  have vr := A.L.push_valid g hr go.le live
  have vv := A.L.push_valid g hv go.le live
  let i : Labels (carrier A.w) := ⟨boundary r,((raw A).ordered.coherent A.t hr).1⟩
  let j : Labels (carrier A.w) := ⟨_,((raw A).ordered.coherent A.t vr).1⟩
  have eq := (((raw A).ordered.coherent A.t hr).2 _ _ (live_of A.hb g go.le live)).1
  change level A.w j (zget (code A.w g.length g.code) i) at eq
  rw [eval_action g i] at eq
  have new := (A.t.rep.tied j (g.fn i)).mp eq
  have top := top_move A hv g go.le live
  exact (A.t.rep.le (topOf A vv) j).mpr
    (A.t.table.le_trans top.1 (A.t.table.le_trans (g.map.le ((A.t.rep.le (topOf A hv) i).mp encl)) new.2))

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
