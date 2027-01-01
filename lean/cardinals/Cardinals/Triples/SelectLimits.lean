module

public import Cardinals.Triples.SelectCopies

/-!
# Nonnumerical cutoffs are downward closed and directed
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

variable {P : V → Prop} {A : Trial V} {F₀ : Page V} {C : Condition V m s}

theorem Seen.under_spine (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N C A D b F₀) (room : probesFit N)
    (hx : x < s) (hy : y < s) (pos : π₁ (zget F₀.names y) ≠ base A.w) :
    interp P 0 x y ↔ A.t.table.lt (Window.topOf A (run.names x hx).1)
      (point A.t (Cell.spine (zget F₀.names y)) 0) := by
  rw [view.inside run Wire.has_forward room hx hy,Window.mixed,pi₁_pair,pi₂_pair,
    Window.inside_iff A (run.names _ hx).1 (run.names _ hy).1,and_iff_right pos]
  apply or_iff_right
  intro h
  exact pos (by simpa only [pi₂_pair] using h.2.1)

namespace Profile

theorem WireData.down (data : WireData P N s) (sat : Compositional N P)
    (pos : ¬Tagged P r) (low : interp P 0 x r) (mem : interp P 1 y x) : interp P 0 y r := by
  obtain ⟨_,D,_,real⟩ := data.selected
  let l := x+1+(y+1)+(r+1)
  let a := s+1+1+1+l
  have hr : r < a := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  have hx : x < a := (lt_add_one _).trans_le (le_self_add.trans (le_self_add.trans le_add_self))
  have hy : y < a := (lt_add_one _).trans_le (le_add_self.trans (le_self_add.trans le_add_self))
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 (0+1)
  have view : Seen P N a D b F₀ := eq
  have positive := view.off_base run path sat data.bound hr pos
  have hit : M.other.pos.holds F₀.col ⟪zget F₀.names y,zget F₀.names x⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using
      (view.read_pair run data.room (binary_rel (.inr rfl)) hy hx).mp mem
  exact (view.under_spine run data.room hy hr positive).mpr (M.t.table.lt_of_le_of_lt
    (Window.lower M (run.names _ hy).1 (run.names _ hx).1 hit)
    ((view.under_spine run data.room hx hr positive).mp low))

theorem WireData.directed (data : WireData P N s) (sat : Compositional N P)
    (rows : OldRows P (s+1)) (oldX : interp P 0 x (s+1)) (oldY : interp P 0 y (s+1)) :
    ∃ r, interp P 0 r (s+1) ∧ ¬ Tagged P r ∧ interp P 0 x r ∧ interp P 0 y r := by
  obtain ⟨_,D,_,real⟩ := data.selected
  have root : Rooted (cutCondition s) := fun _ _ _ _ h => h.1 0 zero_le
  obtain ⟨u,ou,xu,nu⟩ := rows x oldX
  obtain ⟨v,ov,yv,nv⟩ := rows y oldY
  have pu := (real.high_row root sat data.room data.bound nu).2
  have pv := (real.high_row root sat data.room data.bound nv).2
  let l := x+1+(y+1)+(u+1+(v+1))
  let a := s+1+1+1+l
  have left : x+1+(y+1) ≤ a := le_self_add.trans le_add_self
  have right : u+1+(v+1) ≤ a := le_add_self.trans le_add_self
  have hx : x < a := (lt_add_one _).trans_le (le_self_add.trans left)
  have hy : y < a := (lt_add_one _).trans_le (le_add_self.trans left)
  have hu : u < a := (lt_add_one _).trans_le (le_self_add.trans right)
  have hv : v < a := (lt_add_one _).trans_le (le_add_self.trans right)
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 (0+1)
  have view : Seen P N a D b F₀ := eq
  have up := view.off_base run path sat data.bound hu pu
  have vp := view.off_base run path sat data.bound hv pv
  have lx := (view.inside run Wire.has_forward data.room hx hu).mpr
    (under_mixed (run.names _ hx).1 (run.names _ hu).1 up (view.edge_under run data.room hx hu up xu))
  have ly := (view.inside run Wire.has_forward data.room hy hv).mpr
    (under_mixed (run.names _ hy).1 (run.names _ hv).1 vp (view.edge_under run data.room hy hv vp yv))
  rcases M.t.table.total (Window.topOf M (run.names _ hx).1)
      (Window.topOf M (run.names _ hy).1) with le | le
  · exact ⟨v,ov,pv,(view.under_spine run data.room hx hv vp).mpr (M.t.table.lt_of_le_of_lt
      le ((view.under_spine run data.room hy hv vp).mp ly)),ly⟩
  exact ⟨u,ou,pu,lx,(view.under_spine run data.room hy hu up).mpr (M.t.table.lt_of_le_of_lt
    le ((view.under_spine run data.room hx hu up).mp lx))⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
