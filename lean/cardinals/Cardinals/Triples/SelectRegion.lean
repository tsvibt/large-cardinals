module

public import Cardinals.Triples.SelectTruth

/-!
# Nested regions in the selected predicate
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {P : V → Prop}
variable {A : Trial V} {F₀ : Page V} {C : Condition V m s}

theorem Seen.inside (view : Seen P N s D b F₀) (run : Realizes R N C A D b F₀)
    (fwd : Forward R) (room : probesFit N) (hx : x < s) (hy : y < s) :
    interp P 0 x y ↔ Window.mixed A ⟪zget F₀.names x,zget F₀.names y⟫ := by
  have first : firstSigns A = Window.signs A := by
    unfold firstSigns
    apply ite_eq_left
    rw [run.rel]
    exact fwd
  change _ ↔ (Window.signs A).pos.holds F₀.col _
  simpa [rawAtom,dispatch,Tuples.side,first] using
    view.read_pair run room (binary_rel (.inl rfl)) hx hy

/-- The second relation is raw membership. The first relation is read
with a distinguished marker as its second argument. -/
structure Regions (P : V → Prop) (s a d : V) : Prop where
  numbers : ∀ x ≤ s, interp P 0 x a
  left : ¬interp P 0 a a
  right : ¬interp P 0 d d
  between : interp P 0 a d
  nested : ∀ x, interp P 0 x a → interp P 0 x d
  closed : ∀ x y, interp P 1 x y → interp P 0 y a → interp P 0 x a
  outer : ∀ x y, interp P 1 x y → interp P 0 y d → interp P 0 x d

theorem Realized.regions (real : Realized R ar N D (cutCondition s) P)
    (fwd : Forward R) (room : probesFit N) : Regions P s (s+1) (s+1+1) := by
  suffices all : ∀ x y, (x ≤ s → interp P 0 x (s+1)) ∧
      ¬interp P 0 (s+1) (s+1) ∧ ¬interp P 0 (s+1+1) (s+1+1) ∧
      interp P 0 (s+1) (s+1+1) ∧ (interp P 0 x (s+1) → interp P 0 x (s+1+1)) ∧
      (interp P 1 x y → interp P 0 y (s+1) → interp P 0 x (s+1)) ∧
      (interp P 1 x y → interp P 0 y (s+1+1) → interp P 0 x (s+1+1)) by
    obtain ⟨_,l,r,bt,_⟩ := all 0 0
    exact ⟨fun x => (all x 0).1,l,r,bt,fun x => (all x 0).2.2.2.2.1,
      fun x y => (all x y).2.2.2.2.2.1,fun x y => (all x y).2.2.2.2.2.2⟩
  intro x y
  let t := s+1+1+1+(x+y+1)
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real (x+y+1) 0 0
  have view : Seen P N t D b F₀ := eq
  have hd : s+1+1 < t := (lt_add_one _).trans_le le_self_add
  have ha := (lt_add_one _).trans hd
  have hx : x < t := ((show x ≤ x+y from le_self_add).trans_lt (lt_add_one _)).trans_le le_add_self
  have hy : y < t := ((show y ≤ x+y from le_add_self).trans_lt (lt_add_one _)).trans_le le_add_self
  have mem : interp P 1 x y ↔ M.other.pos.holds F₀.col ⟪zget F₀.names x,zget F₀.names y⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using view.read_pair run room (binary_rel (.inr rfl)) hx hy
  have read := fun {i j} (hi : i < t) (hj : j < t) => view.inside run fwd room hi hj
  obtain ⟨nums,⟨S,O,U,p,f,L,ea,ed⟩,_⟩ := run.seen.2
  rw [read hx ha,read ha ha,read hd hd,read ha hd,read hx hd,mem,read hy ha,read hy hd,ea,ed]
  have vx := (run.names x hx).1
  have vy := (run.names y hy).1
  exact ⟨fun le => Window.below_base M L.av L.small vx (nums x le).2.2.1,
    Window.irreflexive M L.small,Window.irreflexive M L.large,Window.middle M L.first L.small L.large,
    Window.nested M L.first L.small L.large vx,Window.closed M L.small vx vy,Window.closed M L.large vx vy⟩

theorem Realized.cut_numerals (real : Realized R ar N D (cutCondition s) P)
    (room : probesFit N) : Numerals P R s := by
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real 0 0 0
  have view : Seen P N (s+1+1+1+0) D b F₀ := eq
  intro i hi j hj
  have low (u : V) (hu : u ≤ s) : u < s+1+1+1+0 :=
    (lt_succ_iff_le.mpr hu).trans_le (le_self_add.trans (le_self_add.trans le_self_add))
  have both := raw_numerals (A := M) (F₀ := F₀) (run.seen.2.1 i hi) (run.seen.2.1 j hj)
  rw [run.rel] at both
  exact ⟨(view.read_pair run room (binary_rel (.inl rfl)) (low i hi) (low j hj)).trans both.1,
    (view.read_pair run room (binary_rel (.inr rfl)) (low i hi) (low j hj)).trans both.2⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
