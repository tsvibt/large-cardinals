module

public import Cardinals.Triples.PowerModel

/-!
# One step creates room for the successor of any current number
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
variable {A : Trial V} {F₀ : Page V} {P : V → Prop} {C : Condition V m s}
    {R : V → V → Prop} {ar : ℒₒᵣ-relation R}

def nextRel (i j : V) := i = j+1

theorem next_def : ℒₒᵣ-relation[V] nextRel := by
  unfold nextRel
  definability

theorem Seen.next_read (view : Seen P N s D b F₀)
    (run : Realizes nextRel N C A D b F₀) (room : probesFit N)
    (hx : x < s) (hy : y < s) (h : interp P 0 x y) :
    ∃ k, A.Number F₀.col (k+1) (zget F₀.names x) ∧ A.Number F₀.col k (zget F₀.names y) := by
  have plainFirst : firstSigns A = A.signs := by
    unfold firstSigns
    apply ite_eq_right
    rw [run.rel]
    rintro ⟨x,y,lt,e⟩
    change x = y+1 at e
    exact (not_lt_of_ge ((lt_add_one y).le.trans e.ge)) lt
  have hit : A.signs.pos.holds F₀.col ⟪zget F₀.names x,zget F₀.names y⟫ := by
    simpa [rawAtom,dispatch,Tuples.side,plainFirst] using (view.read_pair run room (binary_rel (.inl rfl)) hx hy).mp h
  change Cell.arithmetic A.w A.rel _ at hit
  simp only [Cell.arithmetic,pi₁_pair,pi₂_pair,run.rel,nextRel] at hit
  exact ⟨_,⟨(run.names x hx).1,(run.names x hx).2,hit.1,hit.2.2⟩,
    (run.names y hy).1,(run.names y hy).2,hit.2.1,rfl⟩

theorem certified.height (certifiedA : certified R ar N D A d b) : A.H = A.h := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := certifiedA
  rfl

theorem grow_number {w H h B T U : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    (eq : H = h) (high : 5+1 ≤ h) (av : Available t H h B T)
    (edge : Edge t h T U) (p : Present t H B (coord t T 0) k) :
    Present t H B (coord t U 0) (k+1) := by
  subst H
  obtain ⟨l,hl⟩ := le_iff_exists_add.mp (show 1 ≤ h from le_add_self.trans high)
  rw [add_comm] at hl
  subst h
  exact Present.mono (y := point t T (l+1)) (y' := point t U 0)
    (av.successor p) (t.table.le_of_lt (edge.sep le_rfl zero_le))

theorem next_label (run : Realizes R N (restrict R ar N D C) A D b F₀)
    (edge : Edge A.t A.h F₀.col U) (num : A.Number F₀.col k u) :
    ∃ v, A.Number U (k+1) v := by
  have now : Present A.t A.H A.B (coord A.t F₀.col 0) k := by
    have iff := (Ground.exact_domain A.t A.hb A.H A.B
      (Cell.policy A.t 5 A.B A.H A.hb (plain V) A.h) (point A.t F₀.col 0).property (n := k))
    exact iff.mpr ⟨u,⟨num.1,num.2.2⟩,fun _ v =>
      Ground.unique A.t A.hb A.H A.B _ v ⟨num.1,num.2.2⟩⟩
  exact A.number (grow_number run.seen.1.height A.high run.av edge now) le_rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
