module

public import Cardinals.Triples.AmbientSlots
public import Cardinals.Triples.Twins

/-!
# Two regions are indiscernible as sets in the ambient quotient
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

variable {P : V → Prop} {C : Templates V}
open FFL.FirstOrder.SetTheory

theorem compare_outer (tab : C.Built N (N+1) T) (sat : Compositional B P)
    (big : T+N ≤ B) (agree : AgreesBelow B P a d)
    (wrap : ∀ u ≤ T, withRow C u+1 ≤ B) (room : OuterRoom k N)
    (w : Profile.World (interp P 1)) (de : ℒₒᵣ-relation (interp P 1))
    (hx : ExactRow P a x) (hy : ExactRow P d y)
    (sf : IsSemisentence ℒₛₑₜ (n+1) c) (h : c+(n+1) ≤ k) (old : OldArgs P a I) :
    evalAt T P c (n+1) (prepend x I) ↔ evalAt T P c (n+1) (prepend y I) := by
  let u := lookup T (outerCode n c) (1+1)
  have bound : u ≤ T := (get_le _ _).trans (get_le _ _)
  have form := tab.form (sf.isSemiformula.subst (outer_vec n)) (room.2 n c h)
  have eq (r z : V) (hz : ExactRow P r z) :
      (∃ p, ExactRow P r p ∧ P ⟪u,1+1,prepend p (prepend r I)⟫) ↔
        evalAt T P c (n+1) (prepend z I) := by
    have same : Equivalent (interp P 1) I I := fun _ => w.refl _
    constructor
    · rintro ⟨p,hp,yes⟩
      exact ((tab.truth sat big).exchange de w sf.isSemiformula (h.trans room.1)
        (same.cons (hp.same hz w))).mp ((outer_read tab sat big room sf h p r I).mp yes)
    exact fun yes => ⟨z,hz,(outer_read tab sat big room sf h z r I).mpr yes⟩
  exact (eq a x hx).symm.trans ((transfer_row C sat agree form (wrap u bound) old).trans (eq d y hy))

theorem ExactRow.mem (w : Profile.World (interp P 1)) (h : ExactRow P a x) (v : w.Sets) :
    v ∈ w.obj x h.good ↔ ∃ i, interp P 0 i a ∧ ∃ g : Good (interp P 1) i, w.obj i g = v := by
  obtain ⟨p,gp,rfl⟩ := w.onto v
  constructor
  · intro hit
    obtain ⟨j,hj,ij⟩ := w.obj_mem.mp hit
    obtain ⟨oj,gj⟩ := (h j).mp hj
    exact ⟨j,oj,gj,w.obj_eq.mpr ij.symm⟩
  rintro ⟨i,o,g,e⟩
  rw [← e]
  exact w.literal ((h i).mpr ⟨o,g⟩)

theorem ExactRow.args (w : Profile.World (interp P 1)) (h : ExactRow P a x)
    (zero : interp P 0 0 a) {j : ℕ} (e : Fin j → w.Sets) (he : ∀ i, e i ∈ w.obj x h.good) :
    ∃ I, OldArgs P a I ∧ NamesFor (ambient w) I e := by
  induction j with
  | zero =>
    refine ⟨0,?_,fun i => Fin.elim0 i⟩
    intro i
    rw [zget_far zero_le]
    exact zero
  | succ j ih =>
    obtain ⟨I,old,names⟩ := ih (Matrix.vecTail e) (fun i => he i.succ)
    obtain ⟨p,o,g,eq⟩ := (h.mem w _).mp (he 0)
    have more := names.push g
    change NamesFor (ambient w) _ (w.obj p g :> Matrix.vecTail e) at more
    rw [eq,show (e 0 :> Matrix.vecTail e) = e from Matrix.cons_head_tail e] at more
    exact ⟨_,old.cons o,more⟩

theorem region_twins (tab : C.Built N (N+1) T) (sat : Compositional B P)
    (big : T+N ≤ B) (agree : AgreesBelow B P a d)
    (wrap : ∀ u ≤ T, withRow C u+1 ≤ B) (room : OuterRoom k N)
    (w : Profile.World (interp P 1)) (de : ℒₒᵣ-relation (interp P 1))
    (hx : ExactRow P a x) (hy : ExactRow P d y)
    (zero : interp P 0 0 a) (large : Profile.Bottom.Large k) :
    Cardinals.Twins (w.obj x hx.good) (w.obj y hy.good) := by
  intro j φ e he
  obtain ⟨I,old,names⟩ := hx.args w zero e he
  have sf := Language.IsSemisentence.quote (V := V) φ
  have bd : (⌜φ⌝ : V)+↑(j+1) ≤ k := by
    rw [Sentence.quote_eq_encode,← Nat.cast_add]
    exact large _
  have read (p : V) (hp : Good (interp P 1) p) :=
    (tab.truth sat big).read_standard φ (names.push hp) (bd.trans room.1)
  refine (read x hx.good).symm.trans (Iff.trans ?_ (read y hy.good))
  rw [Nat.cast_succ] at sf bd ⊢
  exact compare_outer tab sat big agree wrap room w de hx hy sf bd old

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
