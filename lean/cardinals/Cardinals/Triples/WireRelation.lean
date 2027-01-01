module

public import Cardinals.Triples.WireKpair
public import Cardinals.Triples.NumCriterion

/-!
# One set for all the binary readings on common pages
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}


variable (wide : Along P s L)
include wide

theorem project_rel (x y : OmegaQ) (hi : Good (interp P 1) i) (hj : Good (interp P 1) j)
    (ni : Tagged P i) (nj : Tagged P j) (ei : A.system.world.obj i hi = x.val)
    (ej : A.system.world.obj j hj = y.val) :
    ∀ᶠ G in L, Wire.rel (A.project G x) (A.project G y) ↔ interp P 0 i j := by
  refine (((A.project_rep wide x hi ni ei).and (A.project_rep wide y hj nj ej)).and
    (wide (i+1+(j+1)))).mono ?_
  rintro G ⟨⟨e,f⟩,u,hu,T,sm⟩
  rw [e,f]
  exact (sm.reading ((lt_add_one _).trans_le (le_self_add.trans hu))
    ((lt_add_one _).trans_le (le_add_self.trans hu)) ni nj).1.symm

omit wide in
theorem record_pairs : ∃ X : A.system.world.Sets, ∀ r (hr : Good (interp P 1) r),
    A.system.world.obj r hr ∈ X ↔
      A.system.world.obj r hr ∈ (ω ×ˢ ω : A.system.world.Sets) ∧ Wire.selected P a r := by
  let w := A.system.world
  let test (z : w.Sets) := ∃ y x, interp P 0 x y ∧
    ∃ hx : interp P 1 x a, ∃ hy : interp P 1 y a,
      z = ⟨w.obj x (w.down A.system.good hx),w.obj y (w.down A.system.good hy)⟩ₖ
  have e (r : V) (hr : Good (interp P 1) r) :
      Wire.selected P a r ↔ test (w.obj r hr) := by
    constructor
    · rintro ⟨y,x,h,hx,hy,p⟩
      exact ⟨y,x,h,hx,hy,(w.ordered_iff hr _ _).mp p⟩
    rintro ⟨y,x,h,hx,hy,p⟩
    exact ⟨y,x,h,hx,hy,(w.ordered_iff hr (w.down A.system.good hx)
      (w.down A.system.good hy)).mpr p⟩
  obtain ⟨X,h⟩ := w.cut_on_quotient test (A.records a) e (ω ×ˢ ω)
  exact ⟨X,fun r hr => (h _).trans (and_congr Iff.rfl (e _ hr).symm)⟩

/-- One table decides the raw atom in both directions, simultaneously
for every pair. No ultrafilter is used. -/
theorem common_relation [L.NeBot] : ∃ X : A.system.world.Sets, ∀ x y : OmegaQ,
    ∀ᶠ G in L, Wire.rel (A.project G x) (A.project G y) ↔ ⟨x.val,y.val⟩ₖ ∈ X := by
  obtain ⟨X,record⟩ := A.record_pairs
  refine ⟨X,fun x y => ?_⟩
  obtain ⟨r,hr,er⟩ := A.system.world.onto ⟨x.val,y.val⟩ₖ
  have pair := record r hr
  rw [er] at pair
  have mem : ⟨x.val,y.val⟩ₖ ∈ (ω ×ˢ ω : A.system.world.Sets) :=
    mem_prod_iff.mpr ⟨_,(dom_iff _).mp x.dom,_,(dom_iff _).mp y.dom,rfl⟩
  by_cases yes : ⟨x.val,y.val⟩ₖ ∈ X
  · obtain ⟨j,i,h,ia,ja,p⟩ := ((pair.mp yes).2)
    obtain ⟨ni,hi⟩ := (A.system.row i).mp ia
    obtain ⟨nj,hj⟩ := (A.system.row j).mp ja
    obtain ⟨ei,ej⟩ := kpair_inj (((A.system.world.ordered_iff hr hi hj).mp p).symm.trans er)
    exact (A.project_rel wide x y hi hj ni nj ei ej).mono fun _ t => iff_of_true (t.mpr h) yes
  obtain ⟨i,hi,ni,ei⟩ := A.naming x
  obtain ⟨j,hj,nj,ej⟩ := A.naming y
  have no : ¬interp P 0 i j := by
    intro hit
    refine yes (pair.mpr ⟨mem,j,i,hit,(A.system.row _).mpr ⟨ni,hi⟩,
      (A.system.row _).mpr ⟨nj,hj⟩,(A.system.world.ordered_iff hr hi hj).mpr ?_⟩)
    rw [ei,ej,er]
  exact (A.project_rel wide x y hi hj ni nj ei ej).mono fun _ t => iff_of_false (mt t.mp no) yes

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
