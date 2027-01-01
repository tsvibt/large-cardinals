module

public import Cardinals.Triples.NumEscape

/-!
# Simultaneous numerical readings on arbitrarily wide pages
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

def Along (P : V → Prop) (s : V) (L : Filter (Page V)) :=
  ∀ r, ∀ᶠ G in L, ∃ u ≥ r, ∃ T, Sample P s u 0 0 T G

omit [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭] in
include A in
theorem exists_along : ∃ L : Filter (Page V), L.NeBot ∧ Along P s L := by
  have source (r : V) : ∃ G, ∃ T, Sample P s r 0 0 T G := by
    obtain ⟨T,G,sm⟩ := A.sample r 0 0
    exact ⟨G,T,sm⟩
  choose g hg using source
  exact ⟨map g atTop,inferInstance,fun r => eventually_map.mpr
    ((eventually_ge_atTop r).mono fun u hu => ⟨u,hu,hg u⟩)⟩

theorem naming (x : OmegaQ) :
    ∃ i, ∃ hi : Good (interp P 1) i, Tagged P i ∧ A.system.world.obj i hi = x.val :=
  (A.system.omega_iff _).mp ((dom_iff _).mp x.dom)

def label (x : OmegaQ) : V := Classical.choose (A.naming x)
def project (G : Page V) (x : OmegaQ) : V := amount G (A.label x)

variable (wide : Along P s L)
include wide

theorem project_rep (x : OmegaQ) (hi : Good (interp P 1) i)
    (ni : Tagged P i) (eq : A.system.world.obj i hi = x.val) :
    ∀ᶠ G in L, A.project G x = amount G i := by
  obtain ⟨hj,nj,ej⟩ := Classical.choose_spec (A.naming x)
  apply (wide (A.label x+1+(i+1))).mono
  rintro G ⟨u,hu,T,sm⟩
  exact (A.comparison sm ((lt_add_one (A.label x)).trans_le (le_self_add.trans hu))
    ((lt_add_one i).trans_le (le_add_self.trans hu)) nj ni hj hi).1.mp (ej.trans eq.symm)

theorem project_image (n : V) : ∀ᶠ G in L, A.project G (A.image n) = n := by
  obtain ⟨r,_,room⟩ := A.wide n 0
  refine ((A.project_rep wide (A.image n) (A.marked n).2 (A.marked n).1 rfl).and (wide r)).mono ?_
  rintro G ⟨eq,u,hu,T,sm⟩
  exact eq.trans (A.track sm (fun i hi => (room i hi).trans_le hu) le_rfl)

theorem project_cmp (x y : OmegaQ) : ∀ᶠ G in L,
    (A.project G x = A.project G y ↔ x = y) ∧ (A.project G x < A.project G y ↔ x < y) := by
  obtain ⟨hi,ni,ei⟩ := Classical.choose_spec (A.naming x)
  change A.system.world.obj (A.label x) hi = x.val at ei
  obtain ⟨hj,nj,ej⟩ := Classical.choose_spec (A.naming y)
  change A.system.world.obj (A.label y) hj = y.val at ej
  apply (wide (A.label x+1+(A.label y+1))).mono
  rintro G ⟨u,hu,T,sm⟩
  have t := A.comparison sm ((lt_add_one (A.label x)).trans_le (le_self_add.trans hu))
    ((lt_add_one (A.label y)).trans_le (le_add_self.trans hu)) ni nj hi hj
  rw [ei,ej] at t
  exact ⟨t.1.symm.trans (Omega.Internal.eq_iff_val _ _).symm,
    t.2.symm.trans (Omega.Internal.lt_iff _ _).symm⟩

theorem project_succ (x : OmegaQ) :
    ∀ᶠ G in L, A.project G (x+1) = A.project G x + 1 := by
  obtain ⟨hi,ni,ei⟩ := Classical.choose_spec (A.naming x)
  change A.system.world.obj (A.label x) hi = x.val at ei
  obtain ⟨j,step⟩ := ni
  have xi := (A.system.row (A.label x)).mpr ⟨⟨j,step⟩,hi⟩
  have yj := A.system.advance xi step
  obtain ⟨nj,hj⟩ := (A.system.row j).mp yj
  have eq : A.system.world.obj j hj = (x+1).val := by
    rw [Omega.Internal.val_add,Omega.Internal.val_one,plus_one ((dom_iff _).mp x.dom)]
    apply (A.system.world.extensionality _ _).mpr
    intro u
    rw [A.system.is_succ xi yj step,mem_succ_iff,ei]
  refine ((A.project_rep wide _ hj nj eq).and (wide (j+1+(A.label x+1)))).mono ?_
  rintro G ⟨e,u,hu,T,sm⟩
  exact e.trans ((sm.compare ((lt_add_one j).trans_le (le_self_add.trans hu))
    ((lt_add_one (A.label x)).trans_le (le_add_self.trans hu)) nj ⟨j,step⟩).1.mp step)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
