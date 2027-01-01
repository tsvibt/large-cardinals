module

public import Cardinals.Triples.WireTable
public import Cardinals.Triples.WireWalk

/-!
# Representability of agreement on each pair index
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


def Tracks (L : Filter (Page V)) (X : A.system.world.Sets) :=
  ∀ x y : OmegaQ, ∀ᶠ G in L,
    Wire.rel (A.project G x) (A.project G y) ↔ ⟨x.val,y.val⟩ₖ ∈ X

def GoodIndex (L : Filter (Page V)) (n : OmegaQ) :=
  ∀ x y : OmegaQ, ⟪x,y⟫ = n → ∀ᶠ G in L,
    A.project G (Wire.block n) = Wire.code (A.project G x) (A.project G y)

variable (wide : Along P s L) {X : A.system.world.Sets} (t : A.Tracks L X)
include wide t

theorem read_on_page (x y z : OmegaQ) : ∀ᶠ G in L,
    A.project G z = Wire.code (A.project G x) (A.project G y) ↔
    Wire.Recorded X x.val y.val z.val := by
  have hit := ((t (x+1) z).and (A.project_cmp wide (x+1) z)).and
    ((t (y+1) (z+1)).and (A.project_cmp wide (y+1) (z+1)))
  refine (hit.and ((A.project_succ wide x).and ((A.project_succ wide y).and
    (A.project_succ wide z)))).mono ?_
  rintro G ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e,f,g⟩
  rw [← Wire.read_iff,Wire.reads,← e,← f,← g,a,b.2,c,d.2,
    Omega.Internal.lt_iff,Omega.Internal.lt_iff,Omega.Internal.val_add,
    Omega.Internal.val_add,Omega.Internal.val_add,Omega.Internal.val_one]
  rfl

theorem good_coded [L.NeBot] : A.Coded (A.GoodIndex L) := by
  refine A.coded_of_def (Wire.Row X) (Wire.row_def X) ?_
  intro n
  rw [Wire.row_iff]
  constructor
  · intro h x y eq
    exact (A.read_on_page wide t x y (Wire.block n)).mono fun _ test => test.mpr (h x y eq)
  intro h x y eq
  obtain ⟨G,p,q⟩ := ((A.read_on_page wide t x y (Wire.block n)).and (h x y eq)).exists
  exact p.mp q

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
