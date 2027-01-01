module

public import Cardinals.Triples.WireInduction

/-!
# Definable binary sections of the three-input test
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

namespace Wire
open FFL.FirstOrder.SetTheory Cardinals.Omega
variable {U : Type*} [SetStructure U] [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭]

def sectionRel (X y u v : U) := ∃ p ∈ (ω : U), ∃ z ∈ (ω : U),
  Recorded X y u p ∧ Recorded X p v z ∧ ⟨0,z⟩ₖ ∈ X

theorem section_def (X y : U) : ℒₛₑₜ-relation (sectionRel X y) := by
  have := recorded_def X
  unfold sectionRel
  definability

end Wire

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

variable (wide : Along P s L) [L.NeBot]
include wide

theorem section_iff {X : A.system.world.Sets} (t : A.Tracks L X) (y u v : OmegaQ) :
    Wire.sectionRel X y.val u.val v.val ↔
      ⟨0,(Wire.code (Wire.code y u) v).val⟩ₖ ∈ X := by
  constructor
  · rintro ⟨p,hp,z,hz,h,k,m⟩
    let b : OmegaQ := ⟨p,(dom_iff _).mpr hp⟩
    let c : OmegaQ := ⟨z,(dom_iff _).mpr hz⟩
    have hb := (A.recorded_iff wide t y u b).mp h
    have hc := (A.recorded_iff wide t b v c).mp k
    rw [← hb,← hc]
    exact m
  let b := Wire.code y u
  let c := Wire.code b v
  exact fun m => ⟨b.val,(dom_iff _).mp b.dom,c.val,(dom_iff _).mp c.dom,
    (A.recorded_iff wide t y u b).mpr rfl,(A.recorded_iff wide t b v c).mpr rfl,m⟩

theorem query_on_pages {X : A.system.world.Sets} (t : A.Tracks L X) (y u v : OmegaQ) :
    ∀ᶠ G in L, query (A.project G y) (A.project G u) (A.project G v) ↔
      Wire.sectionRel X y.val u.val v.val := by
  let b := Wire.code y u
  let c := Wire.code b v
  refine (((A.project_code wide t y u).and (A.project_code wide t b v)).and
    ((A.project_zero wide).and (t 0 c))).mono ?_
  rintro G ⟨⟨h,k⟩,e,f⟩
  change A.project G b = _ at h
  change A.project G c = _ at k
  rw [Omega.Internal.val_zero,e,k,h,Wire.fetch] at f
  exact f.trans (A.section_iff wide t y u v).symm

include A in
theorem sections : A.Sections L := by
  obtain ⟨X,t⟩ := A.common_relation wide
  intro y
  refine ⟨Wire.sectionRel X y.val,Wire.section_def X y.val,fun u v => ?_⟩
  have test := A.query_on_pages wide (X := X) t y u v
  constructor
  · exact fun h => test.mono fun _ e => e.mpr h
  intro h
  obtain ⟨G,e,p⟩ := (test.and h).exists
  exact e.mp p

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
