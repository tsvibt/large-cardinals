module

public import Cardinals.Triples.SelectEnvelope

/-!
# The transitive substructure of sets with old representatives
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

open FFL.FirstOrder.SetTheory

namespace Profile.Bottom

/-- The domain consists of ambient sets with at least one old name.
All equality and membership tests use the ambient quotient. -/
structure Interior (P : V → Prop) (s a d b : V) : Prop where
  system : System P b
  numbers : interp P 0 b a
  region : Regions P s a d
  bounds : OldBounds P a
  copies : OldCollectors P a

variable {P : V → Prop}

namespace Interior
variable (K : Interior P s a d b)

def Holds (u : K.system.world.Sets) : Prop :=
  ∃ x, interp P 0 x a ∧ ∃ h : Good (interp P 1) x, K.system.world.obj x h = u

def Sets := {u : K.system.world.Sets // K.Holds u}

def obj (x : V) (hx : interp P 0 x a) (gx : Good (interp P 1) x) : K.Sets :=
  ⟨K.system.world.obj x gx,x,hx,gx,rfl⟩

theorem onto (u : K.Sets) :
    ∃ x, ∃ h : interp P 0 x a, ∃ g : Good (interp P 1) x, K.obj x h g = u := by
  obtain ⟨x,h,g,e⟩ := u.property
  exact ⟨x,h,g,Subtype.ext e⟩

theorem transitive {u v : K.system.world.Sets} (hu : K.Holds u) (hv : v ∈ u) : K.Holds v := by
  obtain ⟨x,ox,gx,rfl⟩ := hu
  obtain ⟨i,gi,rfl⟩ := K.system.world.onto v
  obtain ⟨j,hj,ij⟩ := K.system.world.obj_mem.mp hv
  exact ⟨j,K.region.closed _ _ hj ox,K.system.world.down gx hj,K.system.world.obj_eq.mpr ij.symm⟩

instance setStructure : SetStructure K.Sets where
  mem u v := v.val ∈ u.val

theorem obj_eq {ox : interp P 0 x a} {oy : interp P 0 y a}
    {gx : Good (interp P 1) x} {gy : Good (interp P 1) y} :
    K.obj x ox gx = K.obj y oy gy ↔ Related (interp P 1) x y :=
  ⟨fun e => K.system.world.obj_eq.mp (congrArg Subtype.val e),
    fun h => Subtype.ext (K.system.world.obj_eq.mpr h)⟩

theorem obj_mem {ox : interp P 0 x a} {oy : interp P 0 y a}
    {gx : Good (interp P 1) x} {gy : Good (interp P 1) y} :
    K.obj x ox gx ∈ K.obj y oy gy ↔ Member (interp P 1) x y := Iff.rfl

def zero : K.Sets := K.obj 0 (K.region.numbers 0 zero_le)
  (K.system.world.down K.system.good K.system.base)

instance inhabited : Nonempty K.Sets := ⟨K.zero⟩

theorem emptySet : ∃ u : K.Sets, ∀ v, v ∉ u := by
  refine ⟨K.zero,fun v => ?_⟩
  obtain ⟨i,oi,gi,rfl⟩ := K.onto v
  intro h
  obtain ⟨j,hj,_⟩ := K.obj_mem.mp h
  exact K.system.empty j hj

theorem extensionality (u v : K.Sets) : u = v ↔ ∀ t, t ∈ u ↔ t ∈ v := by
  constructor
  · rintro rfl t
    rfl
  intro eq
  apply Subtype.ext
  apply (K.system.world.extensionality _ _).mpr
  intro t
  exact ⟨fun h => (eq ⟨t,K.transitive u.property h⟩).mp h,
    fun h => (eq ⟨t,K.transitive v.property h⟩).mpr h⟩

theorem foundation (u : K.Sets) (ne : ∃ v, v ∈ u) : ∃ v ∈ u, ∀ t ∈ u, t ∉ v := by
  obtain ⟨v,h⟩ := ne
  obtain ⟨w,hw,minimal⟩ := K.system.world.foundation u.val ⟨v.val,h⟩
  exact ⟨⟨w,K.transitive u.property hw⟩,hw,fun t => minimal t.val⟩

def naturals : K.Sets := K.obj b K.numbers K.system.good

theorem infinity : Closed K.naturals := by
  constructor
  · intro e he
    apply K.system.closed.1 e.val
    exact fun t h => he ⟨t,K.transitive e.property h⟩ h
  intro u hu v hv
  apply K.system.closed.2 u.val hu v.val
  intro t
  constructor
  · intro h
    rcases (hv ⟨t,K.transitive v.property h⟩).mp h with eq | mem
    · exact .inl (congrArg Subtype.val eq)
    exact .inr mem
  rintro (rfl|h)
  · exact (hv u).mpr (.inl rfl)
  exact (hv ⟨t,K.transitive u.property h⟩).mpr (.inr h)

end Interior
end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
