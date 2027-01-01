module

public import Cardinals.Triples.AmbientPair
public import Cardinals.Triples.AmbientTruth
public import Cardinals.Triples.InnerOmega

/-!
# Assemble the coded regions and the ambient comparison in the same model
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Interior

open Profile.Matrix FFL.FirstOrder.SetTheory
variable {P : V → Prop} (K : Interior P s a d b)
variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.Wide↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

local notation "Outer" => K.system.world.Sets

theorem build_pair (el : Cardinals.Elementary K.into) (xd : interp P 0 x d)
    (hx : ExactRow P a x) (hy : ExactRow P d y)
    (tw : Cardinals.Twins (K.system.world.obj x hx.good) (K.system.world.obj y hy.good)) :
    ∃ w : K.Wide, ∃ D : Outer, AmbientPair K.into (fun t => t.val) w D := by
  let m := K.system.world
  let w := K.widePresentation.obj x ⟨xd,hx.good⟩
  let D := m.obj y hy.good
  have mem (v : Outer) : v ∈ w.val ↔ K.Holds v := hx.mem m v
  have code (v : K.Wide) : v ∈ w ↔ ∃ u, K.into u = v := by
    constructor
    · exact fun h => ⟨⟨v.val,(mem _).mp h⟩,rfl⟩
    rintro ⟨u,rfl⟩
    exact (mem _).mpr u.property
  have large (v : Outer) : v ∈ D ↔ ∃ u : K.Wide, u.val = v := by
    rw [show D = m.obj y hy.good from rfl,hy.mem m]
    constructor
    · exact fun h => ⟨⟨v,h⟩,rfl⟩
    rintro ⟨u,rfl⟩
    exact u.property
  refine ⟨w,D,⟨el,K.into_transitive,K.into_subsets,code,
    fun h => mem_irrefl w ((code w).mpr h)⟩,fun _ _ => Subtype.ext,
    fun _ _ => Iff.rfl,large,tw,(large _).mpr ⟨w,rfl⟩,?_,?_,?_⟩
  · exact ⟨fun _ hu _ hv => (mem _).mpr (K.transitive ((mem _).mp hu) hv)⟩
  · intro v hv
    obtain ⟨p,hp⟩ := K.full_power ⟨v,(mem _).mp hv⟩
    have eq : ℘ v = p.val := SetTheory.mem_ext_iff.mpr fun t => mem_power_iff.trans (hp t).symm
    rw [eq]
    exact (mem _).mpr p.property
  rw [← K.val_omega]
  exact (mem _).mpr (ω : K.Sets).property

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
