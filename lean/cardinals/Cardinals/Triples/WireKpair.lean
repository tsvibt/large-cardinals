module

public import Cardinals.Triples.WireCut

/-!
# Correctness of the raw test for a Kuratowski pair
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

variable {V : Type*}
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.World
open FFL.FirstOrder.SetTheory

variable {E : V → V → Prop} (w : World E) [w.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

theorem duo_iff (gz : Good E z) (gx : Good E x) (gy : Good E y) :
    Wire.Duo E z x y ↔ w.obj z gz = {w.obj x gx,w.obj y gy} := by
  rw [w.extensionality]
  constructor
  · intro d u
    obtain ⟨i,hi,rfl⟩ := w.onto u
    rw [w.obj_mem,SetTheory.mem_insert,SetTheory.mem_singleton_iff,w.obj_eq,w.obj_eq]
    exact d i hi
  intro h i hi
  have test := h (w.obj i hi)
  rw [w.obj_mem,SetTheory.mem_insert,SetTheory.mem_singleton_iff,w.obj_eq,w.obj_eq] at test
  exact test

theorem ordered_iff (gz : Good E z) (gx : Good E x) (gy : Good E y) :
    Wire.Ordered E z x y ↔ w.obj z gz = ⟨w.obj x gx,w.obj y gy⟩ₖ := by
  constructor
  · rintro ⟨u,v,gu,gv,h,k,g⟩
    rw [(w.duo_iff gz gu gv).mp g,(w.duo_iff gu gx gx).mp h,(w.duo_iff gv gx gy).mp k]
    simp [kpair]
  intro eq
  obtain ⟨u,gu,hu⟩ := w.onto {w.obj x gx}
  obtain ⟨v,gv,hv⟩ := w.onto {w.obj x gx,w.obj y gy}
  refine ⟨u,v,gu,gv,(w.duo_iff gu gx gx).mpr ?_,(w.duo_iff gv gx gy).mpr hv,
    (w.duo_iff gz gu gv).mpr ?_⟩
  · simp [hu]
  rw [hu,hv]
  exact eq

end Profile.World

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
