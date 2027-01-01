module

public import Cardinals.Triples.BoundedSlots

/-!
# One fresh numerical name per bounded search

The request turns an arbitrary present value into a named entry.
The name is chosen before the trial and the numerical output after
it. No open extension, truth comparison, or common numerical output
is required of the decoder.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded
open Code Code.Internal

/-- Time and table for reading a numerical slot. -/
structure Frame (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  g : M
  a : M
  m : M
  t : Valid false g a m
  B : M
  H : M
  S : M

def Frame.live (f : Frame M) (i : M) : Prop := Present f.t f.H f.B (point f.t f.S 0) i

def Frame.fires (f : Frame M) (pos : Bool) (c v : M) : Prop :=
  (vector f.t f.B f.H).valid (point f.t f.S 0) v ∧
    (search f.t f.B f.H pos c).holds f.S v

variable {n : ℕ} {Q : Requests M} {T : Trials M} {u : M}
    {bot : M → Prop} {value : M → M → M} {pos : Bool} {c b : M} {ρ : Fin n → M}

/-- A record package may include other qualifications. The last implication
in 'write' concerns the new package alone. Old tests survive the addition
of *any* present value to the fresh slot. -/
structure Request (Q : Requests M) (T : Trials M) (u : M)
    (bot : M → Prop) (value : M → M → M) (pos : Bool) (c b : M) (ρ : Fin n → M) where
  key : M
  ready : ∀ p ∈ Q.need ⟪1,key⟫, Q.chosen T u p
  write : ∀ g, Extends (Q.need ⟪1,key⟫) g →
    ∃ z, Q.eligible ⟪1,key⟫ z ∧ ∀ h l, ∃ H L, ∀ w, T.room H L w → T.fits g w →
      ∃ f : Frame M, f.live (value w b) ∧ (∀ j, f.live (value w (ρ j))) ∧
        ∀ i, f.live i → ∃ v, T.room h l v ∧ T.fits g v ∧
          (f.fires pos c (value w b ∷ i ∷ matrixToVec (value w ∘ ρ)) →
            T.fits (Q.package ⟪1,key⟫ z) v)
  read : ∀ z, Q.eligible ⟪1,key⟫ z →
    ∃ i, ((∀ p ∈ Q.package ⟪1,key⟫ z, Q.chosen T u p) → bot i) ∧
      ∃ h l, ∀ w, T.room h l w → T.fits (Q.need ⟪1,key⟫) w →
        T.fits (Q.package ⟪1,key⟫ z) w →
          query pos c (value w b ∷ value w i ∷ matrixToVec (value w ∘ ρ))

namespace Request
variable (r : Request Q T u bot value pos c b ρ)

theorem dense {g : M} (op : T.Open g) (inc : Extends (Q.need ⟪1,r.key⟫) g) :
    ∃ z, Q.eligible ⟪1,r.key⟫ z ∧ T.Open (g ∪ Q.package ⟪1,r.key⟫ z) := by
  obtain ⟨z,hz,write⟩ := r.write g inc
  refine ⟨z,hz,fun h l => ?_⟩
  obtain ⟨H,L,fill⟩ := write h l
  obtain ⟨w,room,good⟩ := op H L
  obtain ⟨f,hb,hv,put⟩ := fill w room good
  obtain ⟨i,valid,yes⟩ := extend f.S pos c (value w ∘ ρ) hb hv
  have hi := (valid_iff (t := f.t) (B := f.B) (H := f.H) (x := point f.t f.S 0)
    (value w b :> i :> (value w ∘ ρ))).mp valid 1
  obtain ⟨v,room',old,new⟩ := put i hi
  exact ⟨v,room',fun p hp => (mem_cup_iff.mp hp).elim (old p) (new ⟨valid,yes⟩ p)⟩

include r in
theorem select (hs : T.Open u) :
    ∃ i, bot i ∧ (Q.plan T).Supports u (fun w =>
      pick pos c (value w b) (matrixToVec (value w ∘ ρ)) (value w i)) := by
  obtain ⟨z,hz,chosen⟩ := Q.record T hs r.ready (fun _ op inc => r.dense op inc)
  obtain ⟨i,hi,h,l,read⟩ := r.read z hz
  refine ⟨i,hi chosen,Q.need ⟪1,r.key⟫ ∪ Q.package ⟪1,r.key⟫ z,
    fun p hp => (mem_cup_iff.mp hp).elim (r.ready p) (chosen p),h,l,?_⟩
  intro w room ok
  have test := read w room (fun p hp => ok p (mem_cup_iff.mpr (.inl hp)))
    (fun p hp => ok p (mem_cup_iff.mpr (.inr hp)))
  simpa [query] using test

end Request
end Bounded

end Cardinals.Triples.Selection
end
