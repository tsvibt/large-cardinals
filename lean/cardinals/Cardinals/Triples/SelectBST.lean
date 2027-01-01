module

public import Cardinals.Triples.SelectInterior

/-!
# Basic set theory on the smaller domain with full ambient power sets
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

namespace Profile.Bottom.Interior

variable {P : V → Prop} (K : Interior P s a d b)

theorem pairing (u v : K.Sets) :
    ∃ p : K.Sets, ∀ t, t ∈ p ↔ t = u ∨ t = v := by
  obtain ⟨x,ox,gx,rfl⟩ := K.onto u
  obtain ⟨y,oy,gy,rfl⟩ := K.onto v
  obtain ⟨z,oz,gz,p⟩ := K.bounds.pair K.copies K.region K.system.world ox oy gx gy
  refine ⟨K.obj z oz gz,fun t => ?_⟩
  obtain ⟨i,oi,gi,rfl⟩ := K.onto t
  rw [K.obj_mem,K.obj_eq,K.obj_eq,p]

theorem unions (u : K.Sets) : ∃ p : K.Sets, ∀ t, t ∈ p ↔ ∃ v ∈ u, t ∈ v := by
  obtain ⟨x,ox,gx,rfl⟩ := K.onto u
  obtain ⟨z,oz,gz,p⟩ := K.bounds.union K.copies K.region K.system.world ox gx
  refine ⟨K.obj z oz gz,fun t => ?_⟩
  obtain ⟨i,oi,gi,rfl⟩ := K.onto t
  rw [K.obj_mem,p]
  constructor
  · rintro ⟨j,ij,k,kx,jk⟩
    exact ⟨K.obj k (K.region.closed _ _ kx ox) (K.system.world.down gx kx),
      K.system.world.literal kx,K.system.world.transport (K.system.world.refl i) jk ij⟩
  rintro ⟨v,vx,iv⟩
  obtain ⟨j,oj,gj,rfl⟩ := K.onto v
  exact ⟨j,iv,vx⟩

theorem full_power (u : K.Sets) :
    ∃ p : K.Sets, ∀ t : K.system.world.Sets, t ∈ p.val ↔ t ⊆ u.val := by
  obtain ⟨x,ox,gx,rfl⟩ := K.onto u
  obtain ⟨z,oz,gz,p⟩ := K.copies.powerset K.region K.system.world ox gx
  refine ⟨K.obj z oz gz,fun t => ?_⟩
  obtain ⟨i,gi,rfl⟩ := K.system.world.onto t
  change Member (interp P 1) i z ↔ K.system.world.obj i gi ⊆ K.system.world.obj x gx
  rw [p]
  constructor
  · intro sub y
    obtain ⟨j,gj,rfl⟩ := K.system.world.onto y
    exact sub j
  exact fun sub j hj => sub (K.system.world.obj j (K.system.world.subgood gi hj)) hj

theorem subset {u t : K.system.world.Sets} (hu : K.Holds u) (h : t ⊆ u) : K.Holds t := by
  obtain ⟨p,hp⟩ := K.full_power ⟨u,hu⟩
  exact K.transitive p.property ((hp t).mpr h)

theorem powerSet (u : K.Sets) : ∃ p : K.Sets, ∀ v, v ∈ p ↔ v ⊆ u := by
  obtain ⟨p,hp⟩ := K.full_power u
  refine ⟨p,fun v => (hp v.val).trans ?_⟩
  exact ⟨fun sub t => sub t.val,fun sub t ht => sub ⟨t,K.transitive v.property ht⟩ ht⟩

theorem bst : K.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro φ ax
  cases ax with
  | equality σ hs =>
    have he : K.Sets↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
    simpa using models_theory_iff.mp he _ hs
  | empty_set => simpa [SetTheory.IsEmpty] using K.emptySet
  | extensionality => simpa using K.extensionality
  | pairing => simpa using K.pairing
  | union => simpa using K.unions
  | power_set => simpa using K.powerSet
  | infinity => simpa [val_isSucc_iff,Closed] using
      (show ∃ I : K.Sets, Closed I from ⟨_,K.infinity⟩)
  | foundation => simpa [isNonempty_def] using K.foundation

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
