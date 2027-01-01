module

public import Cardinals.Triples.SequenceStrongSat
public import Cardinals.Triples.SequenceReflectionMahlo

/-! Transfer an entire iteration to the inner universe by induction in the ambient model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

namespace InnerClub

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {L : Twins.ClassOrder V} {κ α : World C}
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C) (cert : ∀ x : V, C x → L.Certified x)

include c defC cert

/-- The support need not lie in the inner model. Separate the bad
indices below or equal to α in V and apply Foundation there. At the
least bad index, the inner model can assemble its own support. -/
theorem strongThrough (oa : IsOrdinal α) (hit : L.Through κ.val α.val) :
    StrongThrough κ α := by
  obtain ⟨R,p,s⟩ := hit
  have rel := strongInside_def defC κ.val
  obtain ⟨B,mem⟩ := separation_exists (succ α.val)
    (fun a => ∃ x : V, C x ∧ ⟨x,a⟩ₖ ∈ R ∧ ¬ StrongInside C κ.val x a) (by definability)
  by_contra fail
  have : IsNonempty B := ⟨α.val,(mem _).mpr
    ⟨mem_succ_self _,κ.val,κ.property,p,mt (strongInside_iff κ κ α).mp fail⟩⟩
  obtain ⟨d,hd,minimal⟩ := foundation B
  obtain ⟨da,x,cx,q,no⟩ := (mem d).mp hd
  have o := (c.ordinal_iff α).mpr oa
  have os : IsOrdinal (succ α.val) := inferInstance
  have od : IsOrdinal d := IsOrdinal.of_mem da
  let u : World C := ⟨x,cx⟩
  let v : World C := ⟨d,c.ord d od⟩
  obtain ⟨good,step⟩ := s x d q
  have ou : IsOrdinal u := (c.ordinal_iff _).mp good.1
  have ov : IsOrdinal v := (c.ordinal_iff _).mp od
  apply no
  apply (strongInside_iff κ u v).mpr
  refine unfold_strongThrough.mpr ⟨c.inaccessible cert good,?_⟩
  intro b hb D club
  obtain ⟨y,hy,byy,t⟩ := step b.val hb D.val (cert _ D.property) ((c.club_iff u D).mpr club)
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  refine ⟨z,hz,byy,(strongInside_iff κ z b).mp ?_⟩
  by_contra bad
  exact minimal b.val ((mem _).mpr ⟨os.transitive d da _ hb,z.val,z.property,t,bad⟩) hb

theorem strongDiagonal (hit : L.Through κ.val κ.val) : StrongThrough κ κ :=
  c.strongThrough defC cert (c.inaccessible_of_through cert hit).1 hit

theorem strongClub (diagonal : ∀ D : V, L.Certified D → Club κ.val D →
      ∀ a ∈ κ.val, ∃ y ∈ D, a ∈ y ∧ L.Through y y) :
    ∀ D : World C, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ StrongThrough y y := by
  intro D club a ha
  obtain ⟨y,hy,ay,h⟩ := diagonal D.val (cert _ D.property) ((c.club_iff _ _).mpr club) a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.strongDiagonal defC cert h⟩

end InnerClub

end Cardinals.Triples.Construct
end
