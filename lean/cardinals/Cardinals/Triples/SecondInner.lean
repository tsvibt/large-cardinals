module

public import Cardinals.Triples.SecondThrough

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
theorem secondThrough (oa : IsOrdinal α) (hit : Second L κ.val α.val) :
    SecondThrough κ α := by
  obtain ⟨R,p,s⟩ := hit
  have rel := secondInside_def defC κ.val
  obtain ⟨B,mem⟩ := separation_exists (succ α.val)
    (fun a => ∃ x : V, C x ∧ ⟨x,a⟩ₖ ∈ R ∧ ¬ SecondInside C κ.val x a) (by definability)
  by_contra fail
  have : IsNonempty B := ⟨α.val,(mem _).mpr
    ⟨mem_succ_self _,κ.val,κ.property,p,mt (secondInside_iff κ κ α).mp fail⟩⟩
  obtain ⟨d,hd,minimal⟩ := foundation B
  obtain ⟨da,x,cx,q,no⟩ := (mem d).mp hd
  have o := (c.ordinal_iff α).mpr oa
  have os : IsOrdinal (succ α.val) := inferInstance
  have od : IsOrdinal d := IsOrdinal.of_mem da
  let u : World C := ⟨x,cx⟩
  let v : World C := ⟨d,c.ord d od⟩
  obtain ⟨good,step⟩ := s x d q
  have base : StrongThrough u u := c.strongDiagonal defC cert ((L.through_iff _ _).mp good)
  have ou : IsOrdinal u := base.inaccessible.1
  have ov : IsOrdinal v := (c.ordinal_iff _).mp od
  apply no
  apply (secondInside_iff κ u v).mpr
  refine unfold_secondThrough.mpr ⟨base,?_⟩
  intro b hb D club
  obtain ⟨y,hy,byy,t⟩ := step b.val hb D.val (cert _ D.property) ((c.club_iff u D).mpr club)
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  refine ⟨z,hz,byy,(secondInside_iff κ z b).mp ?_⟩
  by_contra bad
  exact minimal b.val ((mem _).mpr ⟨os.transitive d da _ hb,z.val,z.property,t,bad⟩) hb

theorem secondDiagonal (hit : Second L κ.val κ.val) : SecondThrough κ κ :=
  c.secondThrough defC cert (c.inaccessible_of_through cert (Second.base hit)).1 hit

theorem secondClub (diagonal : ∀ D : V, L.Certified D → Club κ.val D →
      ∀ a ∈ κ.val, ∃ y ∈ D, a ∈ y ∧ Second L y y) :
    ∀ D : World C, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ SecondThrough y y := by
  intro D club a ha
  obtain ⟨y,hy,ay,h⟩ := diagonal D.val (cert _ D.property) ((c.club_iff _ _).mpr club) a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.secondDiagonal defC cert h⟩

end InnerClub

namespace InnerClub

open OrdinalRun SecondReflection

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C)
  {σ : SetTheorySemisentence 2} (h : Functional V σ)
  (values : ∀ x : V, C x → ∃ b : V, At σ b x)

include c defC h values

theorem second_of_success {κ : World C} (ok : V ⊧/![κ.val] (success σ)) :
    SecondSuccess κ := by
  have cert (x : V) (hx : C x) := (h.certified_iff _).mpr (values _ hx)
  obtain ⟨_,hit,unb,diag⟩ := (success_iff h _).mp ok
  refine ⟨c.secondDiagonal defC cert hit,?_,c.secondClub defC cert
    (fun _ ht => diag _ ((h.certified_iff _).mp ht))⟩
  intro a ha
  obtain ⟨y,hy,ay,t⟩ := unb a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.secondDiagonal defC cert t⟩

theorem unbounded_second (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) :
    ∀ a : World C, IsOrdinal a → ∃ κ : World C, a ∈ κ ∧ SecondSuccess κ := by
  intro a oa
  obtain ⟨k,ak,y⟩ := (above_iff σ _).mp ((assertion_iff σ).mp ok a.val) ((c.ordinal_iff _).mpr oa)
  obtain ⟨_,hit,_⟩ := (success_iff h _).mp y
  obtain ⟨R,p,s⟩ := Second.base hit
  exact ⟨⟨k,c.ord _ (s _ _ p).1.1⟩,ak,c.second_of_success defC h values y⟩

theorem models_second (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) :
    (World C)↓[ℒₛₑₜ] ⊧ secondAssertion :=
  secondAssertion_iff.mpr (c.unbounded_second defC h values ok)

end InnerClub

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

local notation "𝒲" => World (Member (V := V) ops)

include h in
theorem ClosedList.models_second [𝒲↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (ok : V↓[ℒₛₑₜ] ⊧ SecondReflection.assertion (Catalogue.step (program ops))) :
    𝒲↓[ℒₛₑₜ] ⊧ secondAssertion :=
  h.innerClub.models_second (Catalogue.listed_def _) (Catalogue.functional (deterministic ops))
    (fun _ hx => hx) ok

end Cardinals.Triples.Construct
end
