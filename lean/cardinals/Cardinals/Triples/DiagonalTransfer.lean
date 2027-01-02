module

public import Cardinals.Triples.SecondInner
public import Cardinals.Triples.SequenceTransferSupport

/-! Restrict and pull back a supporting relation on a bounded rectangle. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

set_option maxHeartbeats 2500000

variable {U W : Type} {Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

open Iteration Twins.ClassOrder TwinRegions
variable {κ α b f C : W} {L : Twins.ClassOrder W} {M : Twins.ClassOrder Q}

/-- A supporting relation descends on any pair of ordinals. Every step
strictly decreases both coordinates, so bounding them loses no witnesses. -/
theorem transfer_iteration {P P' : SetTheorySemisentence 2}
    (base : ∀ x : W, IsOrdinal x → (Q ⊧/![i x,i x] P') → (W ⊧/![x,x] P))
    (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (oa : IsOrdinal α)
    (high : Iteration.Through P' M.cert (i κ) (i α)) : Iteration.Through P L.cert κ α := by
  obtain ⟨R,hit,supp⟩ := high
  obtain ⟨S,mem⟩ := p.pull_relation R (succ κ) (succ α)
  refine ⟨S,(mem _ _).mpr ⟨⟨mem_succ_self _,mem_succ_self _⟩,hit⟩,?_⟩
  intro x a pair
  obtain ⟨⟨hx,ha⟩,seen⟩ := (mem _ _).mp pair
  obtain ⟨good,advance⟩ := supp _ _ seen
  have ox : IsOrdinal x := IsOrdinal.of_mem hx
  refine ⟨base x ox good,?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,next⟩ := advance _ ((p.membership _ _).mpr hb) _ (cert _ c) (p.map_club club)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  have ok' : IsOrdinal (succ κ) := inferInstance
  have oa' : IsOrdinal (succ α) := inferInstance
  exact ⟨z,hz,(p.membership _ _).mp byy,(mem _ _).mpr
    ⟨⟨ok'.transitive _ hx _ (club.1 z hz),oa'.transitive _ ha _ hb⟩,next⟩⟩

end Cardinals.Triples.AmbientPair

namespace Cardinals.Triples.Construct
set_option maxHeartbeats 2500000
open Iteration
variable {V : Type} [SetStructure V] {C : V → Prop}

/-- The additional assignment is unused in the embedded formula. -/
def TestInside (P : SetTheorySemisentence 2) (C : V → Prop) (d x a : V) : Prop :=
  Sat C (Rewriting.emb (Iteration.throughDef P allSets)) ![x,a] (fun _ => d)

theorem testInside_def (P : SetTheorySemisentence 2) (defC : ℒₛₑₜ-predicate C) (d : V) :
    ℒₛₑₜ-relation (TestInside P C d) := by
  apply sat_def defC (Rewriting.emb (Iteration.throughDef P allSets)) (fun x y => ![x,y]) (fun _ => d)
  intro i
  have hi : i = 0 ∨ i = 1 := by decide +revert
  rcases hi with rfl | rfl
  · exact Language.DefinableFunction.projection 0
  exact Language.DefinableFunction.projection 1

theorem testInside_iff (P : SetTheorySemisentence 2) [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭]
    (d x a : World C) :
    TestInside P C d.val x.val a.val ↔ Through P allSets x a := by
  have h := eval_iff_sat (Rewriting.emb (Iteration.throughDef P allSets)) ![x,a] (fun _ => d)
  have e : (fun i => (![x,a] i).val) = ![x.val,a.val] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl <;> rfl
  rw [e,Semiformula.eval_emb] at h
  exact h.symm.trans (Iteration.through_iff _ _ _ _)

namespace InnerClub

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {L : Twins.ClassOrder V} {κ α : World C}
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C) (cert : ∀ x : V, C x → L.Certified x)

include c defC cert

/-- The support need not lie in the inner model. Separate the bad
indices below or equal to α in V and apply Foundation there. At the
least bad index, the inner model can assemble its own support. -/
theorem transfer_iteration {P P' : SetTheorySemisentence 2}
    (base : ∀ x : World C, IsOrdinal x → (V ⊧/![x.val,x.val] P) →
      ((World C) ⊧/![x,x] P'))
    (ok : IsOrdinal κ) (oa : IsOrdinal α) (hit : Through P L.cert κ.val α.val) :
    Through P' allSets κ α := by
  have k := (c.ordinal_iff κ).mpr ok
  have ks : IsOrdinal (succ κ.val) := inferInstance
  obtain ⟨R,p,s⟩ := hit
  have rel := testInside_def P' defC κ.val
  obtain ⟨B,mem⟩ := separation_exists (succ α.val)
    (fun a => ∃ x : V, C x ∧ x ∈ succ κ.val ∧ ⟨x,a⟩ₖ ∈ R ∧ ¬ TestInside P' C κ.val x a) (by definability)
  by_contra fail
  have : IsNonempty B := ⟨α.val,(mem _).mpr
    ⟨mem_succ_self _,κ.val,κ.property,mem_succ_self _,p,mt (testInside_iff P' κ κ α).mp fail⟩⟩
  obtain ⟨d,hd,minimal⟩ := foundation B
  obtain ⟨da,x,cx,hx,q,no⟩ := (mem d).mp hd
  have o := (c.ordinal_iff α).mpr oa
  have os : IsOrdinal (succ α.val) := inferInstance
  have od : IsOrdinal d := IsOrdinal.of_mem da
  let u : World C := ⟨x,cx⟩
  let v : World C := ⟨d,c.ord d od⟩
  obtain ⟨good,step⟩ := s x d q
  have ou : IsOrdinal u := (c.ordinal_iff _).mp (IsOrdinal.of_mem hx)
  have ov : IsOrdinal v := (c.ordinal_iff _).mp od
  apply no
  apply (testInside_iff P' κ u v).mpr
  refine (unfold_through P' allSets).mpr ⟨base u ou good,?_⟩
  intro b hb D _ club
  obtain ⟨y,hy,byy,t⟩ := step b.val hb D.val (cert _ D.property) ((c.club_iff u D).mpr club)
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  refine ⟨z,hz,byy,(testInside_iff P' κ z b).mp ?_⟩
  by_contra bad
  exact minimal b.val ((mem _).mpr ⟨os.transitive d da _ hb,z.val,z.property,
    ks.transitive x hx z.val (club.1 z hz),t,bad⟩) hb

end InnerClub
end Cardinals.Triples.Construct
end
