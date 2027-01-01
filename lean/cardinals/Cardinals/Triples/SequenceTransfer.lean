module

public import Cardinals.Triples.RunAbsolute
public import Cardinals.Triples.SequenceOrderRun

/-! Transfer the club and obstruction tests between the two membership structures. -/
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

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem cofinal_iff (x y : W) : Cofinal (i x) (i y) ↔ Cofinal x y := by
  constructor
  · intro co a ha
    obtain ⟨b,hb,ab,by'⟩ := co _ ((p.membership _ _).mpr ha)
    obtain ⟨v,hv,rfl⟩ := p.initial _ hb
    exact ⟨v,hv,(p.membership _ _).mp ab,(p.membership _ _).mp by'⟩
  intro co z hz
  obtain ⟨a,ha,rfl⟩ := p.initial _ hz
  obtain ⟨b,hb,ab,by'⟩ := co a ha
  exact ⟨i b,(p.membership _ _).mpr hb,(p.membership _ _).mpr ab,(p.membership _ _).mpr by'⟩

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem club_iff (x y : W) : Club (i x) (i y) ↔ Club x y := by
  unfold Club
  rw [p.subset_iff,p.cofinal_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · intro cl d hd ne co
    obtain ⟨a,ha⟩ := ne.nonempty
    exact (p.membership _ _).mp (cl _ ((p.membership _ _).mpr hd)
      ⟨i a,(p.membership _ _).mpr ha⟩ ((p.cofinal_iff _ _).mpr co))
  intro cl d hd ne co
  obtain ⟨x,hx,rfl⟩ := p.initial _ hd
  obtain ⟨a,ha⟩ := ne.nonempty
  obtain ⟨b,hb,_⟩ := p.initial _ ha
  exact (p.membership _ _).mpr (cl x hx ⟨b,hb⟩ ((p.cofinal_iff _ _).mp co))

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem map_club (club : Club κ C) : Club (i κ) (i C) := (p.club_iff _ _).mpr club

theorem map_unbounded (u : UnboundedMap κ α f) : UnboundedMap (i κ) (i α) (i f) := by
  refine ⟨(p.function_mem _ _ _).mpr u.1,?_⟩
  rintro ⟨d,hd,bd⟩
  obtain ⟨t,ht,rfl⟩ := p.initial _ hd
  refine u.2 ⟨t,ht,fun a ha => ?_⟩
  rw [← p.membership,p.value_eq]
  exact bd _ ((p.membership _ _).mpr ha)

theorem map_injection (u : Injection κ α f) : Injection (i κ) (i α) (i f) := by
  refine ⟨by rw [← p.power,p.function_mem]; exact u.1,?_⟩
  intro x y z hx hy
  obtain ⟨⟨a,rfl⟩,c,rfl⟩ := p.components hx
  obtain ⟨b,rfl⟩ := (p.components hy).1
  exact congrArg i (u.2 a b c ((p.pair_mem _ _ _).mp hx) ((p.pair_mem _ _ _).mp hy))

/-- Coverage in just the upward direction suffices. Every obstruction
certified below has an ambient certificate as well. -/
theorem transfer_good (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : M.Good (i κ)) : L.Good κ := by
  have large := ok.2.1
  rw [← p.omega_eq,p.membership] at large
  refine ⟨(Higher.ordinal_iff p _).mp ok.1,large,?_⟩
  intro a ha x cx
  obtain ⟨reg,small⟩ := ok.2.2 _ ((p.membership _ _).mpr ha) _ (cert x cx)
  exact ⟨fun bad => reg (p.map_unbounded bad),fun bad => small (p.map_injection bad)⟩

end Cardinals.Triples.AmbientPair
end
