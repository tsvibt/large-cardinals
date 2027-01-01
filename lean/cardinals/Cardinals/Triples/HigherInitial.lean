module

public import Cardinals.Triples.HigherClub

/-! Club reflection as seen by the larger ZF model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

namespace Higher
open CodedPair TwinRegions

variable {U W V : Type} [SetStructure U] [SetStructure W] [SetStructure V]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → V} {w : W} {D : V} (a : AmbientPair j i w D)
include a

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem ordinal_iff (x : W) : IsOrdinal (i x) ↔ IsOrdinal x := by
  rw [isOrdinal_iff,isOrdinal_iff,isTransitive_def,isTransitive_def]
  constructor
  · rintro ⟨tr,ord⟩
    refine ⟨fun y hy => (a.subset_iff _ _).mp (tr _ ((a.membership _ _).mpr hy)),?_⟩
    intro y hy z hz
    simpa only [a.membership,a.injective.eq_iff] using
      ord _ ((a.membership _ _).mpr hy) _ ((a.membership _ _).mpr hz)
  rintro ⟨tr,ord⟩
  constructor
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := a.initial _ hy
    exact (a.subset_iff _ _).mpr (tr _ hz)
  intro y hy z hz
  obtain ⟨s,hs,rfl⟩ := a.initial _ hy
  obtain ⟨t,ht,rfl⟩ := a.initial _ hz
  simpa only [a.membership,a.injective.eq_iff] using ord _ hs _ ht

theorem height_eq (x : W) : height (i x) = i (height x) := by
  apply SetTheory.mem_ext_iff.mpr
  intro y
  rw [mem_height]
  constructor
  · rintro ⟨hy,o⟩
    obtain ⟨z,hz,rfl⟩ := a.initial _ hy
    exact (a.membership _ _).mpr (mem_height.mpr ⟨hz,(ordinal_iff a z).mp o⟩)
  intro h
  obtain ⟨z,hz,rfl⟩ := a.initial _ h
  obtain ⟨hx,o⟩ := mem_height.mp hz
  exact ⟨(a.membership _ _).mpr hx,(ordinal_iff a z).mpr o⟩

theorem cof_map (q : Query) (p k : W) :
    Cof q.form (i w) (i p) (i k) ↔ Cof q.form w p k := by
  constructor
  · intro cof x hx
    obtain ⟨y,hy,xy,yes⟩ := cof _ ((a.membership _ _).mpr hx)
    obtain ⟨z,hz,rfl⟩ := a.initial _ hy
    exact ⟨z,hz,(a.membership _ _).mp xy,(local_absolute a q.2 q.1 _ _ _ _).mpr yes⟩
  intro cof x hx
  obtain ⟨v,hv,rfl⟩ := a.initial _ hx
  obtain ⟨y,hy,vy,yes⟩ := cof v hv
  exact ⟨i y,(a.membership _ _).mpr hy,(a.membership _ _).mpr vy,
    (local_absolute a q.2 q.1 _ _ _ _).mp yes⟩

theorem meet_step (qs : List Query) (P : SetTheorySemisentence 1) (hit : W ⊧/![w] P) (q : Query) :
    W ⊧/![w] (meets qs P q) := by
  have names : Names i D ![w] ![i w,D] :=
    Names.push (show Names i D ![] ![D] from ⟨fun z => Fin.elim0 z,rfl⟩) w
  have high := (range_iff a.injective (fun x y => (a.membership x y).symm) a.code P names).mp hit
  have out := meet_outer a.regions qs P high q
  apply (meets_iff qs P q w).mpr
  intro p hp closed cof
  have cl : Closed q.form (i w) (i p) := by
    intro d hd ne unb
    rw [height_eq a] at hd
    obtain ⟨t,ht,rfl⟩ := a.initial _ hd
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_⟩ := a.initial _ hx
    exact (local_absolute a q.2 q.1 _ _ _ _).mp
      (closed t ht ⟨y,hy⟩ ((cof_map a q p t).mp unb))
  have co : Cof q.form (i w) (i p) (height (i w)) := by
    rw [height_eq a]
    exact (cof_map a q p _).mpr cof
  obtain ⟨z,hz,pz,yes,eq,test⟩ := (meets_iff _ _ _ _).mp out _ ((a.membership _ _).mpr hp) cl co
  obtain ⟨b,hb,rfl⟩ := a.initial w hz
  rw [height_eq a] at test
  exact ⟨b,hb,(a.membership _ _).mp pz,(absolute a P ![b,w]).mpr (by simpa using yes),
    match_inside a qs eq,(local_absolute a q.2 q.1 _ _ _ _).mpr test⟩
end Higher

end Cardinals.Triples
end
