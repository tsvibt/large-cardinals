module

public import Cardinals.Triples.SignBinders
public import Cardinals.Triples.OnePairLink

/-!
# From the sign bounds to the one-pair record

Decoding a past at the current column costs a path of m+1 edges in
the existing interface. Reserve that extra edge even for the clash
of the two rejections. This avoids a separate availability assumption.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Signs
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h i r m k T W a : V} {t : Valid q g e s}
    {L K : Slots t (point t B H)} {D X : RankTest L h}
    {A C : Signs L r} {P : RankTest L r} {N : RankTest L (r+1)}

open OnePair

/-- For ordinary atoms the literal answers are complementary on
the qualified assignment. No complementarity is needed elsewhere. -/
theorem literal (rh : r < h)
    (answers : ∀ ⦃U u⦄, Available t H h B U → L.valid (point t U 0) u →
      D.holds U u → (A.neg.holds U u ↔ ¬A.pos.holds U u)) :
    Safe D A 0 := by
  constructor
  · intro U Y u av _ hu old both
    exact (answers av hu old).mp both.2 both.1
  intro U Y u av path hu old both
  have col := path.source.truncate (lt_iff_succ_le.mp rh)
  exact A.neg.conflict col hu both.2 ((answers av hu old).mpr
    (A.pos.conflict col hu both.1))

/-- The recording filter only checks direct conflict at a successor
and rejection conflict at the current column. -/
theorem of_filters (hit : Stops D (A.pos.both A.neg) (0+1))
    (miss : Stops D (A.pos.K.both A.neg.K) 0) : Safe D A (0+1) :=
  ⟨hit,miss.weaken zero_le⟩

variable {F : Slots t (point t B H)} {params : RankTest L r}
    {low : RankTest K 1} {J : RankTest (L.prod K) h} {Y : Signs (L.prod K) r}

/-- Supply the ordinary sign exclusion needed in OnePair.forward.
The context can encode the parameter and input checks together. -/
theorem Safe.excludes (ok : Safe J Y m)
    (qualified : ∀ ⦃U u z⦄, Available t H h B U → L.valid (point t U 0) u →
      params.holds U u → K.valid (point t U 0) z → low.holds U z → J.holds U ⟪u,z⟫) :
    Excludes params low Y.pos Y.neg h m := by
  intro U W u z av path hu saved hz good yes no
  exact ok.direct av path ((L.prod_valid K _ _ _).mpr ⟨hu,hz⟩)
    (qualified av hu saved hz good) ⟨yes,no⟩

variable {G R S : RankTest (L.prod K) (1+1)}

theorem extend_clash {j : V} {E : RankTest (L.prod K) j} {Z : RankTest (L.prod K) r}
    (c : ClosesAt D E Z m) : ClosesAt D E Z (m+1) := by
  intro U W u z path
  obtain ⟨_,front,_⟩ := path.unsnoc
  exact c front

/-- Derive all five costs, including the rejection case. The formula
on the header is required to be safe under the past and the low guard.
Availability follows from the two saved edges in the decoded record. -/
theorem Safe.costs (pos : Rule D G R Y.pos Y.neg F m)
    (neg : Rule D G S Y.neg Y.pos F m) (room : OpenStart D)
    (ok : Safe ((D.left K).both (G.raise (pos.ir.trans pos.rh.le))) Y m) :
    Costs D G R S Y.pos Y.neg (m+1) := by
  refine ⟨room,extend_clash neg.backward_clash,extend_clash pos.backward_clash,
    extend_clash pos.forward_clash,extend_clash neg.forward_clash,?_⟩
  intro U W u z path hu saved hz good left right
  obtain ⟨_,_,_,_,av,first,last,_⟩ := pos.decode path hu saved hz good
  obtain ⟨_,front,_⟩ := path.unsnoc
  exact ok.dual ((av.next first).next last) front ((L.prod_valid K _ _ _).mpr ⟨hu,hz⟩)
    ⟨by simpa only [RankTest.left,pi₁_pair] using saved,good⟩ ⟨left,right⟩

end Cardinals.Triples.Code.Internal.Signs
end
