module

public import Cardinals.Triples.SignProgram

/-!
# Installed records as leaves of a sign computation

The low bits and the eligible past guard the header. The input pair
is only tested by G. Neither of the sign exclusions is an input here.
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
variable {j : V} {ord : Comparison L} {G R S : RankTest (L.prod K) i}
    {Y Z : RankTest (L.prod K) r} {d : Header L j}

/-- A first-position record with both qualification bits in force. -/
def qualified (D : RankTest L h) (d : Header L j)
    (G R S : RankTest (L.prod K) i) (ij : i+1+1 ≤ j) (jh : j+1 ≤ h) :
    RankTest L h :=
  let low := (lt_add_one i).le.trans ((lt_add_one (i+1)).le.trans ij)
  let one := add_le_add_left (show (0 : V) ≤ j from zero_le) 1
  (D.both ((d.bit (doubleRead G R S) low).K.raise (one.trans jh))).both
    ((d.bit (doubleReject G R S).K ij).raise zero_le)

/-- The installation bound suffices to obtain the guard on this
very record, retaining the old parameters. -/
theorem installed (cost : Costs D G R S Y Z m)
    (prep : Prepared D d G R S ord) (rh : r < h)
    (ij : i+1+1 ≤ j) (jh : j+1 ≤ h)
    (path : Chain t h (m+1+1+m+1+1) T W)
    (ha : L.valid (point t T 0) a) (old : D.holds T a) :
    (qualified D d G R S ij jh).holds W (L.extend (point t T 0) (point t W 0) a) := by
  obtain ⟨first,second⟩ := install cost d prep rh ij jh path ha old
  exact ⟨⟨D.pass path.edge le_rfl (cost.room path.source ha old) ha old,first⟩,second⟩

/-- Check a reading instruction at a late pair. Rank two with a
header through position five satisfies the displayed bound on j. -/
theorem record {earlier : Entry t B H h → Prop}
    (prep : Prepared D d G R S ord) (back : G.Increasing (ord.lift K).reverse)
    (ij : i+1+1+1 ≤ j) (jh : j+1 ≤ h) :
    let bound := (lt_add_one (i+1+1)).le.trans ij
    let high := (lt_add_one i).le.trans ((lt_add_one (i+1)).le.trans
      (bound.trans ((lt_add_one j).le.trans jh)))
    Instruction earlier (entry (((qualified D d G R S bound jh).left K).both
      (G.raise high)) (⟨R,S⟩ : Signs (L.prod K) i) (0+1)) := by
  intro bound high
  have low := (lt_add_one i).le.trans ((lt_add_one (i+1)).le.trans bound)
  have one : (0 : V)+1 ≤ h := (add_le_add_left (show (0 : V) ≤ j from zero_le) 1).trans jh
  apply Instruction.reading
  · intro U W u _ path hu held both
    obtain ⟨eligible,_⟩ := prep.ready path.source hu.1 held.1.1.1
    have g₀ : G.holds U ⟪π₁ u,π₂ u⟫ := by rw [pair_unpair]; exact held.2
    refine first_filter (R := R) (N := S) d low eligible ((lt_add_one j).le.trans jh) one
      path.edge hu.1 held.1.1.2 hu.2 g₀ ?_ ?_
    · rw [pair_unpair]; exact both.1
    rw [pair_unpair]; exact both.2
  intro U W u _ path hu held both
  obtain ⟨eligible,hdr⟩ := prep.ready path.source hu.1 held.1.1.1
  have g₀ : G.holds U ⟪π₁ u,π₂ u⟫ := by rw [pair_unpair]; exact held.2
  refine second_filter (d.above hu.1) eligible ij (path.source.truncate jh)
    hu.1 held.1.2 back prep.pos prep.neg hdr hu.2 g₀ ?_ ?_
  · rw [pair_unpair]; exact both.1
  rw [pair_unpair]; exact both.2

end Cardinals.Triples.Code.Internal.Signs
end
