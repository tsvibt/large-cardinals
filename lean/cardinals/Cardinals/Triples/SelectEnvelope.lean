module

public import Cardinals.Triples.SelectLimits
public import Cardinals.Triples.SelectSubsets

/-!
# Old transitive rows, pairs, unions and the numerical row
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

variable {P : V → Prop} {t : V}

def limitTest : V := qqRel 2 0 ?[qqBvar 0,qqFvar 0]

theorem limit_form : IsSemiformula ℒₛₑₜ (1 : V) limitTest := by
  simp [limitTest,binary_rel (V := V) (r := 0) (.inl rfl)]

theorem Compositional.limit_iff (sat : Compositional N P)
    (bd : limitTest+1 ≤ N) (j t : V) :
    P ⟪limitTest,1,prepend j (prepend t 0)⟫ ↔ interp P 0 j t := by
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) 1 ?[qqBvar 0,qqFvar 0] := by simp
  have atom := sat.atoms.rel _ _ _ _ (prepend j (prepend t 0)) (binary_rel (.inl rfl)) vec bd
  simpa only [limitTest,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,free_position,
    zero_add,hd_addr,addr1] using atom

namespace Profile

def OldBounds (P : V → Prop) (a : V) :=
  ∀ x y, interp P 0 x a → interp P 0 y a →
    ∃ r, interp P 0 r a ∧ Region (interp P 1) r ∧ interp P 1 x r ∧ interp P 1 y r

theorem WireData.envelopes (data : WireData P N s) (sat : Compositional N P)
    (rows : OldRows P (s+1)) (ranges : RangeRows P (s+1)) (env : OldCollectors P (s+1))
    (small : limitTest+1 ≤ N) (cost : existsCode limitTest+1 ≤ N) : OldBounds P (s+1) := by
  intro x y hx hy
  obtain ⟨t,ht,pos,lx,ly⟩ := data.directed sat rows hx hy
  obtain ⟨r,hr,cover⟩ := ranges t ht
  obtain ⟨_,D,size,real⟩ := data.selected
  have root : Rooted (cutCondition s) := fun _ _ _ _ h => h.1 0 zero_le
  have cut : Cuts (interp P 1) (fun i => interp P 0 i t) := by
    intro b
    obtain ⟨z,_,hit⟩ := real.separates (cutTest Wire.rel Wire.rel_def N D s) root size data.room sat
      limit_form cost b (prepend t 0) 0
    exact ⟨z,fun j => (hit j).trans (and_congr Iff.rfl (sat.limit_iff small j t))⟩
  obtain ⟨z,hz,mem⟩ := env.filter data.regions cut hr
  have read (i) : interp P 1 i z ↔ interp P 0 i t :=
    (mem i).trans (and_iff_right_of_imp (cover i))
  exact ⟨z,hz,fun i j iz ji => (read j).mpr (data.down sat pos ((read i).mp iz) ji),
    (read x).mpr lx,(read y).mpr ly⟩

theorem OldBounds.pair (bounds : OldBounds P a) (env : OldCollectors P a)
    (reg : Regions P s a d) (w : World (interp P 1))
    (ox : interp P 0 x a) (oy : interp P 0 y a) (gx : Good (interp P 1) x) (gy : Good (interp P 1) y) :
    ∃ z, interp P 0 z a ∧ Good (interp P 1) z ∧
      ∀ i, Member (interp P 1) i z ↔ Related (interp P 1) i x ∨ Related (interp P 1) i y := by
  obtain ⟨r,hr,_,xr,yr⟩ := bounds x y ox oy
  obtain ⟨p,gp,mem⟩ := w.pair gx gy
  have sub (i) (hi : Member (interp P 1) i p) : Member (interp P 1) i r := by
    rcases (mem i).mp hi with ix|iy
    · exact ⟨_,xr,ix⟩
    exact ⟨_,yr,iy⟩
  obtain ⟨z,hz,pz⟩ := env.represent reg w hr sub
  exact ⟨z,hz,w.respects gp pz,fun i => (w.congr (w.refl i) pz).symm.trans (mem i)⟩

theorem OldBounds.union (bounds : OldBounds P a) (env : OldCollectors P a)
    (reg : Regions P s a d) (w : World (interp P 1)) (ox : interp P 0 x a) (gx : Good (interp P 1) x) :
    ∃ z, interp P 0 z a ∧ Good (interp P 1) z ∧
      ∀ i, Member (interp P 1) i z ↔ ∃ t, Member (interp P 1) i t ∧ Member (interp P 1) t x := by
  obtain ⟨r,hr,closed,xr,_⟩ := bounds x x ox ox
  obtain ⟨p,gp,mem⟩ := w.join gx
  have sub (i) (hi : Member (interp P 1) i p) : Member (interp P 1) i r := by
    obtain ⟨j,ij,t,tx,jt⟩ := (mem i).mp hi
    obtain ⟨k,kt,ik⟩ := w.transport (w.refl i) jt ij
    exact ⟨k,closed t k (closed x t xr tx) kt,ik⟩
  obtain ⟨z,hz,pz⟩ := env.represent reg w hr sub
  exact ⟨z,hz,w.respects gp pz,fun i => (w.congr (w.refl i) pz).symm.trans (mem i)⟩

namespace Bottom

/-- Replacing the address of the numerical row preserves its literal
members. All the external arithmetic facts remain valid. -/
theorem System.relocate (sys : System P b) (rows : OldRows P a) (env : OldCollectors P a)
    (reg : Regions P s a d) :
    ∃ z, interp P 0 z a ∧ SameRow P z b ∧ System P z := by
  obtain ⟨r,hr,_,all⟩ := rows _ (reg.numbers 0 zero_le)
  have sub : Subrow P b r := fun i hi => all i ((sys.row i).mp hi).1
  obtain ⟨z,hz,same⟩ := env.restrict reg hr sub
  exact ⟨z,hz,same,sys.world,sys.arithmetic,fun i => (same i).trans (sys.row i),
    sys.empty,sys.zero,sys.serial,sys.previous,sys.step,sys.omitMem⟩

end Bottom
end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
