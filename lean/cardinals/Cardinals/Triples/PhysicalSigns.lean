module

public import Cardinals.Triples.PhysicalRecord

/-!
# Checking a recording request on the actual cell order

((Rise.requests a Q).plan a.backend.trials) selected positive token must imply the guarded physical test on a
support. Its rejection only has to exclude the reading on lower inputs.
The test, rejection and later formula comparisons can all use different
supports. The recording then works for the quotient of the raw codes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M}
    (r : Reading M) (d : Slots a Q) (hs : a.backend.trials.Open ∅)
    (o : a.backend.Order (a.requests (Rise.input a Q)) ∅)

structure Signs (r : Reading M) (d : Slots a Q) (z x y : M) (P : Prop) where
  R : M
  B : M
  KR : M
  KB : M
  valid : ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w => a.backend.trials.sat w R →
    r.test w (Rise.arg w z) (Rise.arg w x) (Rise.arg w y))
  low : d.lt (cell d x) (cell d z) → d.lt (cell d y) (cell d z) →
    ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w => a.backend.trials.sat w KR →
      ¬r.read w (Rise.arg w z) (Rise.arg w x) (Rise.arg w y)) ∧
    (((Rise.requests a Q).chosen a.backend.trials ∅) B ↔ P) ∧
    Rejects ((Rise.requests a Q).chosen a.backend.trials ∅) KR R ∧
    Rejects ((Rise.requests a Q).chosen a.backend.trials ∅) KB B ∧
    Clash a.backend.trials ((Rise.requests a Q).chosen a.backend.trials ∅) B KR ∧
    Clash a.backend.trials ((Rise.requests a Q).chosen a.backend.trials ∅) R KB

theorem signs_iff {z x y : M} {P : Prop} (hz : r.qual d z) (hx : r.qual d x)
    (hy : r.qual d y) (b : r.Signs d z x y P) :
    (r.raw d hs).rel z x y ↔ ((Rise.requests a Q).chosen a.backend.trials ∅) b.R := by
  constructor
  · intro rel
    obtain ⟨l,m,pos⟩ := (r.rel_iff d hs hz hx hy).mp rel
    obtain ⟨neg,_,kr,_⟩ := b.low l m
    by_contra bad
    have token : ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w => a.backend.trials.sat w b.KR) :=
      Plan.supports_of_token (kr.iff.mpr bad) fun _ h => h
    obtain ⟨_,⟨no,hit⟩,yes⟩ := ((neg.and token).and pos).realize hs
    exact no hit yes
  intro sel
  have token : ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w => a.backend.trials.sat w b.R) :=
    Plan.supports_of_token sel fun _ h => h
  exact (b.valid.and token).imp fun _ t => t.1 t.2

def recording (z : M) (hz : r.qual d z)
    (P : ((r.raw d hs).data o).Label → ((r.raw d hs).data o).Label → Prop)
    (signs : ∀ x y : {u // r.qual d u},
      r.Signs d z x y (P (((r.raw d hs).data o).mk x) (((r.raw d hs).data o).mk y))) :
    Recording a.backend.trials ((Rise.requests a Q).chosen a.backend.trials ∅) ((r.raw d hs).data o) d.lt (cell d z)
      (fun x y => P (((r.raw d hs).data o).mk x) (((r.raw d hs).data o).mk y)) where
  z := ⟨z,hz⟩
  cell := rfl
  R x y := (signs x y).R
  B x y := (signs x y).B
  KR x y := (signs x y).KR
  KB x y := (signs x y).KB
  read x y := r.signs_iff d hs hz x.property y.property (signs x y)
  range x y hit := by
    have rel := (r.signs_iff d hs hz x.property y.property (signs x y)).mpr hit
    have t := (r.rel_iff d hs hz x.property y.property).mp rel
    exact ⟨t.1,t.2.1⟩
  truth x y l m := ((signs x y).low l m).2.1
  kr x y l m := ((signs x y).low l m).2.2.1
  kb x y l m := ((signs x y).low l m).2.2.2.1
  first x y l m := ((signs x y).low l m).2.2.2.2.1
  second x y l m := ((signs x y).low l m).2.2.2.2.2

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
end
