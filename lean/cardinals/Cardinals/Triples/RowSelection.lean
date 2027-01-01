module

public import Cardinals.Triples.RowInduction
public import Cardinals.Triples.RowModels

/-!
# From the finite command checks to models on the selected labels

The fixed record requests and failed-step tests give the basic axioms.
Unary matrix requests add Separation. Filtering the witnesses obtained
by the cutoff comparison adds Replacement.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {s : M}

namespace Requests

/-- A request for a specific relation on the label quotient. -/
def Provides (Q : Requests M) (T : Trials M) (s : M) (L : D.Cells) (c : C)
    (P : D.Label → D.Label → Prop) : Prop :=
  ∃ r, (∀ p ∈ Q.need ⟪1,r⟫, Q.chosen T s p) ∧
    (∀ u, T.Open u → Extends (Q.need ⟪1,r⟫) u →
      ∃ z, Q.eligible ⟪1,r⟫ z ∧ Prepares T u (Q.package ⟪1,r⟫ z)) ∧
    ∀ z, Q.eligible ⟪1,r⟫ z → (∀ p ∈ Q.package ⟪1,r⟫ z, Q.chosen T s p) →
      Nonempty (Recording T (Q.chosen T s) D L.below c (fun x y => P (D.mk x) (D.mk y)))

theorem Provides.record {c : C} {P : D.Label → D.Label → Prop}
    (p : Q.Provides T s L c P) (hs : T.Open s) : D.QRecords L.below c P := by
  obtain ⟨r,ready,prepare,check⟩ := p
  exact Q.comprehension T hs ready prepare D L.below c P check

end Requests

structure RowChecks (L : D.Cells) (Q : Requests M) (T : Trials M) (s : M) : Prop where
  unary : ∀ {P}, L.rows.Unary P → ∀ c, c ≠ D.bottom → Q.Provides T s L c (fun _ z => P z)
  binary : ∀ {P}, L.rows.Binary P → ∀ c, c ≠ D.bottom → Q.Provides T s L c P
  steps : ∀ r, D.qcell r ≠ D.bottom → Nonempty (StepTest L Q T s r)

namespace RowChecks
variable (k : RowChecks L Q T s) (hs : T.Open s)

include k hs in
theorem codes : L.rows.Codes :=
  L.codes (fun p c hc => (k.unary p c hc).record hs)
    (fun p c hc => (k.binary p c hc).record hs)

def bottom (k : RowChecks L Q T s) (hs : T.Open s) : L.rows.Bottom :=
  L.bottom (StepTest.induction hs k.steps)

theorem inhabited : Nonempty (k.codes hs).World := (k.bottom hs).nonempty (k.codes hs)

theorem basic [Nonempty (k.codes hs).World] : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 :=
  (k.bottom hs).basic (k.codes hs)

variable {U : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    (p : L.rows.Naming U R) (a : U.Reads A R)

/-- Matrix recording is only requested where the respective input
or collecting row already lies strictly below the recording cell. -/
def UnaryRequests (Q : Requests M) (T : Trials M) (s : M)
    (p : L.rows.Naming U R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 1 t → ∀ u b, L.rows.WF b →
    ∀ i, L.rows.Low i b → i ≠ D.bottom →
      Q.Provides T s L i (fun _ z => L.edge z b ∧ p.one A t u z)

def RangeRequests (Q : Requests M) (T : Trials M) (s : M)
    (p : L.rows.Naming U R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ u b, L.rows.WF b →
    ∀ r i, L.rows.Low i r → i ≠ D.bottom →
      Q.Provides T s L i (fun _ z => L.edge z r ∧ ∃ v, L.edge v b ∧ p.two A t u v z)

include hs in
theorem cuts (un : UnaryRequests Q T s p A) : p.Cuts A :=
  fun t ht u b hb i l => L.row (fun hi => (un t ht u b hb i l hi).record hs)

include hs in
theorem filters (rg : RangeRequests Q T s p A) : p.Filters A :=
  fun t ht u b hb r i l => L.row (fun hi => (rg t ht u b hb r i l hi).record hs)

variable [Nonempty (k.codes hs).World]

include a in
theorem zermelo (un : UnaryRequests Q T s p A) : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭 :=
  p.zermelo (k.codes hs) a (k.bottom hs) (cuts hs p un)

include a in
theorem zf {Y K : Type*} {G : Rows Y K} (un : UnaryRequests Q T s p A)
    (rg : RangeRequests Q T s p A) (j : Rows.Cut L.rows G) (comp : j.Compares p A) :
    (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  p.zf (k.codes hs) a (k.bottom hs) (cuts hs p un) (filters hs p rg) j comp

end RowChecks

end Cardinals.Triples.Selection
end
