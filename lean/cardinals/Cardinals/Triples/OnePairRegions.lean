module

public import Cardinals.Triples.FreeLower

/-!
# Collection with strict boundaries

In the larger domain, every old output is below some cell having
the six coordinates of c. Each output may use a different cell.
Reflect that *one sentence* first. Then take a strict upper in the
smaller domain and use the row of well-founded labels below it.
No directedness of the larger domain is assumed.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection.Rows.Region

variable {X C Y : Type*} {F : Rows X C}

def inside (F : Rows X C) (same : C → C → Prop) (y t : X) :=
  ∃ i, same i (F.cell t) ∧ F.Low i y

/-- The first argument is membership, the second a variable
region, and the last the interpretation of the supplied matrix. -/
def bounded (E U P : X → X → Prop) (b : X) :=
  ∃ t, ∀ x, E x b → ∃ y, U y t ∧ P x y

inductive Symbol : ℕ → Type
  | edge : Symbol 2
  | bound : Symbol 2
  | test : Symbol 2

abbrev language : Language where
  Func _ := Empty
  Rel := Symbol

@[instance_reducible] def expansion (E U P : X → X → Prop) : Tarski.Structure language X where
  func _ f := Empty.elim f
  rel _ r := match r with
    | Symbol.edge => fun v => E (v 0) (v 1)
    | Symbol.bound => fun v => U (v 0) (v 1)
    | Symbol.test => fun v => P (v 0) (v 1)

def holds (E U P : X → X → Prop) {n : ℕ}
    (φ : Semisentence language n) (v : Fin n → X) :=
  Semiformula.Evalb (s := expansion E U P) v φ

def atom {n : ℕ} (r : Symbol 2) (i j : Fin n) : Semisentence language n :=
  Semiformula.rel (L := language) (arity := 2) r ![.bvar i,.bvar j]

def sentence : Semisentence language 1 :=
  ∃¹ ∀¹ (Semiformula.nrel (L := language) (arity := 2) Symbol.edge ![.bvar 0,.bvar 2] ⋎
    (∃¹ (atom .bound 0 2 ⋏ atom .test 1 0)))

theorem sentence_iff (E U P : X → X → Prop) (b : X) :
    holds E U P sentence ![b] ↔ bounded E U P b := by
  change (∃ t, ∀ x, ¬ E x b ∨ ∃ y, U y t ∧ P x y) ↔ _
  simp only [bounded,or_iff_not_imp_left,not_not]

structure Inclusion (F : Rows X C) (Y : Type*) where
  map : X → Y
  same : C → C → Prop
  above : ∀ i j k, same i j → F.below j k → F.below i k
  trans : ∀ i j k, F.below i j → F.below j k → F.below i k
  edge : Y → Y → Prop
  region : Y → Y → Prop
  point : Y
  covers : ∀ x, region (map x) point
  old : ∀ x y, edge y (map x) → ∃ z, map z = y

namespace Inclusion
variable (j : Inclusion F Y) {P : X → X → Prop} {Q : Y → Y → Prop}

def Agrees (j : Inclusion F Y) (P : X → X → Prop) (Q : Y → Y → Prop) :=
  ∀ {n : ℕ} (φ : Semisentence language n) (v : Fin n → X),
    holds F.E (inside F j.same) P φ v ↔ holds j.edge j.region Q φ (j.map ∘ v)

theorem reflect_bound (h : j.Agrees P Q) {b : X} (t : F.TotalOn b P) :
    bounded F.E (inside F j.same) P b := by
  apply (sentence_iff _ _ _ _).mp
  apply (h sentence ![b]).mpr
  have eq : j.map ∘ ![b] = ![j.map b] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [eq,sentence_iff]
  refine ⟨j.point,?_⟩
  intro u e
  obtain ⟨x,rfl⟩ := j.old _ _ e
  have hx := h (atom .edge 0 1) ![x,b]
  simp [holds,atom,Semiformula.Evalb,Function.comp_def] at hx
  obtain ⟨y,f⟩ := t x (hx.mpr e)
  have hy := h (atom .test 0 1) ![x,y]
  simp [holds,atom,Semiformula.Evalb,Function.comp_def] at hy
  exact ⟨_,j.covers y,hy.mp f⟩

theorem collect (codes : F.Codes) (h : j.Agrees P Q)
    (wf : ∀ x y, P x y → F.WF y) {b : X} (t : F.TotalOn b P) : F.Collects b P := by
  obtain ⟨a,bound⟩ := j.reflect_bound h t
  obtain ⟨k,high,_⟩ := F.upper (F.cell a) (F.cell a)
  obtain ⟨r,_,spec⟩ := codes.row .well k
  refine ⟨r,?_⟩
  intro x e
  obtain ⟨y,⟨i,same,low⟩,f⟩ := bound x e
  have above := j.above _ _ _ same high
  exact ⟨y,(spec y).mpr ⟨j.trans _ _ _ low above,wf x y f⟩,f⟩

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}

def Compares (j : Inclusion F Y) (p : F.Naming D R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ u, ∃ Q, j.Agrees (p.two A t u) Q

theorem collection (codes : F.Codes) (p : F.Naming D R) (comp : j.Compares p A) :
    p.Collection A := by
  intro t ht u b _ total
  obtain ⟨Q,h⟩ := comp t ht u
  apply j.collect codes h _ total
  rintro _ _ ⟨_,y,_,hy,_,rfl,_⟩
  exact p.valid y hy

end Inclusion
end Cardinals.Triples.Selection.Rows.Region

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language FFL.FirstOrder.Arithmetic.Bootstrapping
open Reflection SetTheory Cardinals.Omega
open scoped FFL.FirstOrder.Bounding Cardinals.Triples.Internal

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {st : Stable a}
    {hs : a.backend.trials.Open ∅} {I : Type*} {raw : Raw a Q I}

namespace Segment
variable (s : Segment a Q st hs raw)

theorem ranges_of_region {Y : Type*}
    (j : Rows.Region.Inclusion (raw.cells (order a Q st hs)).rows Y)
    (comp : j.Compares (raw.naming (order a Q st hs)) (s.B.logic hs))
    (rg : RowChecks.RangeRequests (requests a Q) a.backend.trials ∅
      (raw.naming (order a Q st hs)) (s.B.logic hs)) : s.Ranges :=
  ⟨rg,j.collection (s.checks.codes hs) _ comp⟩

end Segment
end Cardinals.Triples.Selection.Bounded.Store.Rise
end