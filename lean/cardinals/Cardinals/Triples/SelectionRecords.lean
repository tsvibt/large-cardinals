module

public import Cardinals.Triples.SelectionCommands
public import Cardinals.Triples.SelectedLabels

/-!
# From finite exclusions to records on the quotient

The parameters needed to exclude two opposing readings are allowed to enter
the history after the original recording request. Their joint realization
comes from the same history, even for a nonstandard number of parameters.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The guard can include earlier records, qualifications and declarations.
Every token in it must already belong to the selection. -/
def Clash (T : Trials M) (S : M → Prop) (a b : M) : Prop :=
  ∃ guard, (∀ p ∈ guard, S p) ∧ ∃ h l, ∀ w, T.room h l w →
    T.fits guard w → T.sat w a → T.sat w b → False

namespace Plan
variable (A : Plan M) {s a b : M}

theorem excluded (hs : A.Open s)
    (cl : Clash A.toTrials (A.selected s) a b) : ¬(A.selected s a ∧ A.selected s b) := by
  obtain ⟨g,guard,h,l,no⟩ := cl
  rintro ⟨ha,hb⟩
  have all : ∀ p ∈ insert a (insert b g), A.selected s p := by
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | m
    · exact ha
    rcases mem_bitInsert_iff.mp m with rfl | m
    · exact hb
    exact guard _ m
  obtain ⟨w,cap,good⟩ := A.common hs all h l
  obtain ⟨x,rest⟩ := A.fits_insert.mp good
  obtain ⟨y,old⟩ := A.fits_insert.mp rest
  exact no w cap old x y

theorem signs (hs : A.Open s) {d : SignCodes M}
    (hp : Rejects (A.selected s) a d.pos) (hn : Rejects (A.selected s) b d.neg)
    (pos : Clash A.toTrials (A.selected s) d.pos d.neg)
    (neg : Clash A.toTrials (A.selected s) a b) :
    Reads (A.selected s) d (A.selected s d.pos) :=
  Reads.of_exclusions hp hn (A.excluded hs pos) (A.excluded hs neg)

end Plan

variable {X C N : Type*}

/-- Data to verify on each named pair, for one record. Only the two
finite closures involve both the reading and the defining formula. -/
structure Recording (T : Trials M) (S : M → Prop) (D : LabelData X C N)
    (below : C → C → Prop) (c : C) (P : X → X → Prop) where
  z : X
  cell : D.cell z = c
  R : X → X → M
  B : X → X → M
  KR : X → X → M
  KB : X → X → M
  read : ∀ x y, D.R z x y ↔ S (R x y)
  range : ∀ x y, S (R x y) → below (D.cell x) c ∧ below (D.cell y) c
  truth : ∀ x y, below (D.cell x) c → below (D.cell y) c → (S (B x y) ↔ P x y)
  kr : ∀ x y, below (D.cell x) c → below (D.cell y) c → Rejects S (KR x y) (R x y)
  kb : ∀ x y, below (D.cell x) c → below (D.cell y) c → Rejects S (KB x y) (B x y)
  first : ∀ x y, below (D.cell x) c → below (D.cell y) c → Clash T S (B x y) (KR x y)
  second : ∀ x y, below (D.cell x) c → below (D.cell y) c → Clash T S (R x y) (KB x y)

theorem Plan.recorded (A : Plan M) {s : M} (hs : A.Open s)
    {D : LabelData X C N} {below : C → C → Prop} {c : C} {P : X → X → Prop}
    (r : Recording A.toTrials (A.selected s) D below c P) :
    D.Records below c P := by
  have eq := record_comprehension (below := fun x => below (D.cell x) c)
    r.range r.truth r.kr r.kb (fun x y i j => A.excluded hs (r.first x y i j))
      (fun x y i j => A.excluded hs (r.second x y i j))
  exact ⟨r.z,r.cell,fun x y => (r.read x y).trans (eq x y)⟩

/-- A fixed cost d can be spent preparing the record. The same name z
must work at every height and remaining length. -/
def Prepares (T : Trials M) (u pkg : M) : Prop :=
  ∃ k d, ∀ h l w, T.room (h+k) (l+d) w → T.fits u w →
    ∃ v, T.room h l v ∧ T.fits u v ∧ T.fits pkg v

theorem Prepares.extend {T : Trials M} {u pkg : M} (pr : Prepares T u pkg)
    (hu : T.Open u) : T.Open (u ∪ pkg) := by
  obtain ⟨k,d,f⟩ := pr
  intro h l
  obtain ⟨w,b,s⟩ := hu (h+k) (l+d)
  obtain ⟨v,cap,old,new⟩ := f h l w b s
  exact ⟨v,cap,fun p hp => (mem_cup_iff.mp hp).elim (old p) (new p)⟩

theorem Requests.comprehension (Q : Requests M) (T : Trials M) {s r : M}
    (hs : T.Open s) (ready : ∀ p ∈ Q.need ⟪1,r⟫, Q.chosen T s p)
    (prepare : ∀ u, T.Open u → Extends (Q.need ⟪1,r⟫) u →
      ∃ z, Q.eligible ⟪1,r⟫ z ∧ Prepares T u (Q.package ⟪1,r⟫ z))
    (D : LabelData X C N) (below : C → C → Prop) (c : C) (P : D.Label → D.Label → Prop)
    (check : ∀ z, Q.eligible ⟪1,r⟫ z → (∀ p ∈ Q.package ⟪1,r⟫ z, Q.chosen T s p) →
      Nonempty (Recording T (Q.chosen T s) D below c (fun x y => P (D.mk x) (D.mk y)))) :
    D.QRecords below c P := by
  obtain ⟨z,hz,picked⟩ := Q.record T hs ready (by
    intro u hu inc
    obtain ⟨z,hz,pr⟩ := prepare u hu inc
    exact ⟨z,hz,pr.extend hu⟩)
  obtain ⟨r⟩ := check z hz picked
  exact (D.records_iff below c P).mp ((Q.plan T).recorded hs r)

end Cardinals.Triples.Selection
end
