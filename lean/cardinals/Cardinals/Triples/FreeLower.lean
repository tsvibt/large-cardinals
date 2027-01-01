module

public import Cardinals.Triples.FreeAxioms
public import Cardinals.Triples.RiseReflection

/-!
# The part of reflection that needs only Zermelo set theory

Use the one-column trials throughout. A segment gives the Z axioms
at all internal codes, plus arithmetic readback. A comparison with
a larger system of rows supplies the additional collection step for
ZF. Neither step uses Choice or the block descent.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language FFL.FirstOrder.Arithmetic.Bootstrapping
open Reflection SetTheory Cardinals.Omega
open scoped FFL.FirstOrder.Bounding Cardinals.Triples.Internal

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {st : Stable a}
    {hs : a.backend.trials.Open ∅} {I : Type*} {raw : Raw a Q I}

structure Segment (a : Numeric.Extension n) (Q : Requests M) (st : Stable a)
    (hs : a.backend.trials.Open ∅) {I : Type*} (raw : Raw a Q I) where
  checks : RowChecks (raw.cells (order a Q st hs)) (requests a Q) a.backend.trials ∅
  B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅
  read : (raw.names (order a Q st hs)).Reads (B.logic hs) (raw.atomic (order a Q st hs))
  un : RowChecks.UnaryRequests (requests a Q) a.backend.trials ∅
    (raw.naming (order a Q st hs)) (B.logic hs)
  add : FilterRequest (raw.naming (order a Q st hs)) B ⌜plusSpec.resultDef⌝ (graphToken a Q false)
  mul : FilterRequest (raw.naming (order a Q st hs)) B ⌜timesSpec.resultDef⌝ (graphToken a Q true)

namespace Segment
variable (s : Segment a Q st hs raw)

def eval (d : M) : Evaluation d := s.B.evaluation hs s.read.environments d

def Ranges (s : Segment a Q st hs raw) : Prop :=
  let p := raw.naming (order a Q st hs)
  RowChecks.RangeRequests (requests a Q) a.backend.trials ∅ p (s.B.logic hs) ∧
    p.Collection (s.B.logic hs)

theorem ranges_of_cut {Y K : Type*} {G : Rows Y K}
    (j : Rows.Cut (raw.cells (order a Q st hs)).rows G)
    (comp : j.Compares (raw.naming (order a Q st hs)) (s.B.logic hs))
    (rg : RowChecks.RangeRequests (requests a Q) a.backend.trials ∅
      (raw.naming (order a Q st hs)) (s.B.logic hs)) : s.Ranges :=
  ⟨rg,j.collection _ comp⟩

theorem axioms_z {q : M} (hq : q ∈ (𝗭).axiomClass) : ∀ e, (s.B.logic hs).sat e q :=
  (raw.naming (order a Q st hs)).valid_z (s.checks.codes hs) (s.checks.bottom hs)
    s.read (RowChecks.cuts hs _ s.un) hq

theorem axioms_zf (rg : s.Ranges) {q : M} (hq : q ∈ (𝗭𝗙).axiomClass) :
    ∀ e, (s.B.logic hs).sat e q :=
  (raw.naming (order a Q st hs)).valid_zf (s.checks.codes hs) (s.checks.bottom hs)
    s.read (RowChecks.cuts hs _ s.un) (RowChecks.filters hs _ rg.1) rg.2 hq

theorem readback (x e : M) (yes : (s.B.logic hs).sat e (application assertion x)) :
    Holds syntaxTests.partialTrue x := by
  let o := order a Q st hs
  let p := raw.naming o
  let _ : Nonempty (s.checks.codes hs).World := s.checks.inhabited hs
  let _ : (s.checks.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭 := s.checks.zermelo hs p s.read s.un
  have filters : Filters o p s.B := ⟨raw.identifies o s.checks,s.add,s.mul⟩
  exact filters.downward (StepTest.induction hs s.checks.steps) (s.checks.codes hs)
    s.read syntaxTests.partialTrue x ((witness_iff _).mpr
      (((p.presents (s.checks.codes hs)).assertion_iff s.read x e).mp yes))

/-- For an extension of Z it suffices to handle the additional internal
axioms below the proof bound. -/
theorem sound (T : SetTheory) [T.Presentation 𝚺 1] {d x : M}
    (ax : ∀ q < d, (ℒₛₑₜ).IsSentence q → q ∈ T.axiomClass → q ∉ (𝗭).axiomClass →
      ∀ e, (s.B.logic hs).sat e q)
    (h : Proof T d (application assertion x)) : Holds syntaxTests.partialTrue x := by
  apply s.readback x 0
  apply (s.eval d).proof_sound T _ le_rfl h 0 (s.read.ok 0 0)
  intro q small closed mem e _
  by_cases base : q ∈ (𝗭).axiomClass
  · exact s.axioms_z base e
  exact ax q small closed mem base e

include s in
theorem reflects_z : M↓[ℒₒᵣ] ⊧ zReflection := by
  apply (sentence_iff _ _).mpr
  rintro x ⟨_,_,pr⟩
  obtain ⟨d,h⟩ := (proofTest_iff 𝗭 x).mp pr
  exact s.sound 𝗭 (fun _ _ _ mem neg => (neg mem).elim) h

theorem reflects_zf (r : s.Ranges) : M↓[ℒₒᵣ] ⊧ zfReflection := by
  apply (sentence_iff _ _).mpr
  rintro x ⟨_,_,pr⟩
  obtain ⟨d,h⟩ := (proofTest_iff 𝗭𝗙 x).mp pr
  exact s.sound 𝗭𝗙 (fun _ _ _ mem _ => s.axioms_zf r mem) h

end Segment

/-- These obligations are made on the proof side in each model of PA.
The selected requests can depend on the model. -/
def Supplies (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ranges : Bool) :=
  ∃ (n : M) (a : Numeric.Extension n) (Q : Requests M) (st : Stable a)
    (hs : a.backend.trials.Open ∅) (I : Type) (raw : Raw a Q I)
    (s : Segment a Q st hs raw), ranges = true → s.Ranges

def Builds (ranges : Bool) :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], M↓[ℒₒᵣ] ⊧ OneColumn.C → Supplies M ranges

theorem Presentation.supplies {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {st : Stable a}
    {hs : a.backend.trials.Open ∅} {d : M} (build : Presentation a Q st hs d) :
    Supplies M true := by
  obtain ⟨I,raw,k,B,read,un,rg,Y,K,G,j,comp,_,add,mul,_⟩ := build
  let s : Segment a Q st hs raw := ⟨k,B,read,un,add,mul⟩
  exact ⟨n,a,Q,st,hs,I,raw,s,fun _ => s.ranges_of_cut j comp rg⟩

theorem column_z (h : Builds false) : 𝗣𝗔 ⊢ OneColumn.C 🡒 zReflection := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro c
  obtain ⟨_,_,_,_,_,_,_,s,_⟩ := h M c
  exact s.reflects_z

theorem column_zf (h : Builds true) : 𝗣𝗔 ⊢ OneColumn.C 🡒 zfReflection := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro c
  obtain ⟨_,_,_,_,_,_,_,s,r⟩ := h M c
  exact s.reflects_zf (r rfl)

theorem via_column {φ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ OneColumn.C 🡒 φ) : 𝗣𝗔 ⊢ F 🡒 φ := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  exact fun f => (Semantics.Imp.models_imply.mp (models_of_provable (M := M) inferInstance h))
    ((Semantics.Imp.models_imply.mp (models_of_provable (M := M)
      inferInstance OneColumn.f_implies_c)) f)

theorem lower_z (h : Builds false) : 𝗣𝗔 ⊢ F 🡒 zReflection := via_column (column_z h)

theorem lower_zf (h : Builds true) : 𝗣𝗔 ⊢ F 🡒 zfReflection := via_column (column_zf h)

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
