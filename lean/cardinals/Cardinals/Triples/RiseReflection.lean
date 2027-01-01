module

public import Cardinals.Triples.RiseLower
public import Cardinals.Triples.RiseBlock
public import Cardinals.Triples.RiseAtoms

/-!
# Remaining presentation problem for the F lower bound

The language is extended by the numerical scheduler before the history
is selected. Row checks and block entry must refer to this same history.
These hypotheses are external obligations of the interpretation proof.
Neither the finite statement F nor the theory PA is extended.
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
    {a : Numeric.Extension n} {Q : Requests M}
    {B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅}
    {hs : a.backend.trials.Open ∅} {d : M}
    {U : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V]

structure Launch (a : Numeric.Extension n) (Q : Requests M)
    (B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅)
    (hs : a.backend.trials.Open ∅) (d : M) [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (s : U.Presents R V) (read : U.Reads (B.logic hs) R) where
  cost : M
  base : M
  fire : ∀ i, application blockFormula (i+1) < d →
    ∀ z : V, IsOrdinal z →
    (∀ k : V, z ∈ k → Iteration.Inaccessible k → k ∉ Iteration.blocks (s.number read (i+1)) k) →
    ∀ e, (requests a Q).chosen a.backend.trials ∅ (B.negCode e (application blockFormula (i+1))) →
    LaunchToken a Q cost base (i+1) (B.negCode e (application blockFormula (i+1)))

def Launch.start [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] {s : U.Presents R V} {read : U.Reads (B.logic hs) R}
    (run : Launch a Q B hs d s read) (st : Stable a) : BlockStart B hs d s read where
  cost := run.cost
  base := run.base
  height := run.base + d
  edges := run.cost + 4
  reserve := le_rfl
  start := le_rfl
  block i hi z hz fail e chosen :=
    launch a Q st hs (run.fire i hi z hz fail e chosen) _ _

/-- The positive rows, their interpretation and a negative-token argument
still have to be built from trials. The bottom order, all four numerical
tests, bounded searches, and the limit transition are supplied here. -/
def Presentation {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M) (st : Stable a)
    (hs : a.backend.trials.Open ∅) (d : M) : Prop :=
  let o := order a Q st hs
  ∃ (I : Type) (raw : Raw a Q I),
    let L := raw.cells o
    let p := raw.naming o
    ∃ (k : RowChecks L (requests a Q) a.backend.trials ∅)
    (B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅)
    (read : (raw.names o).Reads (B.logic hs) (raw.atomic o))
    (un : RowChecks.UnaryRequests (requests a Q) a.backend.trials ∅ p (B.logic hs))
    (rg : RowChecks.RangeRequests (requests a Q) a.backend.trials ∅ p (B.logic hs))
    (Y K : Type) (G : Rows Y K) (j : Rows.Cut L.rows G) (comp : j.Compares p (B.logic hs)),
    letI : Nonempty (k.codes hs).World := k.inhabited hs
    ∃ choice : (k.codes hs).World↓[ℒₛₑₜ] ⊧ Axiom.choice,
    letI : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
      Semantics.ModelsSet.union_iff.mpr ⟨k.zf hs p read un rg j comp,
        models_theory_iff.mpr (by rintro _ rfl; exact choice)⟩
    FilterRequest p B ⌜plusSpec.resultDef⌝ (graphToken a Q false) ∧
    FilterRequest p B ⌜timesSpec.resultDef⌝ (graphToken a Q true) ∧
    Nonempty (Launch a Q B hs d (p.presents (k.codes hs)) read)

theorem Presentation.checked {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {st : Stable a}
    {hs : a.backend.trials.Open ∅} {d : M} (build : Presentation a Q st hs d) :
    ∃ B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅, Checked B hs d := by
  obtain ⟨I,raw,k,B,read,un,rg,Y,K,G,j,comp,choice,add,mul,⟨run⟩⟩ := build
  let o := order a Q st hs
  let p := raw.naming o
  have filters : Filters o p B := ⟨raw.identifies o k,add,mul⟩
  let _ : Nonempty (k.codes hs).World := k.inhabited hs
  let _ : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
    Semantics.ModelsSet.union_iff.mpr ⟨k.zf hs p read un rg j comp,
      models_theory_iff.mpr (by rintro _ rfl; exact choice)⟩
  exact ⟨B,k.checked hs p read un rg j comp choice
    (filters.trials (StepTest.induction hs k.steps) (k.codes hs) read (run.start st))⟩

def Interprets : Prop :=
  ∀ (U : Type) [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x d : U),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory d (application assertion x) →
    ∃ (k : U) (a : Numeric.Extension (d+k)) (Q : Requests U) (st : Stable a),
      ∀ hs : a.backend.trials.Open ∅, Presentation a Q st hs d

theorem Interprets.trials (h : Interprets) : InterpretsTrials := by
  intro U _ _ x d hc hp hd
  obtain ⟨k,a,Q,st,build⟩ := h U x d hc hp hd
  exact ⟨k,a.backend.dispatch,a.backend.dispatch_def,requests a Q,fun hs => (build hs).checked⟩

theorem lower_column (h : Interprets) : 𝗣𝗔 ⊢ OneColumn.C 🡒 rfn :=
  lower_of_column h.trials.names.selection

theorem lower (h : Interprets) : 𝗣𝗔 ⊢ F 🡒 rfn :=
  Selection.lower_of_trials h.trials

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
