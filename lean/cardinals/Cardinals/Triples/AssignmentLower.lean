module

public import Cardinals.Triples.AssignmentAxioms
public import Cardinals.Triples.AssignmentReadback
public import Cardinals.Triples.SelectionLower

/-!
# Reducing the selected proof comparison to semantic obligations

Derive the environment laws and the four axiom tests. Feed an actual
ordinal counterexample to the block construction. Readback only needs
a bound on some witness, not on every natural of the target.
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

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

variable {Q : Requests M} {T : Trials M}
    {C : Compiler ℒₛₑₜ Q T ∅} {hs : T.Open ∅} {x d : M}
    {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V]

/-- The proof code d is fixed before asking for the trials. At a failed
block, z is an ordinal with no successful point above it. -/
structure Tasks (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (x d : M)
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] (s : D.Presents R V) (a : D.Reads (C.logic hs) R) where
  cost : M
  base : M
  height : M
  edges : M
  reserve : base + d ≤ height
  start : cost + 4 ≤ edges
  block : ∀ i, application blockFormula (i+1) < d →
    ∀ z : V, IsOrdinal z →
    (∀ k : V, z ∈ k → Iteration.Inaccessible k → k ∉ Iteration.blocks (s.number a (i+1)) k) →
    ∀ e, Q.chosen T ∅ (C.negCode e (application blockFormula (i+1))) →
    ∃ g, (∀ q ∈ g, Q.chosen T ∅ q) ∧ ∃ h l, ∀ w, T.room h l w → T.fits g w →
      T.sat w (C.negCode e (application blockFormula (i+1))) →
      ∃ (r : Descent.Rules cost base) (j : M),
        edges ≤ j + (cost + 2) ∧ r.active (i+1) 0 height j
  bound : (∃ y, Witness (s.image a x) y) →
    ∃ b : M, ∃ y ≤ s.image a b, Witness (s.image a x) y

def Tasks.obligations [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] {s : D.Presents R V}
    {a : D.Reads (C.logic hs) R} (o : Tasks C hs x d s a)
    (sch : D.Schemes (C.logic hs) R) : Obligations C hs x d where
  env := a.environments
  a := o.cost
  base := o.base
  height := o.height
  edges := o.edges
  reserve := o.reserve
  start := o.start
  basic := by
    rintro _ _ _ ⟨σ,b,rfl⟩ e _
    exact (s.sentence a _ _).mpr (Theory.models V 𝗕𝗦𝗧 b)
  choice := by
    rintro _ _ _ rfl e _
    exact (s.sentence a _ _).mpr (Theory.models V 𝗭𝗙𝗖 (by right; rfl))
  sep := fun _ _ _ t ht hc e _ => (a.separation ht hc).mpr (sch.separate t ht) e
  repl := fun _ _ _ t ht hc e _ => (a.replacement ht hc).mpr (sch.range t ht) e
  startBlock := by
    intro i small e ok neg
    have bad := ((C.opposite (n := 0) (e := e) ok
      (application_closed blockFormula (i+1)).isSemiformula).iff hs).mp neg
    have fail := mt (s.block_iff a (i+1) e).mpr bad
    obtain ⟨z,hz⟩ := not_forall.mp fail
    obtain ⟨ord,no⟩ := not_imp.mp hz
    exact o.block i small z ord (fun k t h b => no ⟨k,t,h,b⟩) e neg
  readback := by
    intro h
    have hit := (s.assertion_iff a x 0).mp (h 0 (a.ok 0 0))
    exact (truth_witness x).mp ((s.bounded_readback a x).mpr (o.bound hit))

/-- Only the fixed axioms and semantic closure under the internal
predicates are needed to install the ZFC instance used in Tasks. -/
def Presented (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (x d : M) : Prop :=
  ∃ (D : Names M) (R : M → M → M → Prop) (a : D.Reads (C.logic hs) R)
    (U : Type) (_ : SetStructure U) (_ : Nonempty U) (s : D.Presents R U)
    (b : U↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧) (c : U↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (sch : D.Schemes (C.logic hs) R),
    letI : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
    Nonempty (Tasks C hs x d s a)

theorem Presented.obligations (h : Presented C hs x d) : Nonempty (Obligations C hs x d) := by
  obtain ⟨D,R,a,U,str,ne,s,b,c,sch,⟨o⟩⟩ := h
  let _ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
  exact ⟨o.obligations sch⟩

def InterpretsNames : Prop :=
  ∀ (U : Type) [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x d : U),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory d (application assertion x) →
    ∃ (k : U) (test : U → U → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests U),
      ∀ hs : (Ground.trials (d+k) test dt).Open ∅,
        ∃ C : Compiler ℒₛₑₜ Q (Ground.trials (d+k) test dt) ∅, Presented C hs x d

theorem InterpretsNames.selection (h : InterpretsNames) : InterpretsSelection := by
  intro U _ _ x d hc hp hd
  obtain ⟨k,test,dt,Q,build⟩ := h U x d hc hp hd
  refine ⟨k,test,dt,Q,fun hs => ?_⟩
  obtain ⟨C,o⟩ := build hs
  exact ⟨C,o.obligations⟩

theorem lower_of_names (h : InterpretsNames) : 𝗣𝗔 ⊢ F 🡒 rfn :=
  lower_of_selection h.selection

end Cardinals.Triples.Selection
end
