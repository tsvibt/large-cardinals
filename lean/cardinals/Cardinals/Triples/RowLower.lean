module

public import Cardinals.Triples.RowNumbers

/-!
# Applying the reduction to the lower-bound comparison

The numerical premise is the positive reading of one fixed bounded
matrix on pairs of names. This works for an arbitrary presentation,
so a future constructible-universe interpretation can use it as well.
The direct row application below assumes Choice separately.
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

/-- The block argument is independent of numerical readback. -/
structure BlockStart (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (d : M)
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

/-- Block starts and local arithmetic tests replace the witness bound. -/
structure TrialChecks (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (d : M)
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] (s : D.Presents R V) (a : D.Reads (C.logic hs) R)
    extends BlockStart C hs d s a where
  tests : s.BottomTests (Q.plan T) ∅
  matrix : tests.Checks syntaxTests.partialTrue

def TrialChecks.tasks [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] {s : D.Presents R V}
    {a : D.Reads (C.logic hs) R} (o : TrialChecks C hs d s a) (x : M) :
    Tasks C hs x d s a where
  cost := o.cost
  base := o.base
  height := o.height
  edges := o.edges
  reserve := o.reserve
  start := o.start
  block := o.block
  bound := o.tests.bound a hs o.matrix x

/-- The readback input does not depend on a particular target x. -/
def Checked (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (d : M) : Prop :=
  ∃ (D : Names M) (R : M → M → M → Prop) (a : D.Reads (C.logic hs) R)
    (U : Type) (_ : SetStructure U) (_ : Nonempty U) (s : D.Presents R U)
    (b : U↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧) (c : U↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (sch : D.Schemes (C.logic hs) R),
    letI : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
    Nonempty (TrialChecks C hs d s a)

theorem Checked.presented (h : Checked C hs d) (x : M) : Presented C hs x d := by
  obtain ⟨D,R,a,U,str,ne,s,b,c,sch,⟨o⟩⟩ := h
  let _ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
  exact ⟨D,R,a,U,str,ne,s,b,c,sch,⟨o.tasks x⟩⟩

theorem RowChecks.checked {X I N : Type} [Zero N] [LT N] {data : LabelData X I N}
    {L : data.Cells} (k : RowChecks L Q T ∅) (hs : T.Open ∅) [Nonempty (k.codes hs).World]
    (p : L.rows.Naming D R) (a : D.Reads (C.logic hs) R)
    (un : UnaryRequests Q T ∅ p (C.logic hs)) (rg : RangeRequests Q T ∅ p (C.logic hs))
    {Y K : Type*} {G : Rows Y K} (j : Rows.Cut L.rows G) (comp : j.Compares p (C.logic hs))
    (choice : (k.codes hs).World↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (o : letI : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
        Semantics.ModelsSet.union_iff.mpr ⟨k.zf hs p a un rg j comp,
          models_theory_iff.mpr (by rintro _ rfl; exact choice)⟩
      TrialChecks C hs d (p.presents (k.codes hs)) a) : Checked C hs d := by
  have sch := p.schemes (k.codes hs) a (cuts hs p un) (filters hs p rg) (j.collection p comp)
  exact ⟨D,R,a,_,inferInstance,inferInstance,p.presents (k.codes hs),k.basic hs,choice,sch,⟨o⟩⟩

def InterpretsTrials : Prop :=
  ∀ (U : Type) [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x d : U),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory d (application assertion x) →
    ∃ (k : U) (test : U → U → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests U),
      ∀ hs : (Ground.trials (d+k) test dt).Open ∅,
        ∃ C : Compiler ℒₛₑₜ Q (Ground.trials (d+k) test dt) ∅, Checked C hs d

theorem InterpretsTrials.names (h : InterpretsTrials) : InterpretsNames := by
  intro U _ _ x d hc hp hd
  obtain ⟨k,test,dt,Q,build⟩ := h U x d hc hp hd
  refine ⟨k,test,dt,Q,fun hs => ?_⟩
  obtain ⟨C,o⟩ := build hs
  exact ⟨C,o.presented x⟩

theorem lower_of_trials (h : InterpretsTrials) : 𝗣𝗔 ⊢ F 🡒 rfn :=
  lower_of_names h.names

end Cardinals.Triples.Selection
end
