module

public import Cardinals.Triples.BoundedRows
public import Cardinals.Triples.RowLower

/-!
# Lower-bound reduction using numerical records and searches

This is a sufficient condition for the PA implication. It leaves
the concrete interpretation and the negative block start open.
The presentation can be changed before supplying these inputs.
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

variable {Q : Requests M} {T : Trials M} {C : Compiler ℒₛₑₜ Q T ∅}
    {hs : T.Open ∅} {d : M} {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V]

/-- No verification or external truth comparison field. -/
structure LocalArithmetic (Q : Requests M) (T : Trials M)
    [V↓[ℒₛₑₜ] ⊧* 𝗭] (s : D.Presents R V) where
  tests : s.BottomTests (Q.plan T) ∅
  order : tests.Ordered
  add : tests.Recorded (· + ·)
  mul : tests.Recorded (· * ·)
  search : tests.Searches (Verification.matrix syntaxTests.partialTrue).val

def LocalArithmetic.trials [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] {s : D.Presents R V}
    {a : D.Reads (C.logic hs) R} (z : LocalArithmetic Q T s) (start : BlockStart C hs d s a) :
    TrialChecks C hs d s a where
  toBlockStart := start
  tests := z.tests
  matrix := (z.order.arithmetic z.add z.mul).checks
    (Names.Presents.BottomTests.Searches.prepare z.search hs)

def LocallyChecked (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (d : M) : Prop :=
  ∃ (D : Names M) (R : M → M → M → Prop) (a : D.Reads (C.logic hs) R)
    (U : Type) (_ : SetStructure U) (_ : Nonempty U) (s : D.Presents R U)
    (b : U↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧) (c : U↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (sch : D.Schemes (C.logic hs) R),
    letI : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
    Nonempty (BlockStart C hs d s a) ∧ Nonempty (LocalArithmetic Q T s)

theorem LocallyChecked.checked (h : LocallyChecked C hs d) : Checked C hs d := by
  obtain ⟨D,R,a,U,str,ne,s,b,c,sch,⟨start⟩,⟨z⟩⟩ := h
  let _ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := s.model a b c sch
  exact ⟨D,R,a,U,str,ne,s,b,c,sch,⟨z.trials start⟩⟩

/-- Direct application on selected rows. As in RowChecks.checked, Choice
is a separate input here. -/
theorem RowChecks.locallyChecked {X I N : Type} [Zero N] [LT N] {data : LabelData X I N}
    {L : data.Cells} (k : RowChecks L Q T ∅) (hs : T.Open ∅) [Nonempty (k.codes hs).World]
    (p : L.rows.Naming D R) (a : D.Reads (C.logic hs) R)
    (un : UnaryRequests Q T ∅ p (C.logic hs)) (rg : RangeRequests Q T ∅ p (C.logic hs))
    {Y K : Type*} {G : Rows Y K} (j : Rows.Cut L.rows G) (comp : j.Compares p (C.logic hs))
    (choice : (k.codes hs).World↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (data : letI : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
        Semantics.ModelsSet.union_iff.mpr ⟨k.zf hs p a un rg j comp,
          models_theory_iff.mpr (by rintro _ rfl; exact choice)⟩
      Nonempty (BlockStart C hs d (p.presents (k.codes hs)) a) ∧
      Nonempty (Bounded.RowArithmetic (k.codes hs) (StepTest.induction hs k.steps) p Q T ∅)) :
    LocallyChecked C hs d := by
  have sch := p.schemes (k.codes hs) a (cuts hs p un) (filters hs p rg) (j.collection p comp)
  let _ : (k.codes hs).World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := (p.presents (k.codes hs)).model a
    (k.basic hs) choice sch
  obtain ⟨start,⟨z⟩⟩ := data
  have o := z.numbers.ordered (StepTest.induction hs k.steps) (k.codes hs)
  exact ⟨D,R,a,_,inferInstance,inferInstance,p.presents (k.codes hs),k.basic hs,choice,sch,
    start,⟨⟨_,o,z.add.record hs o,z.mul.record hs o,z.search⟩⟩⟩

def InterpretsBounded : Prop :=
  ∀ (U : Type) [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x d : U),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory d (application assertion x) →
    ∃ (k : U) (test : U → U → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests U),
      ∀ hs : (Ground.trials (d+k) test dt).Open ∅,
        ∃ C : Compiler ℒₛₑₜ Q (Ground.trials (d+k) test dt) ∅, LocallyChecked C hs d

theorem lower_of_bounded (h : InterpretsBounded) : 𝗣𝗔 ⊢ F 🡒 rfn := by
  apply lower_of_trials
  intro U _ _ x d hc hp hd
  obtain ⟨k,test,dt,Q,build⟩ := h U x d hc hp hd
  refine ⟨k,test,dt,Q,fun hs => ?_⟩
  obtain ⟨C,o⟩ := build hs
  exact ⟨C,o.checked⟩

end Cardinals.Triples.Selection
end
