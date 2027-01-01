module

public import Cardinals.Triples.SelectionCompiler
public import Cardinals.Triples.SelectionGround

/-!
# The remaining obligations for the lower bound via selection

A failed block is realized with its finitely many supporting tokens on one
trial of the requested size. That trial can then initialize the descent.
The comparison need not be extracted from a single arbitrarily supplied
table. The selection may use the whole unbounded family supplied by C.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.SetTheory
open scoped Cardinals.Triples.Reflection FFL.FirstOrder.Bounding
open Reflection

variable {Q : Requests M} {T : Trials M}

/-- One sufficiently large trial supporting a token together with any
internally finite guard of selected facts. -/
theorem Requests.realize {s p g : M} (hs : T.Open s) (hp : Q.chosen T s p)
    (hg : ∀ q ∈ g, Q.chosen T s q) (h l : M) :
    ∃ w, T.room h l w ∧ T.fits g w ∧ T.sat w p := by
  have all : ∀ q ∈ insert p g, Q.chosen T s q := by
    intro q hq
    rcases mem_bitInsert_iff.mp hq with rfl | m
    · exact hp
    exact hg _ m
  obtain ⟨w,cap,good⟩ := (Q.plan T).common hs all h l
  exact ⟨w,cap,(T.fits_insert.mp good).2,(T.fits_insert.mp good).1⟩

/-- The fields here are proof obligations. They impose no additional clauses
on the finite tables. A support for a negative block may depend on the
assignment and the block index, including nonstandard indices. -/
structure Obligations (C : Compiler ℒₛₑₜ Q T ∅) (hs : T.Open ∅) (x D : M) where
  env : Environments (C.logic hs)
  a : M
  base : M
  height : M
  edges : M
  reserve : base + D ≤ height
  start : a + 4 ≤ edges
  basic : ∀ p < D, (ℒₛₑₜ).IsSentence p → (∃ σ ∈ 𝗕𝗦𝗧, p = ⌜σ⌝) →
    ∀ e, C.ok 0 e → Q.chosen T ∅ (C.pos e p)
  choice : ∀ p < D, (ℒₛₑₜ).IsSentence p → p = ⌜Axiom.choice⌝ →
    ∀ e, C.ok 0 e → Q.chosen T ∅ (C.pos e p)
  sep : ∀ p < D, (ℒₛₑₜ).IsSentence p → ∀ t, IsSemiformula ℒₛₑₜ 1 t →
    IsClosure ℒₛₑₜ p (sepCode t) → ∀ e, C.ok 0 e → Q.chosen T ∅ (C.pos e p)
  repl : ∀ p < D, (ℒₛₑₜ).IsSentence p → ∀ t, IsSemiformula ℒₛₑₜ 2 t →
    IsClosure ℒₛₑₜ p (replCode t) → ∀ e, C.ok 0 e → Q.chosen T ∅ (C.pos e p)
  startBlock : ∀ i, application blockFormula (i+1) < D →
    ∀ e, C.ok 0 e → Q.chosen T ∅ (C.negCode e (application blockFormula (i+1))) →
    ∃ g, (∀ q ∈ g, Q.chosen T ∅ q) ∧ ∃ h l, ∀ w, T.room h l w → T.fits g w →
      T.sat w (C.negCode e (application blockFormula (i+1))) →
      ∃ (R : Descent.Rules a base) (j : M),
        edges ≤ j + (a + 2) ∧ R.active (i+1) 0 height j
  readback : (∀ e, C.ok 0 e → Q.chosen T ∅ (C.pos e (application assertion x))) →
    ∃ θ ≤ x, x = qqExs θ ∧ ∃ y : M, BoundedSatisfied (y ∷ 0) θ

variable {C : Compiler ℒₛₑₜ Q T ∅} {hs : T.Open ∅} {x D : M}

def Obligations.comparison (o : Obligations C hs x D) : Comparison x D where
  toEvaluation := C.evaluation hs o.env D
  a := o.a
  base := o.base
  height := o.height
  edges := o.edges
  reserve := o.reserve
  start := o.start
  zfc := by
    intro p small closed hz
    rcases (zfc_iff p).mp hz with b | ac | ⟨t,form,cl⟩ | ⟨t,form,cl⟩
    · exact o.basic p small closed b
    · exact o.choice p small closed ac
    · exact o.sep p small closed t form cl
    · exact o.repl p small closed t form cl
  block := by
    intro i small e ok bad
    have hn := ((C.opposite (n := 0) (e := e) ok
      (application_closed blockFormula (i+1)).isSemiformula).iff hs).mpr bad
    obtain ⟨g,hg,h,l,init⟩ := o.startBlock i small e ok hn
    obtain ⟨w,cap,old,sat⟩ := Requests.realize hs hn hg h l
    exact init w cap old sat
  readback := fun h => (truth_witness x).mpr (o.readback h)

/-- The test and request language may depend on the proof. The last step
can use openness, proved from one column, when building the command checks. -/
def InterpretsSelection : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x D : V),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory D (application assertion x) →
    ∃ (k : V) (test : V → V → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests V),
      ∀ hs : (Ground.trials (D+k) test dt).Open ∅,
        ∃ C : Compiler ℒₛₑₜ Q (Ground.trials (D+k) test dt) ∅, Nonempty (Obligations C hs x D)

theorem lower_of_column (h : InterpretsSelection) : 𝗣𝗔 ⊢ OneColumn.C 🡒 rfn := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (sentence_iff _ _).mpr
  rintro x ⟨hc,hp,hd⟩
  obtain ⟨D,d⟩ := (proofTest_iff _ x).mp hd
  obtain ⟨k,test,dt,Q,build⟩ := h V x D ((closed_iff x).mp hc) ((prenex_iff x).mp hp) d
  obtain ⟨_,⟨o⟩⟩ := build ((Ground.open_iff (D+k) test dt).mpr f)
  exact o.comparison.sound d

theorem lower_of_selection (h : InterpretsSelection) : 𝗣𝗔 ⊢ F 🡒 rfn := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply Semantics.Imp.models_imply.mpr
  exact fun f => (Semantics.Imp.models_imply.mp
    (models_of_provable (M := V) inferInstance (lower_of_column h)))
    ((Semantics.Imp.models_imply.mp (models_of_provable (M := V)
      inferInstance OneColumn.f_implies_c)) f)

end Cardinals.Triples.Selection
end
