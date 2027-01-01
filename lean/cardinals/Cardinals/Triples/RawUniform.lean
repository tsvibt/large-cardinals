module

public import Cardinals.Triples.RawStart

/-!
# A single definable selection across arbitrarily large trials
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

/-- The same predicate is used on all trials in the conclusion. The
comparison is two-sided, including for nonstandard bounds and formulas. -/
def Agrees (P : V → Prop) (N s u v : V) :=
  ∀ x < u, Tokens.Legal N s x →
    (P x ↔ Tokens.sat N s v ⟪x,0⟫) ∧ (¬P x ↔ Tokens.sat N s v ⟪x,1⟫)

variable {R : V → V → Prop} {C : Condition V m s}

/-- Valid for any arithmetically recognized open condition. The unused
component of the pairing gives the schedule unboundedly many chances
to handle each request. -/
theorem agreement (arith : ℒₒᵣ-relation₃ (Tokens.room R N C)) (op : Open R N C) :
    ∃ P : V → Prop, (ℒₒᵣ-predicate P) ∧ ∀ u h k : V,
      ∃ (A : Trial V) (D b : V) (F₀ : Page V) (Y : V),
        Realizes R N C A D b F₀ ∧ h ≤ A.h ∧ Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
        Agrees P N s u (Tokens.frame D b F₀.col F₀.names) := by
  let P := fun x => (Tokens.plan arith).selected ∅ ⟪x,0⟫
  have defP : ℒₒᵣ-predicate P := by
    unfold P
    apply DefinablePred.comp (P := (Tokens.plan arith).selected ∅)
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  refine ⟨P,defP,?_⟩
  intro u h k
  obtain ⟨v,⟨M,D,b,F₀,Y,rfl,run,high,path⟩,all⟩ :=
    (Tokens.plan arith).common_below (Tokens.start arith op) (⟪u,1⟫+1) h (k+1)
  refine ⟨M,D,b,F₀,Y,run,high,path,?_⟩
  intro x hx ok
  have a : P x → Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,0⟫ :=
    all _ (lt_succ_iff_le.mpr (pair_le_pair hx.le zero_le))
  have d : ¬P x → Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,1⟫ :=
    fun no => all _ (lt_succ_iff_le.mpr (pair_le_pair hx.le le_rfl))
      ((Tokens.total arith op ok).resolve_left no)
  have conflict := Tokens.incompatible run ok path (height_blocks M.h k)
  exact ⟨⟨a,fun pos => Classical.byContradiction fun no => conflict pos (d no)⟩,
    ⟨d,fun neg yes => conflict (a yes) neg⟩⟩

/-- The numerical base case discharges the recognition hypothesis.
Only the original F, arithmetic definability of R, and the two freely
chosen internal bounds N and s are inputs. -/
theorem selection_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s : V) :
    ∃ (D : V) (P : V → Prop), Enough D N ∧ (ℒₒᵣ-predicate P) ∧
      ∀ u h k : V, ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
        Realizes R N (baseCondition R ar N D s) A D b F₀ ∧ h ≤ A.h ∧
        Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
        Agrees P N (s+1) u (Tokens.frame D b F₀.col F₀.names) := by
  obtain ⟨D,size⟩ := enough N
  obtain ⟨P,defP,agree⟩ := agreement (room_arithmetic R ar N D s size)
    (open_base R ar N D s model size)
  refine ⟨D,P,size,defP,?_⟩
  intro u h k
  obtain ⟨M,d,b,F₀,Y,run,high,path,all⟩ := agree u h k
  have eq : d = D := run.seen.1.1
  subst d
  exact ⟨M,b,F₀,Y,run,high,path,all⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
