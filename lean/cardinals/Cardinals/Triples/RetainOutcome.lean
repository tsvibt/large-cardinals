module

public import Cardinals.Triples.RetainInputs

/-!
# Record extensions with a specified decision on qualified witnesses
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

def guardedWitness (D n : V) (hr : 5+1 ≤ r) (C : RankTest ((par A D n).prod A.L) r) :=
  C.both (fresh (par A D n) (A.E.raise hr))

def ResultAt (D n : V) (hr : 5+1 ≤ r) (C : RankTest ((par A D n).prod A.L) r)
    (U q : V) (yes : Bool) :=
  if yes then ∃ z, usable A U z ∧ C.holds U ⟪q,z⟫
  else (Premises.bind (guardedWitness A D n hr C)).command.holds U q

theorem result_iff (hr : 5+1 ≤ r) (C : RankTest ((par A D n).prod A.L) r)
    (small : r < A.h) (col : Column A.t A.h U) (ok : readyAt A D U n q)
    {yes : Bool} (answer : ResultAt A D n hr C U q yes) :
    yes = true ↔ ∃ z, usable A U z ∧ C.holds U ⟪q,z⟫ := by
  cases yes with
  | true => exact ⟨fun _ => answer,fun _ => rfl⟩
  | false =>
    refine ⟨by intro h; contradiction,?_⟩
    rintro ⟨z,hz,hit⟩
    apply False.elim
    apply (Premises.bind (guardedWitness A D n hr C)).deny
      (col.truncate (lt_iff_succ_le.mp small)) ok.1 answer z
    exact ⟨hz.1,hit,by change A.E.holds U (π₂ ⟪q,z⟫); rw [pi₂_pair]; exact hz.2⟩

/-- The trial may vary with the required height and future. Both branches
use the same numerical bounds, task and witness test family. -/
def Outcome (R : V → V → Prop) (N s m c n : V) (P refs : V → V) (hr : 5+1 ≤ r)
    (C : ∀ (A : Trial V) (D _b : V), RankTest ((par A D n).prod A.L) r)
    (yes : Bool) (floor l : V) :=
  ∃ (M : Trial V) (D b T x d v E nums outs S G q : V) (g : Word M) (X J U P' F W Z Y : V),
    M.rel = R ∧ floor ≤ M.h ∧ r < M.h ∧ M.h ≤ M.H ∧ Ordered M N D b ∧
    S = pastAt M.h x m ∧ Realization M s m D b T x v d (P D) E ∧
    Joint M s m D b T x d (P D) E nums outs ∧
    Ledger M D b (P D) m S G ∧ (∀ i < m, labelOf G i = zget outs i) ∧
    (∀ i < width D n, item q i = nameFrom nums outs (zget (refs D) i)) ∧
    Carries M D (P D) m S G X J g ∧
    Added M D b (P D) m X J c n ((par M D n).push g (point M.t S 0) (point M.t X 0) q) U P' F ∧
    ResultAt M D n hr (C M D b) U (tupleOf F m) yes ∧
    Chain M.t M.h (cost M.h+1) U W ∧ Chain M.t M.h (cost M.h+1) W Z ∧ Chain M.t M.h l Z Y

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
