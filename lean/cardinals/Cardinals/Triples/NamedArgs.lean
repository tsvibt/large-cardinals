module

public import Cardinals.Triples.NamedRoom

/-!
# Internal arrays of references and numerical starting conditions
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

variable {g : Word A} {F₀ F₁ : Page V}

/-- The list may depend on the width parameter chosen by the compiler.
Indices refer to the same addresses at every realization. -/
structure Args (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s n : V) where
  refs : V → V
  bound : ∀ D, ∀ i < width D n, zget (refs D) i < s

def Args.uses (args : Args V s n) (D I q : V) :=
  ∀ i < width D n, item q i = zget I (zget (args.refs D) i)

theorem Args.prepare (args : Args V s n) (D : V) (good : Names A s T I) :
    ∃ q, readyAt A D T n q ∧ args.uses D I q := by
  have ar : ℒₒᵣ-relation[V] (fun i a => a = zget I (zget (args.refs D) i)) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  obtain ⟨G,get⟩ := array_choice (n := width D n) ar (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨q,last,each⟩ := from_array G (width D n) 0
  have read : args.uses D I q := by
    intro i hi
    rw [each i hi,add_zero,get i hi]
  have all (i) (hi : i < width D n) : usable A T (item q i) := by
    rw [read i hi]
    exact good _ (args.bound D i hi)
  exact ⟨q,⟨⟨last,fun i hi => (all i hi).1⟩,fun i hi => (all i hi).2⟩,read⟩

theorem Args.send {args : Args V s n} (read : args.uses D I q)
    (mov : Maps A s T I U J g) :
    args.uses D J ((par A D n).push g (point A.t T 0) (point A.t U 0) q) := by
  intro i hi
  unfold par
  rw [push_item A.L _ _ _ _ hi,read i hi,mov _ (args.bound D i hi)]

/-- A concrete way for a later request to name a previous witness,
regardless of the value of D. -/
def repeatName (n : V) (hi : i < s) : Args V s n where
  refs D := Classical.choose (constant_array i (width D n))
  bound D j hj := by
    rw [Classical.choose_spec (constant_array i (width D n)) j hj]
    exact hi

theorem repeat_uses (hi : i < s) (I q D n : V)
    (read : (repeatName n hi).uses D I q) :
    ∀ j < width D n, item q j = zget I i := by
  intro j hj
  have eq := read j hj
  unfold repeatName at eq
  dsimp only at eq
  rwa [Classical.choose_spec (constant_array i (width D n)) j hj] at eq

open Classical in
/-- Initially name every numeral through s and every output of the
prescribed internal history. Retain the actual tuples of that history. -/
def initial (s m : V) (P : V → V) (req : ∀ D, RequestsAt N s m D (P D)) : Condition V m (s+1+m) where
  holds A D _ F₀ :=
    (∀ i ≤ s, A.Number F₀.col i (zget F₀.names i)) ∧
    ∀ i < m, zget F₀.codes i = zget (P D) i ∧
      labelOf F₀.entries i = zget F₀.names (s+1+i) ∧
      ∀ j < width D (depthOf (P D) i),
        item (tupleOf F₀.entries i) j =
          zget F₀.names (if π₁ (refAt (P D) i j) = 0 then π₂ (refAt (P D) i j)
            else s+1+π₂ (refAt (P D) i j))
  carry := by
    intro M D b F₀ F₁ g go old
    constructor
    · intro i hi
      rw [go.names i ((lt_succ_iff_le.mpr hi).trans_le le_self_add)]
      exact Common.transport M (old.1 i hi) g go.move.le go.move.dst.edge.target.start
    intro i hi
    obtain ⟨eq,out,read⟩ := old.2 i hi
    refine ⟨(go.codes i hi).trans eq,?_,?_⟩
    · rw [(go.ledger i hi).2,out,go.names _ (add_lt_add_right hi (s+1))]
    intro j hj
    have depth : depthOf F₀.codes i = depthOf (P D) i := by unfold depthOf; rw [eq]
    rw [(go.ledger i hi).1,depth]
    unfold par
    rw [push_item M.L _ _ _ _ hj,read j hj]
    rw [go.names]
    rcases (req D i hi).2 j hj with ⟨eq0,hk⟩ | ⟨ne,hk⟩
    · rw [ite_eq_left eq0]
      exact (lt_succ_iff_le.mpr hk).trans_le le_self_add
    rw [ite_eq_right ne]
    exact add_lt_add_right (hk.trans hi) _

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
