module

public import Cardinals.Triples.SelectionConnectives
public import Cardinals.Triples.SelectionEvaluation

/-!
# Reading membership formulas using the selected commands

A translation supplies tests and their finite checks at each constructor.
The translation is fixed before induction. The negative reading is used for
disjunction and universal quantification by duality. Definability of the
single positive code function suffices for proof-line induction.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Compiler (L : Language) [L.Encodable] [L.LORDefinable]
    (Q : Requests M) (T : Trials M) (s : M) where
  ok : M → M → Prop
  name : M → Prop
  push : M → M → M
  pos : M → M → M
  negCode : M → M → M
  okDef : ℒₒᵣ-relation ok
  posDef : ℒₒᵣ-function₂ pos
  extend : ∀ {n e x}, ok n e → name x → ok (n+1) (push x e)
  opposite : ∀ {n e p}, ok n e → IsSemiformula L n p →
    Opposite Q T s (pos e p) (negCode e p)
  trueCode : ∀ {n e}, ok n e → Q.chosen T s (pos e qqVerum)
  falseCode : ∀ {n e}, ok n e → Q.chosen T s (negCode e qqFalsum)
  literal : ∀ {n e k r v}, ok n e → L.IsRel k r → IsSemitermVec L k n v →
    pos e (qqNRel k r v) = negCode e (qqRel k r v)
  andCode : ∀ {n e p q}, ok n e → IsSemiformula L n p → IsSemiformula L n q →
    Q.Joint T s (pos e p) (pos e q) (pos e (qqAnd p q))
  orCode : ∀ {n e p q}, ok n e → IsSemiformula L n p → IsSemiformula L n q →
    Q.Joint T s (negCode e p) (negCode e q) (negCode e (qqOr p q))
  allCode : ∀ {n e p}, ok n e → IsSemiformula L (n+1) p →
    Q.Bind T s name (fun x => negCode (push x e) p) (negCode e (qqAll p))
  exCode : ∀ {n e p}, ok n e → IsSemiformula L (n+1) p →
    Q.Bind T s name (fun x => pos (push x e) p) (pos e (qqExs p))

namespace Compiler
variable {Q : Requests M} {T : Trials M} {s : M}
variable (C : Compiler L Q T s) (hs : T.Open s)

/-- Construct the logical evaluation from the finite checks, including
the decisions whose premises contain newly named arguments. -/
def logic (hs : T.Open s) : Logic L M where
  ok := C.ok
  sat e p := Q.chosen T s (C.pos e p)
  name := C.name
  push := C.push
  okDef := C.okDef
  satDef := by
    have := C.posDef
    apply DefinablePred.comp (P := (Q.plan T).selected s)
    apply DefinableFunction₂.comp (F := C.pos) <;> infer_instance
  extend := C.extend
  verum := C.trueCode
  falsum := fun h => ((C.opposite h (by simp)).iff hs).mp (C.falseCode h)
  atom := by
    intro n e k r v he hr hv
    rw [C.literal he hr hv]
    exact (C.opposite he (by simp [hr,hv])).iff hs
  conj := fun he hp hq => (C.andCode he hp hq).conj hs
  disj := by
    intro n e p q he hp hq
    have h := (C.orCode he hp hq).conj hs
    rw [(C.opposite he (IsSemiformula.or.mpr ⟨hp,hq⟩)).iff hs,
      (C.opposite he hp).iff hs,(C.opposite he hq).iff hs,← not_or] at h
    exact not_iff_not.mp h
  univ := by
    intro n e p he hp
    have h := (C.allCode he hp).exists_iff hs
    rw [(C.opposite he (IsSemiformula.all.mpr hp)).iff hs] at h
    apply not_iff_not.mp
    rw [h,not_forall]
    apply exists_congr
    intro x
    rw [not_imp]
    exact and_congr_right fun hx => (C.opposite (C.extend he hx) hp).iff hs
  ex := fun he hp => (C.exCode he hp).exists_iff hs

open scoped Cardinals.Triples.Reflection
variable (B : Compiler ℒₛₑₜ Q T s)

def evaluation (hs : T.Open s) (a : Environments (B.logic hs)) (D : M) :
    Reflection.Evaluation D := a.evaluation D

theorem eval_iff (hs : T.Open s) (a : Environments (B.logic hs)) (D e p : M) :
    (B.evaluation hs a D).sat e p ↔ Q.chosen T s (B.pos e p) := Iff.rfl

end Compiler
end Cardinals.Triples.Selection
end
