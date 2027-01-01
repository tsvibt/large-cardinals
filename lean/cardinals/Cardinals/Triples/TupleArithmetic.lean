module

public import Cardinals.Triples.TuplePredecessor

/-!
# Ordinary numerical atoms on the full domain

Both arguments must be bottom labels. Apply the arithmetic
relation to their stored values. The complement also handles
pairs with a positive argument.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Cell
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (k B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V)
    {x y : Labels (carrier w)} {S U a z : V}

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)

def arithmetic (w : V) (R : V → V → Prop) (a : V) :=
  π₁ (π₁ a) = base w ∧ π₁ (π₂ a) = base w ∧ R (LabelsPA.fieldAt (π₁ a) 5) (LabelsPA.fieldAt (π₂ a) 5)

include ar in
theorem arithmetic_def : ℒₒᵣ-predicate (arithmetic w R) := by
  unfold arithmetic
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply DefinableRel.comp (P := R)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

theorem transport_arithmetic (ha : (pairs t k B H hb d h).valid x a)
    (f : Action t (point t B H)) (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    arithmetic w R ((pairs t k B H hb d h).push f x y a) ↔ arithmetic w R a := by
  let D := policy t k B H hb d h
  have val (u : V) (hu : (domainAt t k B H hb d h).valid x u) (lo : π₁ u = base w) :
      LabelsPA.fieldAt ((domainAt t k B H hb d h).push f x y u) 5 = LabelsPA.fieldAt u 5 := by
    have p : Ground.CodeAt t H B D x (LabelsPA.fieldAt u 5) u := ⟨hu,lo,rfl⟩
    exact (Ground.push_number t hb H B D f p xy vy).2.2
  unfold arithmetic
  rw [pairs,push_any,pi₁_pair,pi₂_pair,is_base t k B H hb d h ha.1 f xy vy,
    is_base t k B H hb d h ha.2 f xy vy]
  by_cases l : π₁ (π₁ a) = base w
  · by_cases r : π₁ (π₂ a) = base w
    · rw [val _ ha.1 l,val _ ha.2 r]
    simp [r]
  simp [l]

def ordinary (P : V → Prop) (dp : ℒₒᵣ-predicate P)
    (law : ∀ (x y : Labels (carrier w)) (a : V), (pairs t k B H hb d h).valid x a →
      ∀ f : Action t (point t B H), t.table.le (f.fn x) y → y ≠ t.table.e →
        (P ((pairs t k B H hb d h).push f x y a) ↔ P a)) :
    RankTest (pairs t k B H hb d h) (1+1) where
  holds _ a := P a
  defined := by apply DefinablePred.comp (P := P); infer_instance
  image _ dst ha f send hit := (law _ _ _ ha f (send 0 zero_le).1 dst.start).mpr hit
  grow _ dst ha rise hit :=
    (law _ _ _ ha (.unit t (point t B H)) (by simpa using rise.mono zero_le) dst.start).mpr hit

def arithmeticSigns (ar : ℒₒᵣ-relation R) : Signs (pairs t k B H hb d h) (1+1) :=
  ⟨ordinary t k B H hb d h (arithmetic w R) (arithmetic_def (w := w) R ar)
    (fun _ _ _ ha f xy vy => transport_arithmetic t k B H hb d h R ha f xy vy),
   ordinary t k B H hb d h (fun a => ¬arithmetic w R a) (Definable.not (arithmetic_def (w := w) R ar))
    (fun _ _ _ ha f xy vy => not_congr (transport_arithmetic t k B H hb d h R ha f xy vy))⟩

theorem arithmetic_safe (le : k+1 ≤ h) (high : 1+1 < h) :
    Safe (twoQualified (guard t k B H hb d h) le) (arithmeticSigns t k B H hb d h R ar) (0+1) := by
  apply Safe.weaken (mk := (show (0 : V) ≤ 0+1 from zero_le))
  apply Signs.literal high
  intro _ _ _ _ _
  exact Iff.rfl

/-- Tag 0 here is the supplied numerical atom. A translation to
set theory must first expand equality and relativize quantifiers. -/
theorem compile_auxiliary (N : V) (start : Column t H B) (small : k+1 ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h → ∀ (le : k+1 ≤ h), 1+1 < h →
      Compiled (guard t k B H hb d h) le (arithmeticSigns t k B H hb d h R ar)
        (predecessor t k B H hb d h) N := by
  obtain ⟨bound,go⟩ := compile_predecessor t k B H hb d N start small
  exact ⟨bound,fun h hi le high => go h hi le high _ (arithmetic_safe t k B H hb d h R ar le high)⟩

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end