module

public import Cardinals.Triples.BoundedDispatch

/-!
# Columns and edges with variable table data

At the point where we define the ground test relation the table
itself varies. Keep the trial code as an additional argument of
each predicate, then prove agreement with the typed operations
under the validity proof carried by a ground trial.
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

namespace Bounded.Store.GroundCode
open Code Code.Internal IsMapping

def graph (w : M) := π₁ (tail 2 w)
def unit (w : M) := π₁ (tail 3 w)
def carrier (w : M) := π₁ (tail 4 w)

instance graph_def : ℒₒᵣ-function₁[M] graph := by
  have := tail_def (M := M) 2
  unfold graph
  definability
instance unit_def : ℒₒᵣ-function₁[M] unit := by
  have := tail_def (M := M) 3
  unfold unit
  definability
instance carrier_def : ℒₒᵣ-function₁[M] carrier := by
  have := tail_def (M := M) 4
  unfold carrier
  definability

open Classical in
def entry (w S i : M) : M := if zget S i ∈ carrier w then zget S i else unit w

instance entry_def : ℒₒᵣ-function₃[M] entry := by
  have d : ℒₒᵣ-relation₄[M] (fun y w S i =>
      (zget S i ∈ carrier w → y = zget S i) ∧
      (¬zget S i ∈ carrier w → y = unit w)) := by
    apply Definable.and
    · apply Definable.imp
      · apply DefinableRel.comp (P := (· ∈ ·))
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        apply DefinableFunction₁.comp (F := carrier); infer_instance
      apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel.comp (P := (· ∈ ·))
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := unit); infer_instance
  apply d.of_iff
  intro v
  change v 0 = entry (v 1) (v 2) (v 3) ↔ _
  by_cases e : zget (v 2) (v 3) ∈ carrier (v 1) <;> simp [entry,e]

def column (w h S : M) :=
  (∀ i j, i < j → j ≤ h → ¬cmp false (graph w) (unit w) (entry w S j) (entry w S i)) ∧
    entry w S h ≠ unit w

instance column_def : ℒₒᵣ-relation₃[M] column := by
  unfold column
  apply Definable.and
  · apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := cmp false)
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · apply DefinableFunction₁.comp (F := unit); infer_instance
    · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply Definable.not
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₁.comp (F := unit); infer_instance

def position (w S U i j : M) :=
  ∃ n v, ValidWord (carrier w) v n ∧
    (∀ k < n, cmp false (graph w) (unit w) (entry w S 0) (zget v k)) ∧
    (∀ k ≤ i, ties false (graph w) (unit w) (Code.Internal.run n (graph w) v (entry w S k)) (entry w U k)) ∧
    cmp false (graph w) (unit w) (Code.Internal.run n (graph w) v (entry w U i)) (entry w U j)

instance position_def : ℒₒᵣ-relation₅[M] position := by
  unfold position
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := ValidWord)
    · apply DefinableFunction₁.comp (F := carrier); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp false)
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · apply DefinableFunction₁.comp (F := unit); infer_instance
    · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := ties false)
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · apply DefinableFunction₁.comp (F := unit); infer_instance
    · apply DefinableFunction₄.comp (F := Code.Internal.run)
      · infer_instance
      · apply DefinableFunction₁.comp (F := graph); infer_instance
      · infer_instance
      apply DefinableFunction₃.comp (F := entry) <;> infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableRel₄.comp (P := cmp false)
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · apply DefinableFunction₁.comp (F := unit); infer_instance
  · apply DefinableFunction₄.comp (F := Code.Internal.run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := entry) <;> infer_instance

def edge (w h S U : M) :=
  column w h S ∧ column w h U ∧
    ¬cmp false (graph w) (unit w) (entry w U 0) (entry w S h) ∧
    ∀ i j, i < j → j ≤ h → position w S U i j

instance edge_def : ℒₒᵣ-relation₄[M] edge := by
  unfold edge
  apply Definable.and
  · apply DefinableRel₃.comp (P := column) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := column) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₄.comp (P := cmp false)
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · apply DefinableFunction₁.comp (F := unit); infer_instance
    · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₅.comp (P := position) <;> infer_instance

variable {w : M} (t : Valid false (graph w) (unit w) (carrier w))

theorem entry_eq (S i : M) : entry w S i = coord t S i := by
  by_cases e : zget S i ∈ carrier w <;> simp [entry,coord,point,e,Valid.table]

theorem column_iff (h S : M) : column w h S ↔ Column t h S := by
  simp only [column,entry_eq t]
  constructor
  · rintro ⟨r,ne⟩
    exact ⟨fun i j ij jh k => r i j ij jh ((t.rep.le _ _).mpr k),
      fun he => ne (congrArg Subtype.val he)⟩
  intro c
  exact ⟨fun _ _ ij jh k => c.strict ij jh ((t.rep.le _ _).mp k),
    fun he => c.visible (Subtype.ext he)⟩

theorem position_iff (S U i j : M) : position w S U i j ↔ Position t S U i j := by
  simp only [position,entry_eq t]
  constructor
  · rintro ⟨n,v,p,high,eq,cap⟩
    exact ⟨n,v,p,act_fix t p high,
      fun k hk => (t.rep.tied (act t p (point t S k)) (point t U k)).mp (eq k hk),
      (t.rep.le (act t p (point t U i)) (point t U j)).mp cap⟩
  rintro ⟨n,v,p,fix,eq,cap⟩
  exact ⟨n,v,p,(act_fix_iff t p (point t S 0)).mp fix,
    fun k hk => (t.rep.tied (act t p (point t S k)) (point t U k)).mpr (eq k hk),
    (t.rep.le (act t p (point t U i)) (point t U j)).mpr cap⟩

theorem edge_iff (h S U : M) : edge w h S U ↔ Edge t h S U := by
  simp only [edge,column_iff t,entry_eq t,position_iff t]
  constructor
  · rintro ⟨c,d,gap,b⟩
    exact ⟨c,d,fun k => gap ((t.rep.le _ _).mpr k),fun i j => b i j⟩
  intro a
  exact ⟨a.source,a.target,fun k => a.gap ((t.rep.le _ _).mp k),fun _ _ ij jh => a.at_pos ij jh⟩

end Bounded.Store.GroundCode

end Cardinals.Triples.Selection
end
