module

public import Cardinals.Triples.SelectionLower
public import Cardinals.Triples.SelectionRepresentatives
public import Cardinals.Triples.SelectionUpperCell

/-!
# Selection on F and one-column tables

The tests and requests are arbitrary arithmetic data. For each such choice,
each principle gives one arithmetic predicate meeting all locally extendible requests.
Every bounded portion of its positive answers holds with common trial data.
Conversely this last property alone, even at bound zero, implies the corresponding finite principle.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Ground.Marked
open Code

variable (n : M) (test : M → M → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests M)

structure Solution (S : M → Prop) : Prop where
  defined : ℒₒᵣ-predicate S
  common : ∀ k h l : M, ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧
    Data false g e s B (marks n H L) ∧ ∀ p < k, S p → test ⟪H,L,g,e,s,B,y⟫ p
  meet : ∀ r, (∀ p ∈ Q.need r, S p) →
    (∀ u, (trials n test dt).Open u → Extends (Q.need r) u → Q.Possible (trials n test dt) r u) →
    (∃ c, r = ⟪0,c⟫ ∧ S c) ∨ Q.Answer r S
  decide : ∀ c, (∀ p ∈ Q.need ⟪0,c⟫, S p) → Q.Rule (trials n test dt) c →
    Command S c (Q.eligible ⟪0,c⟫) (Q.premises c)

theorem solution (f : M↓[ℒₒᵣ] ⊧ F) :
    Solution n test dt Q (Q.chosen (trials n test dt) ∅) := by
  have hs := (open_iff n test dt).mpr f
  refine ⟨(Q.plan _).selected_def _,?_,fun _ => Q.meet _ hs,fun _ => Q.command _ hs⟩
  intro k h l
  obtain ⟨w,room,sat⟩ := (Q.plan _).common_below hs k h l
  obtain ⟨H,L,g,e,s,B,y,hi,lj,d,rfl⟩ := room
  exact ⟨_,_,_,_,_,_,_,hi,lj,d,sat⟩

theorem solution_iff : (∃ S, Solution n test dt Q S) ↔ M↓[ℒₒᵣ] ⊧ F := by
  refine ⟨?_,fun f => ⟨_,solution n test dt Q f⟩⟩
  rintro ⟨_,sol⟩
  apply (open_iff n test dt).mp
  apply (trials n test dt).open_empty.mpr
  intro h l
  obtain ⟨H,L,g,e,s,B,y,hi,lj,d,_⟩ := sol.common 0 h l
  exact ⟨_,H,L,g,e,s,B,y,hi,lj,d,rfl⟩

end Ground.Marked

namespace Ground
open Code

variable (n : M) (test : M → M → Prop) (dt : ℒₒᵣ-relation test) (Q : Requests M)

structure Solution (S : M → Prop) : Prop where
  defined : ℒₒᵣ-predicate S
  common : ∀ k h l : M, ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧
    Admits g e s B (marks n H L) ∧ ∀ p < k, S p → test ⟪H,L,g,e,s,B,y⟫ p
  meet : ∀ r, (∀ p ∈ Q.need r, S p) →
    (∀ u, (trials n test dt).Open u → Extends (Q.need r) u → Q.Possible (trials n test dt) r u) →
    (∃ c, r = ⟪0,c⟫ ∧ S c) ∨ Q.Answer r S
  decide : ∀ c, (∀ p ∈ Q.need ⟪0,c⟫, S p) → Q.Rule (trials n test dt) c →
    Command S c (Q.eligible ⟪0,c⟫) (Q.premises c)

theorem solution (f : M↓[ℒₒᵣ] ⊧ OneColumn.C) :
    Solution n test dt Q (Q.chosen (trials n test dt) ∅) := by
  have hs := (open_iff n test dt).mpr f
  refine ⟨(Q.plan _).selected_def _,?_,fun _ => Q.meet _ hs,fun _ => Q.command _ hs⟩
  intro k h l
  obtain ⟨w,room,sat⟩ := (Q.plan _).common_below hs k h l
  obtain ⟨H,L,g,e,s,B,y,hi,lj,d,rfl⟩ := room
  exact ⟨_,_,_,_,_,_,_,hi,lj,d,sat⟩

theorem solution_iff : (∃ S, Solution n test dt Q S) ↔ M↓[ℒₒᵣ] ⊧ OneColumn.C := by
  refine ⟨?_,fun f => ⟨_,solution n test dt Q f⟩⟩
  rintro ⟨_,sol⟩
  apply (open_iff n test dt).mp
  apply (trials n test dt).open_empty.mpr
  intro h l
  obtain ⟨H,L,g,e,s,B,y,hi,lj,d,_⟩ := sol.common 0 h l
  exact ⟨_,H,L,g,e,s,B,y,hi,lj,d,rfl⟩

end Ground
end Cardinals.Triples.Selection
end
