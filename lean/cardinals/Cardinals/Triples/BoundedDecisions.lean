module

public import Cardinals.Triples.BoundedReadback

/-!
# Selecting numerical equations

A negative test and the one positive alternative are evaluated
on the same tuple in each trial. The old trial suffices for the
extension, so there is no compression cost. The selected positive
token then characterizes support.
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

namespace Bounded

/-- The package can include the premises that qualified the three
parameters. It adds just the positive test to those premises. -/
structure Decision (Q : Requests M) (T : Trials M) (u pos : M) (test : M → Prop) where
  neg : M
  ready : ∀ p ∈ Q.need ⟪0,neg⟫, Q.chosen T u p
  answer : ∃ z, Q.eligible ⟪0,neg⟫ z ∧
    ∀ p ∈ Q.package ⟪0,neg⟫ z, p = pos ∨ p ∈ Q.need ⟪0,neg⟫
  contains : ∀ z, Q.eligible ⟪0,neg⟫ z → pos ∈ Q.package ⟪0,neg⟫ z
  decode : ∃ h l, ∀ w, T.room h l w → T.fits (Q.need ⟪0,neg⟫) w →
    (T.sat w pos ↔ test w) ∧ (T.sat w neg ↔ ¬test w)

namespace Decision
variable {Q : Requests M} {T : Trials M} {u pos : M} {test : M → Prop}
    (d : Decision Q T u pos test)

theorem cases_of_open (hs : T.Open u) : Q.chosen T u d.neg ∨ Q.chosen T u pos := by
  have step (g : M) (op : T.Open g) (inc : Extends (Q.need ⟪0,d.neg⟫) g) :
      Q.Possible T ⟪0,d.neg⟫ g := by
    obtain ⟨z,hz,old⟩ := d.answer
    obtain ⟨h,l,read⟩ := d.decode
    have alt : T.Open (g ∪ Q.package ⟪0,d.neg⟫ z) ∨ T.Open (insert d.neg g) := by
      apply T.compress op
      intro a b i j
      refine ⟨h+(a+i),l+(b+j),fun w cap ok =>
        ⟨w,T.shrink (le_trans le_add_self le_add_self)
          (le_trans le_add_self le_add_self) cap,ok,fun no => ?_⟩⟩
      have signs := read w (T.shrink le_self_add le_self_add cap) (fun p hp => ok p (inc p hp))
      have yes := signs.1.mpr (Classical.byContradiction fun bad => no (signs.2.mpr bad))
      refine ⟨w,T.shrink (le_trans le_self_add le_add_self)
        (le_trans le_self_add le_add_self) cap,fun p hp => ?_⟩
      rcases mem_cup_iff.mp hp with m | m
      · exact ok p m
      rcases old p m with rfl | m
      · exact yes
      exact ok p (inc p m)
    exact alt.elim (fun h => .inr ⟨z,hz,h⟩) (fun h => .inl ⟨_,rfl,h⟩)
  rcases Q.meet T hs d.ready step with ⟨c,eq,hc⟩ | ⟨z,hz,all⟩
  · have e : d.neg = c := by simpa using congrArg pi₂ eq
    exact .inl (e.symm ▸ hc)
  exact .inr (all _ (d.contains z hz))

include d in
theorem iff_support (hs : T.Open u) : Q.chosen T u pos ↔ (Q.plan T).Supports u test := by
  obtain ⟨h,l,decode⟩ := d.decode
  have signs : (Q.plan T).Supports u (fun w =>
      (T.sat w pos ↔ test w) ∧ (T.sat w d.neg ↔ ¬test w)) :=
    ⟨_,d.ready,h,l,decode⟩
  constructor
  · intro sel
    exact (signs.and (Plan.supports_of_token sel (fun _ h => h))).imp fun _ h => h.1.1.mp h.2
  intro yes
  rcases d.cases_of_open hs with sel | h
  · obtain ⟨w,⟨e,t⟩,no⟩ :=
      ((signs.and yes).and (Plan.supports_of_token sel (fun _ h => h))).realize hs
    exact (e.2.mp no t).elim
  exact h

end Decision
end Bounded

end Cardinals.Triples.Selection
end
