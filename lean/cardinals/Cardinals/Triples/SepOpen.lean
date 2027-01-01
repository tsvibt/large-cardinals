module

public import Cardinals.Triples.SepShift

/-!
# Term substitution and the eigenvariable rule within a bounded truth predicate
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

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

def Allowed (Dom : V → Prop) (I : V) := ∀ i, Dom (zget I i)

theorem allowed_def (d : ℒₒᵣ-predicate Dom) : ℒₒᵣ-predicate (Allowed Dom) := by
  unfold Allowed
  definability

theorem Allowed.push (a : Allowed Dom I) (hx : Dom x) : Allowed Dom (prepend x I) := by
  intro i
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [hd_addr]
    exact hx
  rw [tl_addr]
  exact a i

abbrev Admits (E : V → V → Prop) (I : V) := Allowed (Good E) I

theorem admits_def (d : ℒₒᵣ-relation E) : ℒₒᵣ-predicate (Admits E) :=
  allowed_def (good_def d)

theorem Admits.push (a : Admits E I) (hx : Good E x) : Admits E (prepend x I) :=
  Allowed.push a hx

theorem Truth.one (sat : Truth N E S Dom) (ht : IsTerm ℒₛₑₜ t)
    (sf : IsSemiformula ℒₛₑₜ 1 p) (bd : p+1 ≤ N) (b : substs1 ℒₛₑₜ t p+0 ≤ N) (I : V) :
    S (substs1 ℒₛₑₜ t p) 0 I ↔ S p 1 (prepend (addrVal 0 I t) I) := by
  have vec : IsSemitermVec ℒₛₑₜ (1 : V) 0 ?[t] := by simp [ht]
  refine sat.substitute (I := prepend (addrVal 0 I t) I) (J := I) ?_ (.inl ?_) vec sf bd b
  · intro j hj
    have : j = 0 := by simpa using hj
    subst j
    rw [nth_adjoin_zero,hd_addr]
  intro j
  rw [add_zero,tl_addr]

theorem Truth.fresh (sat : Truth N E S Dom)
    (sf : IsSemiformula ℒₛₑₜ 1 p) (bd : p+1 ≤ N)
    (sb : Bootstrapping.shift ℒₛₑₜ p+1 ≤ N) (b : free ℒₛₑₜ p+0 ≤ N) (x I : V) :
    S (free ℒₛₑₜ p) 0 (prepend x I) ↔ S p 1 (prepend x I) := by
  have mv : Move 1 (prepend x I) (prepend x (prepend x I)) := by
    simpa using (Move.insert x I).lift x
  have eq : addrVal 0 (prepend x I) (qqFvar 0) = x := by
    rw [addrVal,free_position,add_zero,hd_addr]
  unfold free at b ⊢
  rw [sat.one (by simp [IsTerm]) sf.shift sb b,eq]
  exact sat.move mv sf bd sb

/-- The eigenvariable rule opens a formula by first shifting it, and
this intermediate code need not be among the visible proof lines. -/
def Room (D N : V) := D ≤ N ∧ ∀ p < D, Bootstrapping.shift ℒₛₑₜ p+1 ≤ N

theorem shift_budget (D : V) : ∃ k, ∀ N ≥ k+1, Room D N := by
  have ar : ℒₒᵣ-relation[V] (fun p y => y = Bootstrapping.shift ℒₛₑₜ p+1) := by
    have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
    definability
  obtain ⟨B,h⟩ := bounded_image ar D (fun _ _ => ⟨_,rfl⟩)
  let k := D+B
  refine ⟨k,fun N hn => ?_⟩
  have le : k ≤ N := (lt_add_one _).le.trans hn
  refine ⟨le_self_add.trans le,?_⟩
  intro p hp
  obtain ⟨_,lt,rfl⟩ := h p hp
  exact lt.le.trans (le_add_self.trans le)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
