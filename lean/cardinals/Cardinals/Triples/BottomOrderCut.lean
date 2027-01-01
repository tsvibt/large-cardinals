module

public import Cardinals.Triples.BottomOrder

/-!
# The source arithmetic is an initial segment of the numerical order

This argument precedes the set interpretation. A name bounded by a
single source number on supported trials has a supported value in
the source. Take its least supported bound using PA in the source.
The proof includes nonstandard bounds.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan
variable (A : Plan M) (u : M) {R : M → M → Prop}

theorem supports_def (d : ℒₒᵣ-relation R) :
    ℒₒᵣ-predicate[M] (fun i => A.Supports u (R i)) := by
  have := A.toTrials.roomDef
  have := A.selected_def u
  have := A.toTrials.fits_def
  unfold Plan.Supports
  apply Definable.exs
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinablePred.comp (P := A.selected u)
    infer_instance
  apply Definable.exs
  apply Definable.exs
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := A.room) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := A.fits) <;> infer_instance
  apply DefinableRel.comp (P := R) <;> infer_instance

/-- The family of facts must be arithmetic. Neither the number of
facts nor the guard sizes need be standard. -/
theorem supports_bounded_all (d : ℒₒᵣ-relation R) (b : M)
    (each : ∀ i < b, A.Supports u (R i)) :
    A.Supports u (fun w => ∀ i < b, R i w) := by
  let S (m w : M) := ∀ i < m, R i w
  have ds : ℒₒᵣ-relation S := by
    unfold S
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := R) <;> infer_instance
  have := A.supports_def u ds
  refine Descent.induction (P := fun m => m ≤ b → A.Supports u (S m))
    ?_ ?_ ?_ b le_rfl
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinablePred.comp (P := fun m => A.Supports u (S m)); infer_instance
  · exact fun _ => ⟨∅,by simp,0,0,fun _ _ _ _ h => (not_lt_of_ge zero_le h).elim⟩
  intro m ih mb
  have lt := lt_iff_succ_le.mpr mb
  refine ((ih lt.le).and (each m lt)).imp fun w e i hi => ?_
  rcases (lt_succ_iff_le.mp hi).eq_or_lt with rfl | h
  · exact e.2
  exact e.1 i h

end Plan

namespace Bounded.Store.Backend.Order
variable {n u : M} {a : Backend n} {Q : Requests M}
  (o : a.Order Q u) {i j k : M}

local notation "sched" => Requests.plan (program a.tags Q) a.trials
local notation "decl" => a.bot Q u

include o in
theorem literal (m : M) : ∃ i, decl i ∧ (sched).ReadsAs u value m i := by
  have := a.bot_def Q u
  have := (sched).readsAs_def u value_def
  refine Descent.induction (P := fun m => ∃ i, decl i ∧ (sched).ReadsAs u value m i)
    ?_ o.has_zero ?_ m
  · apply Definable.exs
    apply Definable.and
    · apply DefinablePred.comp (P := decl)
      infer_instance
    apply DefinableRel.comp (P := (sched).ReadsAs u value) <;> infer_instance
  rintro m ⟨i,hi,hm⟩
  obtain ⟨j,hj,s⟩ := o.has_suc hi
  exact ⟨j,hj,(s.and hm).imp fun _ e => e.1.trans (congrArg (· + 1) e.2)⟩

include o in
/-- One internal array of declared names and one guard for an entire
internal initial segment. The numerical cut contains every indicated
value on every trial satisfying this guard with enough room. -/
theorem reserve (b : M) :
    ∃ A, (∀ m < b, decl (zget A m) ∧ (sched).ReadsAs u value m (zget A m)) ∧
      (sched).Supports u (fun w => ∀ m < b, a.live (core w) m ∧ value w (zget A m) = m) := by
  have := a.bot_def Q u
  have := (sched).readsAs_def u value_def
  have d : ℒₒᵣ-relation[M] (fun m i => decl i ∧ (sched).ReadsAs u value m i) := by
    apply Definable.and
    · apply DefinablePred.comp (P := decl); infer_instance
    apply DefinableRel.comp (P := (sched).ReadsAs u value) <;> infer_instance
  obtain ⟨A,hA⟩ := Code.Internal.array_choice d (fun m (_ : m < b) => o.literal m)
  refine ⟨A,hA,(sched).supports_bounded_all u
    (R := fun m w => a.live (core w) m ∧ value w (zget A m) = m) ?_ b ?_⟩
  · have := a.liveDef
    have := core_def (M := M)
    have := value_def (M := M)
    apply Definable.and
    · apply DefinableRel.comp (P := a.live)
      · apply DefinableFunction₁.comp (F := core); infer_instance
      infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := value)
      · infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  intro m hm
  obtain ⟨sel,pin⟩ := hA m hm
  have valid : (sched).Supports u (fun w => a.live (core w) (value w (zget A m))) := by
    apply Plan.supports_of_token (p := ⟪a.tags.decl,zget A m⟫) sel
    intro w tok
    change a.dispatch w _ at tok
    simpa only [dispatch,declare,pi₁_pair,pi₂_pair,ite_true] using tok
  exact (valid.and pin).imp fun _ e => ⟨e.2 ▸ e.1,e.2⟩

def image (m : M) : o.Num := o.num _ (o.literal m).choose_spec.1

theorem image_eq (hi : decl i) (m : M) : o.num i hi = o.image m ↔ (sched).ReadsAs u value m i := by
  have h : (sched).Supports u (fun w => value w (o.literal m).choose = m) :=
    (o.literal m).choose_spec.2
  rw [image, o.num_eq]
  constructor
  · exact fun g => (Plan.Supports.and g h).imp fun _ e => e.1.trans e.2
  exact fun g => (Plan.Supports.and g h).imp fun _ e => e.1.trans e.2.symm

theorem image_zero : o.image 0 = 0 :=
  (o.num_zero _).mpr (o.literal 0).choose_spec.2

theorem image_suc (m : M) : o.image (m+1) = o.suc (o.image m) := by
  rw [image,image,o.num_suc]
  have h : (sched).Supports u (fun w => value w (o.literal m).choose = m) :=
    (o.literal m).choose_spec.2
  exact (h.and (o.literal (m+1)).choose_spec.2).imp fun _ e => by rw [e.1,e.2]

theorem image_lt (m k : M) : o.image m < o.image k ↔ m < k := by
  have h : (sched).Supports u (fun w => value w (o.literal m).choose = m) :=
    (o.literal m).choose_spec.2
  have both := h.and (o.literal k).choose_spec.2
  rw [image,image,o.num_lt]
  constructor
  · intro lt
    obtain ⟨w,⟨e,f⟩,g⟩ := (both.and lt).realize o.opened
    rwa [← e,← f]
  exact fun lt => both.imp fun _ e => by rw [e.1,e.2]; exact lt

theorem image_injective : Function.Injective o.image := by
  intro m k e
  refine le_antisymm (le_of_not_gt fun h => o.irrefl (o.image k) ?_)
    (le_of_not_gt fun h => o.irrefl (o.image k) ?_)
  · exact e ▸ (o.image_lt k m).mpr h
  exact e ▸ (o.image_lt m k).mpr h

private theorem bound_def (i : M) :
    ℒₒᵣ-predicate[M] (fun b => (sched).Supports u (fun w => value w i ≤ b)) := by
  apply Plan.supports_def
  have := value_def (M := M)
  apply DefinableRel.comp (P := (· ≤ ·))
  · apply DefinableFunction₂.comp (F := value) <;> infer_instance
  infer_instance

include o in
theorem bounded (hi : decl i) (b : M) (bound : (sched).Supports u (fun w => value w i ≤ b)) :
    ∃ m ≤ b, (sched).ReadsAs u value m i := by
  obtain ⟨m,hm,no⟩ := least_arith (bound_def (a := a) (Q := Q) (u := u) i) ⟨b,bound⟩
  have small : m ≤ b := le_of_not_gt fun h => no b h bound
  obtain ⟨j,hj,fixed⟩ := o.literal m
  refine ⟨m,small,?_⟩
  rcases o.compare i j hi hj with lt | ge
  · have strict : (sched).Supports u (fun w => value w i < m) :=
      (lt.and fixed).imp fun _ e => e.1.trans_eq e.2
    obtain ⟨w,h⟩ := strict.realize o.opened
    obtain ⟨k,hk⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp (zero_le.trans_lt h))
    have e : m = k+1 := by simpa [add_comm] using hk
    apply False.elim
    apply no k (by rw [e]; exact lt_add_one k)
    exact strict.imp fun _ t => lt_succ_iff_le.mp (e ▸ t)
  exact ((ge.and fixed).and hm).imp fun _ e =>
    le_antisymm e.2 (e.1.2 ▸ le_of_not_gt e.1.1)

include o in
theorem dichotomy (hi : decl i) :
    (∃ m, (sched).ReadsAs u value m i) ∨ ∀ m, (sched).Supports u (fun w => m < value w i) := by
  by_cases ex : ∃ m, (sched).ReadsAs u value m i
  · exact .inl ex
  right
  intro m
  obtain ⟨j,hj,fixed⟩ := o.literal m
  rcases o.compare j i hj hi with lt | le
  · exact (lt.and fixed).imp fun _ e => e.2 ▸ e.1
  obtain ⟨k,_,hk⟩ := o.bounded hi m ((le.and fixed).imp fun _ e => e.2 ▸ le_of_not_gt e.1)
  exact (ex ⟨k,hk⟩).elim

theorem initial {x : o.Num} {m : M} (lt : x < o.image m) : ∃ k < m, o.image k = x := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,fixed⟩ := o.literal m
  rw [← (o.image_eq hj m).mpr fixed, o.num_lt] at lt
  obtain ⟨k,_,hk⟩ := o.bounded hi m ((lt.and fixed).imp fun _ e => (e.1.trans_eq e.2).le)
  obtain ⟨_,⟨g,e⟩,f⟩ := ((lt.and fixed).and hk).realize o.opened
  exact ⟨k,by rwa [← f,← e],((o.image_eq hi k).mpr hk).symm⟩

end Bounded.Store.Backend.Order
end Cardinals.Triples.Selection
end
