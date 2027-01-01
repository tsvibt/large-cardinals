module

public import Cardinals.Triples.Rise
public import Cardinals.Triples.BottomOrderCut

/-!
# Numerical realization on a paired F trial

The selected history is fixed first. Every internally bounded part of
its numerical diagram can be realized with any additional supported
fact. One array names the initial segment of source numbers on all
these trials. Extra room is measured above the actual trial values.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M)


theorem realize (st : Stable a) (hs : a.backend.trials.Open ∅) {φ : M → Prop} (support : ((requests a Q).plan a.backend.trials).Supports ∅ φ)
    (b h l k : M) :
    ∃ w, Ground.Room n h l w ∧ Guard.paired (core w) ∧ φ w ∧
      ∀ i ≤ b, named a Q ∅ i → Guard.both (core w) (value w i + k) := by
  obtain ⟨g,all,u,r,test⟩ := support
  obtain ⟨s,spec⟩ := finite_part (((requests a Q).plan a.backend.trials).selected_def ∅) (⟪a.tags.decl,b⟫+1)
  have valid : ∀ p ∈ g ∪ s, ((requests a Q).plan a.backend.trials).selected ∅ p := by
    intro p hp
    exact (mem_cup_iff.mp hp).elim (all p) (fun m => ((spec p).mp m).2)
  have member (i : M) (ib : i ≤ b) (hi : named a Q ∅ i) : ⟪a.tags.decl,i⟫ ∈ g ∪ s :=
    mem_cup_iff.mpr (.inr ((spec _).mpr ⟨lt_succ_iff_le.mpr (pair_le_pair le_rfl ib),hi⟩))
  have first := member 0 zero_le (start a Q st hs)
  obtain ⟨w,room,fit,extra⟩ := Guard.reserve (b := a.backend) st.live
    (fun step p => a.keep (fun j => (step.values j).symm) (st.move step p))
    (((requests a Q).plan a.backend.trials).common hs valid) first (h+u) (l+r) k
  refine ⟨w,a.backend.trials.shrink le_self_add le_self_add room,(extra _ first).1,
    test w (a.backend.trials.shrink le_add_self le_add_self room)
      (fun p hp => fit p (mem_cup_iff.mpr (.inl hp))),fun i ib hi => extra i (member i ib hi)⟩

def Diagram (b w : M) :=
  ∀ op ≤ (⟪1,1⟫ : M), ∀ i ≤ b, ∀ j ≤ b, ∀ k ≤ b,
    named a Q ∅ i → named a Q ∅ j → named a Q ∅ k →
    (((requests a Q).plan a.backend.trials).selected ∅ (a.yes op i j k) ↔ Numeric.atom op (value w i) (value w j) (value w k)) ∧
    (((requests a Q).plan a.backend.trials).selected ∅ (a.no op i j k) ↔ ¬Numeric.atom op (value w i) (value w j) (value w k))

/-- The bound m on the literal names, the bound b on the diagram,
and the extra margin k may all be nonstandard. -/
theorem simultaneous_of_column (st : Stable a) (f : M↓[ℒₒᵣ] ⊧ OneColumn.C) (m : M) :
    ∃ A, (∀ i < m, named a Q ∅ (zget A i) ∧ ((requests a Q).plan a.backend.trials).ReadsAs ∅ value i (zget A i)) ∧
      ∀ {φ : M → Prop}, ((requests a Q).plan a.backend.trials).Supports ∅ φ → ∀ b h l k : M,
        ∃ w, Ground.Room n h l w ∧ Guard.paired (core w) ∧
          (φ w ∧ (∀ i < m, Guard.both (core w) i ∧ value w (zget A i) = i) ∧ Diagram a Q b w) ∧
          ∀ i ≤ b, named a Q ∅ i → Guard.both (core w) (value w i + k) := by
  have hs : a.backend.trials.Open ∅ := (Ground.open_iff n _ _).mpr f
  obtain ⟨A,decl,pin⟩ := (order a Q st hs).reserve m
  have kept : ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => ∀ i < m,
      Guard.both (core w) i ∧ value w (zget A i) = i) := by
    refine pin.imp fun w ok i im => ⟨?_,(ok i im).2⟩
    rw [← st.live]
    exact (ok i im).1
  refine ⟨A,decl,fun {φ} hp b h l k => ?_⟩
  have diag : ((requests a Q).plan a.backend.trials).Supports ∅ (Diagram a Q b) := a.diagram (input a Q) ∅ hs b
  exact realize a Q st hs (hp.and (kept.and diag)) b h l k

theorem simultaneous (st : Stable a) (f : M↓[ℒₒᵣ] ⊧ F) (m : M) :
    ∃ A, (∀ i < m, named a Q ∅ (zget A i) ∧ ((requests a Q).plan a.backend.trials).ReadsAs ∅ value i (zget A i)) ∧
      ∀ {φ : M → Prop}, ((requests a Q).plan a.backend.trials).Supports ∅ φ → ∀ b h l k : M,
        ∃ w, Ground.Room n h l w ∧ Guard.paired (core w) ∧
          (φ w ∧ (∀ i < m, Guard.both (core w) i ∧ value w (zget A i) = i) ∧ Diagram a Q b w) ∧
          ∀ i ≤ b, named a Q ∅ i → Guard.both (core w) (value w i + k) :=
  simultaneous_of_column a Q st ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := M) inferInstance OneColumn.f_implies_c)) f) m

/-- A concrete numerical language with no residual tests. -/
def pureNumbers (n : M) : Numeric.Extension n :=
  Numeric.extend (Guard.pairedBackend n (Numeric.tags M) (fun _ _ => False)
    (by definability) (fun _ _ _ _ _ e => e))

theorem stable_pure (n : M) : Stable (pureNumbers n) :=
  ⟨rfl,rfl,fun _ _ h => h⟩

theorem numerical_order_of_column (f : M↓[ℒₒᵣ] ⊧ OneColumn.C) (n : M) :
    (pureNumbers n).backend.Order ((pureNumbers n).requests (input (pureNumbers n) Q)) ∅ :=
  order _ _ (stable_pure n) ((Ground.open_iff n _ _).mpr f)

theorem numerical_order (f : M↓[ℒₒᵣ] ⊧ F) (n : M) :
    (pureNumbers n).backend.Order ((pureNumbers n).requests (input (pureNumbers n) Q)) ∅ :=
  numerical_order_of_column Q ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := M) inferInstance OneColumn.f_implies_c)) f) n

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
