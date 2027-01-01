module

public import Cardinals.Triples.TupleTerms

/-!
# Realizing a named assignment by one physical tuple

Only the finitely many names in the two requested blocks have to be
present. Both the tuple and the name realization may be nonstandard.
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
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
variable {A : Names V} {ρ : V → V} {e : V}

theorem from_array (u : V) : ∀ n : V, ∀ s : V, ∃ a, tailAt a n = 0 ∧
    ∀ i < n, item a i = zget u (i+s) := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.all
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
      infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := item) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · exact fun _ => ⟨0,tail_zero _,by simp⟩
  intro n ih s
  obtain ⟨a,zero,ok⟩ := ih (s+1)
  refine ⟨⟪a,zget u s⟫,?_,?_⟩
  · rw [tail_shift,pi₁_pair,zero]
  rw [split_all]
  constructor
  · intro i hi
    rw [item_shift,pi₁_pair,ok i hi,add_assoc i 1,add_comm (1 : V) s]
  rw [item_zero,pi₂_pair,zero_add]

local instance nth_def : ℒₒᵣ-function₂[V] nth :=
  FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩

theorem populate (A : Names V) (ar : ℒₒᵣ-function₁[V] ρ) (D n e : V) :
    ∃ a, tailAt a (width D n) = 0 ∧ Matches A ρ D n e a := by
  have := A.read_def
  have spec : ℒₒᵣ-relation[V] (fun j v =>
      (j < n → v = ρ (A.bound e j)) ∧
      ∀ i ≤ D, j = i+n → v = ρ (A.param e i)) := by
    unfold Names.bound Names.param
    definability
  obtain ⟨u,hu⟩ := array_choice (n := width D n) spec (by
    intro j _
    rcases lt_or_ge j n with lt | ge
    · refine ⟨_,fun _ => rfl,fun i _ eq => ?_⟩
      have le : n ≤ i+n := by rw [add_comm]; exact le_self_add
      exact (lt.not_ge (le.trans eq.ge)).elim
    obtain ⟨i,eq⟩ := le_iff_exists_add.mp ge
    rw [add_comm] at eq
    refine ⟨ρ (A.param e i),fun h => (h.not_ge ge).elim,?_⟩
    intro k _ e'
    rw [add_right_cancel (eq.symm.trans e')])
  obtain ⟨a,last,hit⟩ := from_array u (width D n) 0
  simp only [add_zero] at hit
  refine ⟨a,last,?_,?_⟩
  · intro j hj
    have lo : n ≤ width D n := by unfold width; rw [add_comm]; exact le_self_add
    exact (hit j (hj.trans_le lo)).trans ((hu _ (hj.trans_le lo)).1 hj)
  intro i hi
  have lt : i+n < width D n := add_lt_add_left (le_iff_lt_succ.mp hi) n
  exact (hit _ lt).trans ((hu _ lt).2 i hi rfl)

theorem Matches.everywhere {P : V → Prop} (matchA : Matches A ρ D n e a)
    (bv : ∀ i < n, P (ρ (A.bound e i))) (fv : ∀ i ≤ D, P (ρ (A.param e i))) :
    ∀ j < width D n, P (item a j) := by
  intro j hj
  rcases lt_or_ge j n with lt | ge
  · rw [matchA.1 _ lt]
    exact bv _ lt
  obtain ⟨i,eq⟩ := le_iff_exists_add.mp ge
  rw [add_comm] at eq
  rw [eq] at hj ⊢
  have hi : i ≤ D := by
    by_contra no
    exact hj.not_ge (add_le_add_left (lt_iff_succ_le.mp (lt_of_not_ge no)) n)
  rw [matchA.2 _ hi]
  exact fv _ hi

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
