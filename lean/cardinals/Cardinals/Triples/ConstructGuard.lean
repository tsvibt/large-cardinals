module

public import Cardinals.Triples.ConstructNumerals

/-!
# Relativizing nonstandard formulas to a fixed definable class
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable {G H : V → V → V → Prop} {C : α → Prop}

open TemplateOps

def literal (r n i j : V) : V := qqRel 2 r ?[termAt n i,termAt n j]

theorem lit_def (r : V) : ℒₒᵣ-function₃ (literal r) := by
  have : ℒₒᵣ-function₃[V] qqRel := FFL.FirstOrder.Defined.to_definable ⟨qqRel_defined.df⟩
  have : ℒₒᵣ-function₂[V] adjoin := FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
  unfold literal
  apply DefinableFunction₃.comp (F := qqRel)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := adjoin)
  · apply DefinableFunction₂.comp (F := termAt) <;> infer_instance
  apply DefinableFunction₂.comp (F := adjoin)
  · apply DefinableFunction₂.comp (F := termAt) <;> infer_instance
  infer_instance

def ops (g : V) : TemplateOps V where
  good _ := g
  eqv := literal 0
  mem := literal 1
  dg := by infer_instance
  de := lit_def _
  dm := lit_def _

theorem atom_eq (hr : (ℒₛₑₜ).IsRel k r) (g n v : V) :
    (ops g).atom n r v = literal r n (position n v.[0]) (position n v.[1]) := by
  rcases (Selection.Names.rels hr).2 with rfl | rfl <;> simp [atom,mux,ops]

theorem atom_form (g : V) {k r : V} (hr : (ℒₛₑₜ).IsRel k r) (n v : V) :
    IsSemiformula ℒₛₑₜ n ((ops g).atom n r v) := by
  rw [atom_eq hr]
  apply IsSemiformula.rel.mpr
  exact ⟨binary_rel (Selection.Names.rels hr).2,by simp [(term_ok _ _).1]⟩

theorem read_atom (sat : Truth M E G L) (hr : (ℒₛₑₜ).IsRel k r) (g n v I : V)
    (bd : (ops g).atom n r v+n ≤ M) :
    G ((ops g).atom n r v) n I ↔ Interpreted E r (addrVal n I v.[0]) (addrVal n I v.[1]) := by
  have sf := atom_form g hr n v
  rw [atom_eq hr,literal] at bd sf ⊢
  obtain ⟨rel,vec⟩ := IsSemiformula.rel.mp sf
  rw [sat.rel _ _ _ _ _ rel vec bd]
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,(term_ok _ _).2]

theorem denied (sat : Truth M E G L) (sf : IsSemiformula ℒₛₑₜ n u)
    (bd : Matrix.deny u+n ≤ M) (I : V) :
    u+n ≤ M ∧ (G (Matrix.deny u) n I ↔ ¬G u n I) := by
  have l : qqOr (neg ℒₛₑₜ qqFalsum) u+n ≤ M := subBudget bd (by simp [Matrix.deny,equivCode])
  have r : qqOr (neg ℒₛₑₜ u) qqFalsum+n ≤ M := subBudget bd (by simp [Matrix.deny,equivCode])
  refine ⟨subBudget l (by simp),?_⟩
  rw [Matrix.deny,sat.equiv sf (by simp) bd]
  have := sat.bot n I (subBudget r (by simp))
  tauto

theorem remove_slots (n I : V) : ∃ J, ∀ i, zget J i = zget I (i+n) := by
  have ar : ℒₒᵣ-predicate[V] (fun p => π₁ p < I ∧ π₂ p = zget I (π₁ p+n)) := by
    definability
  obtain ⟨J,mem⟩ := finite_part ar (⟪I,I⟫+1)
  have get (i y : V) : ⟪i,y⟫ ∈ J ↔ i < I ∧ y = zget I (i+n) := by
    rw [mem,pi₁_pair,pi₂_pair]
    exact ⟨And.right,fun h => ⟨lt_succ_iff_le.mpr
      (pair_le_pair h.1.le (h.2.le.trans (get_le I _))),h⟩⟩
  have mapping : IsMapping J := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_domain_iff.mp hx
    exact ⟨a,ha,fun b hb => ((get x b).mp hb).2.trans ((get x a).mp ha).2.symm⟩
  refine ⟨J,fun i => ?_⟩
  rcases lt_or_ge i I with hi|hi
  · exact mapping.zget_eq_of_mem ((get i _).mpr ⟨hi,rfl⟩)
  have ne : i ∉ FFL.FirstOrder.Arithmetic.domain J :=
    fun h => (not_lt_of_ge hi) ((get i _).mp (mapping.zget_mem h)).1
  rw [zget_prop_not (.inr ne),zget_far (hi.trans le_self_add)]

def guardClass (φ : SetTheorySemisentence 1) (x : α) := α ⊧/![x] φ

variable (W : Matrix.Presentation E L α) (φ : SetTheorySemisentence 1)

theorem guard_read (sat : Truth B E G L) (hx : L x)
    (bd : (⌜φ⌝ : V)+(n+1) ≤ B) (I : V) :
    G ⌜φ⌝ (n+1) (prepend x I) ↔ domain W (guardClass φ) x := by
  obtain ⟨J,hJ⟩ := remove_slots n I
  have ok : Matches 0 n J I := ⟨by simp,by simpa using hJ⟩
  have le : (0+1 : V) ≤ n+1 := add_le_add zero_le le_rfl
  have eq := padding sat (show IsSemiformula ℒₛₑₜ (0+1 : V) ⌜φ⌝ by simp)
    le bd (ok.cons x)
  have test := sat.read_standard φ (one W hx J)
    (by simpa using (add_le_add (le_refl (⌜φ⌝ : V)) le).trans bd)
  rw [Nat.cast_one] at test
  rw [zero_add] at eq
  exact eq.symm.trans (test.trans ⟨fun h => ⟨hx,h⟩,fun h => h.choose_spec⟩)

theorem guard_def (sat : Truth B E G L) (dd : ℒₒᵣ-predicate L)
    (bd : (⌜φ⌝ : V)+1 ≤ B) : ℒₒᵣ-predicate (domain W (guardClass φ)) := by
  have eq : domain W (guardClass φ) = fun x => L x ∧ G ⌜φ⌝ 1 (prepend x 0) := by
    funext x
    apply propext
    have test (hx : L x) := guard_read W φ sat hx (n := 0) (by simpa using bd) 0
    simp only [zero_add] at test
    exact ⟨fun h => ⟨h.choose,(test h.choose).mpr h⟩,fun h => (test h.1).mp h.2⟩
  rw [eq]
  have := sat.defined
  definability

def translated (T : V) (G : V → V → V → Prop) (c n I : V) := G (Matrix.lookup T c n) n I

/-- One table for all codes in the bound. Free slots retain their
original addresses, including under a nonstandard number of binders. -/
theorem truth (tab : (ops (⌜φ⌝ : V)).Built N (N+1) T)
    (sat : Truth B E G L) (budget : T+N ≤ B) :
    Truth N E (translated T G) (domain W (guardClass φ)) := by
  have guard (n : V) : IsSemiformula ℒₛₑₜ (n+1) (⌜φ⌝ : V) :=
    raiseForm (show IsSemiformula ℒₛₑₜ (1 : V) ⌜φ⌝ by simp) le_add_self
  have form {n c : V} (sf : IsSemiformula ℒₛₑₜ n c) (bd : c+n ≤ N) :
      IsSemiformula ℒₛₑₜ n (Matrix.lookup T c n) :=
    tab.preserves (atom_form _) guard sf bd
  have defn : ℒₒᵣ-relation₃ (translated T G) := by
    have := sat.defined
    unfold translated
    definability
  have cost {c n : V} (bd : c+n ≤ N) : Matrix.lookup T c n+n ≤ B := (bound_lookup T bd).trans budget
  refine ⟨defn,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k r n v I hr hv h
    have b := cost h
    unfold translated
    rw [tab.at_code (IsSemiformula.rel.mpr ⟨hr,hv⟩) h,TemplateOps.step_rel] at b ⊢
    exact read_atom sat hr _ n v I b
  · intro k r n v I hr hv h
    have b := cost h
    unfold translated
    rw [tab.at_code (IsSemiformula.nrel.mpr ⟨hr,hv⟩) h,TemplateOps.step_nrel] at b ⊢
    obtain ⟨ba,no⟩ := denied sat (atom_form _ hr n v) b I
    exact no.trans (not_congr (read_atom sat hr _ n v I ba))
  · intro n I h
    have b := cost h
    unfold translated
    rw [tab.at_code (by simp) h,TemplateOps.step_top] at b ⊢
    exact sat.top _ _ b
  · intro n I h
    have b := cost h
    unfold translated
    rw [tab.at_code (by simp) h,TemplateOps.step_bot] at b ⊢
    exact sat.bot _ _ b
  · intro u v n I h hu hv
    have b := cost h
    unfold translated
    rw [tab.at_code (IsSemiformula.and.mpr ⟨hu,hv⟩) h,TemplateOps.step_and] at b ⊢
    exact sat.conj _ _ _ _ b (form hu (subBudget h (by simp)))
      (form hv (subBudget h (by simp)))
  · intro u v n I h hu hv
    have b := cost h
    unfold translated
    rw [tab.at_code (IsSemiformula.or.mpr ⟨hu,hv⟩) h,TemplateOps.step_or] at b ⊢
    exact sat.disj _ _ _ _ b (form hu (subBudget h (by simp)))
      (form hv (subBudget h (by simp)))
  · intro u n I h hu
    have b := cost h
    unfold translated
    rw [tab.at_code (by simpa using hu) h,TemplateOps.step_all] at b ⊢
    have f := form hu (bindBudget h (by simp))
    have no : IsSemiformula ℒₛₑₜ (n+1) (Matrix.deny ⌜φ⌝) := equiv_form (guard n) (by simp)
    have d : qqOr (Matrix.deny ⌜φ⌝) (Matrix.lookup T u (n+1))+(n+1) ≤ B :=
      bindBudget b (by simp [guardAll,ops])
    rw [guardAll,show (ops (⌜φ⌝ : V)).good (n+1) = ⌜φ⌝ from rfl] at b ⊢
    rw [sat.all _ _ _ b (IsSemiformula.or.mpr ⟨no,f⟩)]
    refine forall_congr' fun x => ?_
    obtain ⟨bg,negate⟩ := denied sat (guard n) (subBudget d (by simp)) (prepend x I)
    rw [sat.disj _ _ _ _ d no f,negate]
    constructor
    · rintro h ⟨hx,t⟩
      exact (h hx).resolve_left (not_not.mpr ((guard_read W φ sat hx bg I).mpr ⟨hx,t⟩))
    intro h hx
    exact or_iff_not_imp_left.mpr fun nn => h ((guard_read W φ sat hx bg I).mp (not_not.mp nn))
  intro u n I h hu
  have b := cost h
  unfold translated
  rw [tab.at_code (by simpa using hu) h,TemplateOps.step_ex] at b ⊢
  have f := form hu (bindBudget h (by simp))
  have d : qqAnd ⌜φ⌝ (Matrix.lookup T u (n+1))+(n+1) ≤ B := bindBudget b (by simp [guardEx,ops])
  rw [guardEx,show (ops (⌜φ⌝ : V)).good (n+1) = ⌜φ⌝ from rfl] at b ⊢
  rw [sat.exs _ _ _ b (IsSemiformula.and.mpr ⟨guard n,f⟩)]
  refine exists_congr fun x => ?_
  rw [sat.conj _ _ _ _ d (guard n) f]
  have test (hx : L x) := guard_read W φ sat hx (subBudget d (by simp)) I
  exact ⟨fun h => ⟨(test h.1).mp h.2.1,h.2.2⟩,
    fun h => ⟨h.1.choose,(test h.1.choose).mpr h.1,h.2⟩⟩

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
