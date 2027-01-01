module

public import Cardinals.Triples.ClauseClosure

/-!
# Uniform separation for all internal unary matrices below any given bound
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

def Separation (N : V) (P : V → Prop) :=
  ∀ u ≤ N, IsSemiformula ℒₛₑₜ 1 u →
    ∀ x I l, ∃ y ≥ l, ∀ j, interp P 1 j y ↔ interp P 1 j x ∧ P ⟪u,1,prepend j I⟫

theorem separation_budget (N : V) :
    ∃ M ≥ N+1, probesFit M ∧ ∀ u ≤ N, existsCode u+1 ≤ M := by
  have ar : ℒₒᵣ-relation[V] (fun u a => a = existsCode u) := by
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    have : ℒₒᵣ-function₂[V] qqOr := FFL.FirstOrder.Defined.to_definable ⟨qqOr_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqExs := FFL.FirstOrder.Defined.to_definable ⟨qqExsists_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqAll := FFL.FirstOrder.Defined.to_definable ⟨qqForall_defined.df⟩
    have : ℒₒᵣ-function₁[V] (neg ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(neg.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold existsCode checkCode equivCode filterCode
    definability
  obtain ⟨b,bound⟩ := bounded_image ar (N+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨withProbes (N+1+b),le_self_add.trans le_self_add,probes_fit _,?_⟩
  intro u hu
  obtain ⟨_,small,rfl⟩ := bound u (le_iff_lt_succ.mp hu)
  exact (lt_iff_succ_le.mp small).trans (le_add_self.trans le_self_add)

/-- All addresses, including all later witnesses, may be parameters.
There is no list of required separations in the input. -/
theorem separation_with_history (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s m : V) (H₀ : V → V)
    (req : ∀ d, RequestsAt N s m d (H₀ d)) :
    ∃ M ≥ N+1, ∃ D, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s ∧
      Traces P s m D (H₀ D) ∧ Separation N P := by
  obtain ⟨M,le,room,cover⟩ := separation_budget N
  have rq : ∀ d, RequestsAt M s m d (H₀ d) := by
    intro d i hi
    obtain ⟨⟨bd,sf⟩,refs⟩ := req d i hi
    exact ⟨⟨bd.trans ((lt_add_one _).le.trans le),sf⟩,refs⟩
  obtain ⟨D,size⟩ := enough M
  obtain ⟨P,real,sat⟩ := separated_truth R ar M D s m H₀ rq model size room
  have root : Rooted (initial s m H₀ rq) := fun _ _ _ _ h => h.1 0 zero_le
  have base := real.forget_cuts
  exact ⟨M,le,D,P,sat,base.numerals room,real.traces room,fun u hu sf =>
    base.separates (historyTest R ar D s m H₀ rq) root size room sat sf (cover u hu)⟩

theorem separation_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s : V) :
    ∃ M ≥ N+1, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s ∧ Separation N P := by
  have req : ∀ d : V, RequestsAt N s 0 d 0 := by
    intro d i hi
    exact (not_lt_of_ge zero_le hi).elim
  obtain ⟨M,le,_,P,sat,num,_,sep⟩ := separation_with_history model R ar N s 0 (fun _ => 0) req
  exact ⟨M,le,P,sat,num,sep⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
