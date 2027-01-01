module

public import Cardinals.Triples.ConstructInternal

/-!
# Arithmetic code generation for decoding nested pairs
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

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace Pack
variable {t : V}

def extend (d i v : V) := concat v (qqBvar (i+d))
def slots (d : V) := Selection.run (extend d) 0

theorem extend_def (d : V) : ℒₒᵣ-function₂ (extend d) := by
  have : ℒₒᵣ-function₂[V] concat := FFL.FirstOrder.Defined.to_definable ⟨concat_defined.df⟩
  have : ℒₒᵣ-function₁[V] qqBvar := FFL.FirstOrder.Defined.to_definable ⟨qqBvar_defined.df⟩
  unfold extend
  definability

theorem slots_def (d : V) : ℒₒᵣ-function₁ (slots d) := Selection.run_def (extend_def d) 0

theorem slots_spec (d : V) : ∀ n : V, Arithmetic.len (slots d n) = n ∧
    ∀ i < n, (slots d n).[i] = qqBvar (i+d) := by
  refine Descent.induction ?_ ?_ ?_
  · have := slots_def d
    have : ℒₒᵣ-function₁[V] Arithmetic.len := FFL.FirstOrder.Defined.to_definable ⟨len_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqBvar := FFL.FirstOrder.Defined.to_definable ⟨qqBvar_defined.df⟩
    have : ℒₒᵣ-function₂[V] nth := FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
    definability
  · simp [slots,Selection.run_zero (extend_def d)]
  intro n ih
  have eq : slots d (n+1) = concat (slots d n) (qqBvar (n+d)) :=
    Selection.run_succ (extend_def d) 0 n
  rw [eq,len_concat,ih.1]
  refine ⟨rfl,fun i hi => ?_⟩
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with h | rfl
  · rw [concat_nth_lt _ _ (by rwa [ih.1]),ih.2 i h]
  exact concat_nth_len' _ _ ih.1

/-- At the innermost level ignore the dummy at the front.
At each wrapper the slots are tail, head, pair, witness, prefix.
The next formula needs tail, witness, prefix, head. -/
def start (n t : V) := subst ℒₛₑₜ (slots 1 (n+1)) t
def perm (m : V) := qqBvar 0 ∷ concat (slots (1+1+1) (m+1)) (qqBvar 1)
def checkPair : SetTheorySemisentence 3 := f“z y x. x = !kpair.dfn y z”
def wrap (m u : V) := qqExs (qqExs (qqAnd ⌜checkPair⌝ (subst ℒₛₑₜ (perm m) u)))
def nextCode (n i u : V) := wrap (n-(i+1)) u
def Plan (n t w : V) := Selection.History (nextCode n) (start n t) n w

theorem start_vec (n : V) : IsSemitermVec ℒₛₑₜ (n+1) (n+1+1) (slots 1 (n+1)) := by
  obtain ⟨len,read⟩ := slots_spec 1 (n+1)
  refine IsSemitermVec.iff.mpr ⟨len,fun i hi => ?_⟩
  rw [read i hi,IsSemiterm.bvar]
  simpa using hi

theorem perm_vec (m : V) :
    IsSemitermVec ℒₛₑₜ (m+1+1+1) (m+1+1+1+1) (perm m) := by
  obtain ⟨len,read⟩ := slots_spec (1+1+1) (m+1)
  refine IsSemitermVec.iff.mpr ⟨by simp [perm,len],?_⟩
  intro i hi
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · simp [perm]
  rw [perm,nth_adjoin_succ]
  have h : i < m+1+1 := by simpa using hi
  rcases (lt_succ_iff_le.mp h).lt_or_eq with h|rfl
  · rw [concat_nth_lt _ _ (by rwa [len]),read i h,IsSemiterm.bvar,← add_assoc,← add_assoc]
    simpa using h
  rw [concat_nth_len' _ _ len,IsSemiterm.bvar]
  exact lt_of_le_of_lt le_add_self (lt_add_one _)

theorem check_form (m : V) : IsSemiformula ℒₛₑₜ (m+1+1+1+1) ⌜checkPair⌝ := by
  have f : IsSemiformula ℒₛₑₜ (1+1+1 : V) ⌜checkPair⌝ := by
    rw [show (1+1+1 : V) = 3 by norm_num]; simpa using Sentence.quote_isSemiformula (V := V) checkPair
  exact raiseForm f (add_le_add (add_le_add le_add_self le_rfl) le_rfl)

theorem wrap_form (sf : IsSemiformula ℒₛₑₜ (m+1+1+1) u) :
    IsSemiformula ℒₛₑₜ (m+1+1) (wrap m u) :=
  IsSemiformula.exs.mpr (IsSemiformula.exs.mpr
    (IsSemiformula.and.mpr ⟨check_form m,sf.subst (perm_vec m)⟩))

theorem next_def : ℒₒᵣ-function₃[V] nextCode := by
  have := slots_def (1+1+1 : V)
  have : ℒₒᵣ-function₂[V] concat := FFL.FirstOrder.Defined.to_definable ⟨concat_defined.df⟩
  have : ℒₒᵣ-function₂[V] adjoin := FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
  have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
  unfold nextCode wrap perm
  definability

theorem plan_def : ℒₒᵣ-relation₃[V] Plan := by
  have := next_def (V := V)
  have := slots_def (1 : V)
  have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
  unfold Plan Selection.History start
  apply Definable.and
  · definability
  apply Definable.all
  apply Definable.imp
  · definability
  apply DefinableRel.comp (P := Eq)
  · definability
  apply DefinableFunction₃.comp (F := nextCode) <;> definability

theorem plan_bound (N T : V) : ∃ D, ∀ n ≤ N, ∀ t ≤ T, ∃ w ≤ D, Plan n t w := by
  have d : ℒₒᵣ-relation[V] (fun p w => Plan (π₁ p) (π₂ p) w) := by
    have := plan_def (V := V)
    definability
  have exists_plan (p : V) : ∃ w, Plan (π₁ p) (π₂ p) w := by
    apply Selection.history_exists
    have := next_def (V := V)
    apply DefinableFunction₃.comp (F := nextCode) <;> infer_instance
  obtain ⟨D,h⟩ := bounded_image d (⟪N,T⟫+1) (fun p _ => exists_plan p)
  refine ⟨D,fun n hn t ht => ?_⟩
  obtain ⟨w,b,e⟩ := h _ (lt_succ_iff_le.mpr (pair_le_pair hn ht))
  exact ⟨w,b.le,by simpa using e⟩

end Pack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
