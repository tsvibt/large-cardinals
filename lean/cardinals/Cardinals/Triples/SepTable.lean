module

public import Cardinals.Triples.SepStep

/-!
# Translation tables through any internal syntax bound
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



namespace TemplateOps
variable (K : TemplateOps V)

def Built (N l T : V) :=
  ∀ c < l, ∀ n ≤ N, IsSemiformula ℒₛₑₜ n c → lookup T c n = K.step T c n

theorem built_def (N : V) : ℒₒᵣ-relation (K.Built N) := by
  have := K.step_def
  have := sf_def (M := V) ℒₛₑₜ
  unfold Built
  definability

theorem stable (same : ∀ i < c, zget T i = zget U i) (sf : IsSemiformula ℒₛₑₜ n c) :
    K.step T c n = K.step U c n := by
  rcases IsSemiformula.case_iff.mp sf with
    (⟨k,r,v,_,_,rfl⟩ | ⟨k,r,v,_,_,rfl⟩ | rfl | rfl |
     ⟨u,v,_,_,rfl⟩ | ⟨u,v,_,_,rfl⟩ | ⟨u,_,rfl⟩ | ⟨u,_,rfl⟩)
  · simp
  · simp
  · simp
  · simp
  · rw [step_and,step_and,lookup,lookup,lookup,lookup,same u (by simp),same v (by simp)]
  · rw [step_or,step_or,lookup,lookup,lookup,lookup,same u (by simp),same v (by simp)]
  · rw [step_all,step_all,lookup,lookup,same u (by simp)]
  rw [step_ex,step_ex,lookup,lookup,same u (by simp)]

theorem extend (old : K.Built N l T) : ∃ U, K.Built N (l+1) U := by
  have ds : ℒₒᵣ-relation[V] (fun n y => y = K.step T l n) := by
    have := K.step_def
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := K.step) <;> infer_instance
  obtain ⟨row,hr⟩ := array_choice (n := N+1) ds (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨tail,ht⟩ := constant_array row 1
  obtain ⟨U,same,last⟩ := append_letters T l tail 1
  refine ⟨U,fun c hc n hn sf => ?_⟩
  have cl := lt_succ_iff_le.mp hc
  rw [K.stable (U := T) (fun i hi => same i (hi.trans_le cl)) sf]
  rcases cl.lt_or_eq with h|rfl
  · rw [← old c h n hn sf,lookup,lookup,same c h]
  have endRow : zget U c = row := by simpa using (last 0 _root_.zero_lt_one).trans (ht 0 _root_.zero_lt_one)
  rw [lookup,endRow]
  exact hr n (lt_succ_iff_le.mpr hn)

theorem table (N : V) : ∃ T, K.Built N (N+1) T := by
  refine Descent.induction (P := fun l => ∃ T, K.Built N l T) ?_
    ⟨0,fun _ lt => (not_lt_of_ge zero_le lt).elim⟩ ?_ (N+1)
  · have := K.built_def N
    apply Definable.exs
    apply DefinableRel.comp (P := K.Built N) <;> infer_instance
  rintro l ⟨T,h⟩
  exact K.extend h

theorem Built.at_code {K : TemplateOps V} (tab : K.Built N (N+1) T)
    (sf : IsSemiformula ℒₛₑₜ n c) (bd : c+n ≤ N) : lookup T c n = K.step T c n :=
  tab c (lt_succ_iff_le.mpr (le_self_add.trans bd)) n (le_add_self.trans bd) sf

end TemplateOps

namespace Templates

variable (K : Templates V)

abbrev Built (N l T : V) := K.toTemplateOps.Built N l T

theorem table (N : V) : ∃ T, K.Built N (N+1) T := K.toTemplateOps.table N

end Templates

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
