module

public import Cardinals.Triples.ClauseTraces

/-!
# Exact separation over a previously named object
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

variable {P : V → Prop}

def guard02 : V := qqRel 2 1 ?[qqBvar 0,qqBvar 2]

theorem guard_terms (hn : 0 < n) :
    IsSemitermVec ℒₛₑₜ (2 : V) (n+1+1) ?[qqBvar 0,qqBvar 2] := by
  have two : (2 : V) < n+1+1 := by
    rw [show (2 : V) = 0+1+1 by norm_num]
    exact add_lt_add_left (add_lt_add_left hn 1) 1
  have z := (by norm_num : (0 : V) < 2).trans two
  simp [two,z]

theorem guard_form (hn : 0 < n) : IsSemiformula ℒₛₑₜ (n+1+1) (guard02 : V) := by
  have hv := guard_terms hn
  simpa [guard02,binary_rel (V := V) (r := 1) (.inr rfl)] using hv

theorem Compositional.guarded (sat : Compositional N P) (hn : 0 < n)
    (hu : IsSemiformula ℒₛₑₜ (n+1+1) u) (bd : qqAnd guard02 u+(n+1+1) ≤ N) (I j : V) :
    evaluate P (qqAnd guard02 u) n I j ↔ interp P 1 j (zget I 0) ∧ evaluate P u n I j := by
  have guardBound : guard02+(n+1+1) ≤ N :=
    (add_le_add (show guard02 < qqAnd guard02 u by simp).le le_rfl).trans bd
  have law := sat.atoms.rel _ _ _ _ (prepend j (prepend 0 I))
    (binary_rel (.inr rfl)) (guard_terms hn) guardBound
  have tl : zget (prepend j (prepend 0 I)) 2 = zget I 0 := by
    rw [show (2 : V) = 1+1 by norm_num,tl_addr]
    simpa using tl_addr (0 : V) I 0
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,tl] at law
  exact (sat.booleans.conj _ _ _ _ bd (guard_form hn) hu).trans (and_congr law Iff.rfl)

theorem Traces.separation (rows : Traces P s m D H) (sat : Compositional N P)
    (rq : RequestsAt N s m D H) (hi : i < m) (params : Parameters s D H i I)
    (hn : 0 < depthOf H i) (guarded : formulaOf H i = qqAnd guard02 u)
    (hu : IsSemiformula ℒₛₑₜ (depthOf H i+1+1) u) (j : V) :
    interp P 1 j (s+1+i) ↔ interp P 1 j (zget I 0) ∧ evaluate P u (depthOf H i) I j := by
  have z : 0 < width D (depthOf H i) := hn.trans_le le_add_self
  have old : zget I 0 < s+1+i := by
    rw [params 0 z]
    rcases (rq i hi).2 0 z with ⟨eq,hk⟩ | ⟨ne,hk⟩
    · simpa [address,eq] using (show π₂ (refAt H i 0) < s+1+i from
        (lt_succ_iff_le.mpr hk).trans_le le_self_add)
    simpa [address,ne] using add_lt_add_right hk (s+1)
  have law := rows i hi I params j
  have bd := (rq i hi).1.1
  rw [guarded] at bd law
  have iff := sat.guarded hn hu bd I j
  exact ⟨fun h => iff.mp (law.1 h),fun h =>
    law.2 (.inr ⟨_,old,h.1⟩) (iff.mpr h)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
