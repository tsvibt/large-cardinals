module

public import Cardinals.Triples.SyntaxAddress
public import Cardinals.Triples.SyntaxBank

/-!
# A height schedule independent of semantics

The allowance at the parent dominates the rank and cost of every
earlier result. Obtain a single numeric array of these allowances
in PA before fixing the trial and the literal data.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs

def Schedule (N Y h : V) :=
  ∀ c ≤ N, charge (zget Y c) < h ∧
    ∀ u < c, charge (zget Y u) ≤ zget Y c

theorem schedule_exists (N : V) :
    ∃ Y H, ∀ h : V, H < h → Schedule N Y h := by
  obtain ⟨a,H,ok⟩ := scale_exists (N+1)
  have ar : ℒₒᵣ-relation[V] (fun i y =>
      zget a i = charge y ∧ ∀ j < i, zget a j ≤ y) := by
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
      apply DefinableFunction₁.comp (F := charge); infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  obtain ⟨Y,hy⟩ := array_choice (n := N+1) ar (fun i hi => (ok i hi).2)
  refine ⟨Y,H,fun h high c hc => ?_⟩
  have lt := le_iff_lt_succ.mp hc
  obtain ⟨eq,lower⟩ := hy c lt
  refine ⟨eq ▸ (ok c lt).1.trans_lt high,fun u hu => ?_⟩
  rw [← (hy u (hu.trans lt)).1]
  exact lower u hu

def Room (b : V) := Schedule (limit b) (π₁ (π₂ b)) (height b)

variable {b c n u : V}

theorem Room.high (s : Room b) (hc : c ≤ limit b) : rankAt b c < height b :=
  (charge_bounds (allow b c)).1.trans_lt (s c hc).1

theorem Room.cost (s : Room b) (hc : c ≤ limit b) (uc : u < c) :
    charge (allow b u) ≤ allow b c := (s c hc).2 u uc

theorem Room.rank (s : Room b) (hc : c ≤ limit b) (uc : u < c) :
    rankAt b u ≤ allow b c := (charge_bounds (allow b u)).1.trans (s.cost hc uc)

def Fit (b c n : V) := c+n ≤ limit b

instance fit_def : ℒₒᵣ-relation₃[V] Fit := by
  unfold Fit
  apply DefinableRel.comp (P := (· ≤ ·))
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₁.comp (F := limit); infer_instance

theorem Fit.code (d : Fit b c n) : c ≤ limit b := le_trans le_self_add d

theorem Fit.depth (d : Fit b c n) : n ≤ limit b := by
  unfold Fit at d
  rw [add_comm] at d
  exact le_trans le_self_add d

theorem Fit.child (d : Fit b c n) (lt : u < c) : Fit b u n :=
  (add_le_add_left lt.le n).trans d

theorem Fit.body (d : Fit b c n) (lt : u < c) : Fit b u (n+1) := by
  unfold Fit
  rw [add_comm n,← add_assoc]
  exact (add_le_add_left (lt_iff_succ_le.mp lt) n).trans d

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
