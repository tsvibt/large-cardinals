module
public import Replay.Closure
public import Replay.Determinacy
public import Replay.Simulation

@[expose] public section

/-! At fixed depth the same cut works for all formulas within budget,
including arbitrary number and set parameters from the cut. -/
set_option autoImplicit false
namespace Replay
open Product Product.Family Logic
noncomputable section
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

/-- The three schematic conclusions are themselves formulas. The bound
is charged to their argument, before adding any schema quantifiers. -/
def Instances (h : Arithmetic G) (hc : G.Cut I) (f : Two) : Prop :=
  ∀ ns ss, f.comp.eval h hc ns ss ∧ f.induct.eval h hc ns ss ∧ f.det.eval h hc ns ss

theorem instances_of_tables (h : Arithmetic G) (hc : G.Cut I)
    (ht : HasTables G) (hb : TapeClosed G)
    (det : ∀ p, ∃ a, Won (I := I) p (G.side a) (respond a))
    (f : Two) (hd : f.depth ≤ d) : Instances h hc f := by
  intro ns ss
  rw [Two.comp_eval, Two.induct_eval, Two.det_eval]
  have hp := compile_announcement h hc ht f hd ns ss
  refine ⟨comprehension h.toRich hc det _ hp,formula_induction h.toRich hc det _ hp,?_⟩
  obtain ⟨b,c,hw⟩ := payoff_winner h hc ht hb.toBinaryClosed det f hd ns ss
  exact ⟨b,⟨c,hw⟩,fun _ ⟨_,he⟩ => same_tape_winning_side hb hc he hw⟩

/-- Q at one depth gives all instances with at most that depth. The
arithmetic, strategy codes and bounded transfer are on the very same cut. -/
theorem fixed_fragments (hq : Qd d) :
    ∃ (G : Family d) (I : G.Tick → Prop) (h : Arithmetic G) (hc : G.Cut I),
      (∀ i, i+1 < G.size i ∧ q d (i+1) (G.size i)) ∧
      HasBounded G ∧ TapeClosed G ∧ ∀ f : Two, f.depth ≤ d → Instances h hc f := by
  obtain ⟨N,hN,all⟩ := extensional_lower hq
  obtain ⟨I,hc,_,det⟩ := all (library d N id id).extra
  exact ⟨(library d N id id).enrich,I,library_arithmetic d N id id,hc,hN,library_bounded d N id id,
    library_tape d N id id,instances_of_tables (library_arithmetic d N id id) hc
      (library_tables d N id id) (library_tape d N id id) det⟩

def budget : List Two → ℕ
  | [] => 0
  | f :: fs => max f.depth (budget fs)

theorem within_budget {fs : List Two} {f : Two} (hf : f ∈ fs) : f.depth ≤ budget fs := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl | hg
    · exact le_max_left _ _
    · exact le_trans (ih hg) (le_max_right _ _)

/-- No compilation, arithmetic closure, or independently supplied game
hypotheses remain. Formula parameters may be chosen after fixing I. -/
theorem replay_fragments (hr : RW) (fs : List Two) :
    ∃ (G : Family (budget fs)) (I : G.Tick → Prop) (h : Arithmetic G) (hc : G.Cut I),
      HasBounded G ∧ TapeClosed G ∧ ∀ f ∈ fs, Instances h hc f := by
  have hq := diagonal_Q.mp (replay_equiv.mp hr) (budget fs)
  obtain ⟨G,I,h,hc,_,hb,ht,hi⟩ := fixed_fragments hq
  exact ⟨G,I,h,hc,hb,ht,fun _ hf => hi _ (within_budget hf)⟩

end
end Replay
