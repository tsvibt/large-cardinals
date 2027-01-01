module
public import Replay.WStandard
public import Replay.SourceCompact
public import Replay.FolEquivalence

@[expose] public section

/-! From a coded structure for nonlogical axioms to the consistency of
the full Hilbert system. No logical axioms are included in the input.
All quantifiers in the checks of the logical rules range over the
arithmetic structure, including its nonstandard codes. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Logic Product.Family Host Arith

def calculus (ax : ArForm) := extend (disj Fol.test ax)
def test (ax : ArForm) := localRule (calculus ax)

variable {ax : ArForm} {X S : Type} [LinearOrder X] {M : Model X S}

theorem logic (ns : List X) (ss : List S) (h : M.eval (model ax) ns ss) :
    M.eval (compositional (disj Fol.test ax)) ns ss := by
  obtain ⟨r,g,e,v,σ,F,t⟩ := (model_eval _ _ _ _).mp h
  refine (compositional_eval M _ ns ss).mpr ⟨e,v,t.init,t.reject,?_,t.impl,t.all,t.refl⟩
  intro a ha w
  rcases (disj_sat _ _ _ _).mp ha with hL|hA
  · exact Fol.valid t σ (relation M r) F.ed F.onto F.eq F.mem a hL w
  exact t.axioms a hA w

theorem admissible (h : M.eval (model ax) [] [])
    (comp : ∀ v, M.eval valid.comp [] [v]) :
    M.eval (invariant (test ax)) [] [] := by
  obtain ⟨e,v,t⟩ := (compositional_eval _ _ _ _).mp (logic _ _ h)
  have c : Clauses M v e (calculus ax) :=
    ⟨t.init,t.reject,t.extend_valid,t.clauses.elim,t.clauses.introAll⟩
  exact invariant_of_guard M _ [] [] valid comp
    (guard_of_witness [] [] ((witness_eval M [] [] _).mpr ⟨e,v,c⟩))

theorem sound (b : M.Basic) (h : M.eval (model ax) [] [])
    (comp : ∀ v, M.eval valid.comp [] [v])
    (ind : ∀ ns ss, M.eval before.induct ns ss) :
    ¬ ∃ z, (refutes (test ax)).sat M.ops [z] :=
  (M.noCode_eval _ [] []).mp (no_refutation M b ind _ (admissible h comp) [] [])

theorem exclude_semantic {d : ℕ} (kw : Source.Consequence (TheoryAt d) (model ax)) :
    Width.ExcludesAt (max d 50) (refutes (test ax)) := by
  intro Y U ord N b hm
  have comp : valid.depth ≤ max d 50 := by rw [valid_depth]; omega
  have ind : before.depth ≤ max d 50 := by rw [before_depth]; omega
  exact sound b (kw N (fun q hq => hm q (hq.mono (le_max_left _ _))))
    (fun v => hm _ ⟨.comprehension valid,comp,rfl⟩ [] [v])
    (hm _ ⟨.induction before,ind,rfl⟩)

theorem exclude_at {d : ℕ} (kw : Two.Provable (TheoryAt d) (model ax)) :
    Width.ExcludesAt (max d 50) (refutes (test ax)) :=
  exclude_semantic (Source.of_provable kw)

theorem supported_semantic (kw : Source.Consequence Theory (model ax)) : Supported (test ax) := by
  obtain ⟨d,h⟩ := Source.compact kw
  refine ⟨max d valid.depth,?_⟩
  intro Y U ord N _ hm
  exact admissible (h N (fun q hq => hm q (hq.mono (le_max_left _ _))))
    (fun v => hm _ ⟨.comprehension valid,le_max_right _ _,rfl⟩ [] [v])

theorem supported (kw : Two.Provable Theory (model ax)) : Supported (test ax) :=
  supported_semantic (Source.of_provable kw)

end Replay.Refutation.Hilbert.Coded
