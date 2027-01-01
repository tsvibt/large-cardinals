module

public import Cardinals.Triples.NumOmega
public import Cardinals.Triples.WireCut

/-!
# Proof soundness and the least inductive row on the same interpretation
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}

open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- The source numerals through s occupy their original addresses.
The rest of the numerical row is not assumed to be covered by these. -/
structure ArithmeticModel (N s a : V) (P : V → Prop) (S : V → V → V → Prop) : Prop where
  model : Matrix.Model N (interp P 1) S
  system : System P a
  numbers : Numerals P Wire.rel s
  records : Wire.RecordsAtom P
  origin : ∃ M, WireData P M s ∧ Compositional M P ∧ N ≤ M

/-- Keep the chosen translation table and reserve extra space for
auxiliary raw formulas before selecting the arithmetic model. -/
theorem arithmetic_from_table (f : V↓[ℒₒᵣ] ⊧ F) (s extra : V) {K : Matrix.Templates V}
    (tab : K.Built N (N+1) T) :
    ∃ a, ∃ P : V → Prop, ArithmeticModel N s a P (Matrix.evalAt T P) ∧
      ∃ M ≥ extra, WireData P M s ∧ Compositional M P := by
  obtain ⟨b,cut⟩ := omission_available (V := V)
  obtain ⟨d,recCut⟩ := Wire.cut_available (V := V)
  let k := T+N+(b+(prevCode+(0+1+1))+d)
  obtain ⟨M,P,full,data,w,bst⟩ := bst_wired f (k+extra) s
  have frag := restrict_fragment full (show k ≤ k+extra from le_self_add)
  have km := (lt_add_one _).le.trans frag.large
  have bp : prevCode+(0+1+1) ≤ k := le_add_self.trans (le_self_add.trans le_add_self)
  have om := cut k M P (le_self_add.trans (le_self_add.trans le_add_self)) km frag.truth frag.separation
  obtain ⟨a,A⟩ := system_of_data data frag.truth w (bp.trans km) om
  have d : ℒₒᵣ-relation (interp P 1) := by
    have := frag.truth.relations
    apply DefinableRel₃.comp (P := interp P) <;> infer_instance
  have truth := tab.truth frag.truth (le_self_add.trans km)
  have base : Good (interp P 1) 0 := good_of_down fun j h => (frag.empty j h).elim
  have sep : Separation (T+N) P := fun u h => frag.separation u (h.trans le_self_add)
  exact ⟨a,P,⟨⟨d,w,bst,base,truth,Matrix.separates_of_cuts w d truth
    (fun _ sf bd I => tab.cuts sep sf bd I)⟩,A,frag.numerals,recCut k M P (le_add_self.trans le_add_self) km frag.truth frag.separation,
    M,data,frag.truth,le_add_self.trans (le_self_add.trans km)⟩,M,
    le_add_self.trans ((lt_add_one _).le.trans full.large),data,frag.truth⟩

theorem arithmetic_model (f : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop, ArithmeticModel N s a P S := by
  obtain ⟨K⟩ := Matrix.templates_exist (V := V)
  obtain ⟨T,tab⟩ := K.table N
  obtain ⟨a,P,A,_⟩ := arithmetic_from_table f s 0 tab
  exact ⟨a,P,_,A⟩

/-- D bounds the proof codes and k bounds the standard Z axioms.
The initial numerical segment s can be requested independently. -/
theorem arithmetic_sound (f : V↓[ℒₒᵣ] ⊧ F) (D k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : ArithmeticModel N s a P S,
        (∀ φ ∈ 𝗭, (⌜φ⌝ : V) ≤ k → A.system.world.Sets↓[ℒₛₑₜ] ⊧ φ) ∧
        ∀ d ≤ D, ∀ p, Proof 𝗭 d p → ∀ I, Matrix.Admits (interp P 1) I → S p 0 I := by
  obtain ⟨l,r⟩ := Matrix.shift_budget D
  let b := D+k+l
  obtain ⟨N,hN,B⟩ := Matrix.budgets b
  obtain ⟨a,P,S,A⟩ := arithmetic_model f N s
  have kb : k ≤ b := le_add_self.trans le_self_add
  have db : D ≤ b := le_self_add.trans le_self_add
  have bn := (lt_add_one _).le.trans hN
  have valid (p : V) (hp : p ≤ b) (ax : p ∈ (𝗦𝗘𝗣).axiomClass) : ∀ I, S p 0 I := by
    obtain ⟨t,⟨sf,cl⟩,u,v⟩ := B p hp ax
    exact A.model.truth.close cl (by rw [add_zero]; exact hp.trans bn) v (A.model.body sf u v)
  refine ⟨N,(add_le_add kb le_rfl).trans hN,a,P,S,A,?_,?_⟩
  · rintro φ (basic | sep) h
    · exact models_theory_iff.mp A.model.basic φ basic
    exact (A.model.truth.sentence A.system.world φ (h.trans (kb.trans bn)) 0).mp
      (valid _ (h.trans kb) (Theory.quote_mem_axiomClass sep) 0)
  intro d hd p pr
  exact A.model.proof (r N ((add_le_add le_add_self le_rfl).trans hN))
    (fun q hq => valid q (hq.le.trans db)) hd pr

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
