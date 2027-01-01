module

public import Cardinals.Triples.PowerInfinity

/-!
# An arithmetic presentation of all basic set axioms from F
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


open FFL.FirstOrder.SetTheory

namespace Profile

/-- Retain the common trial realizations and the numerical row for
arithmetic readback. The bound M covers the saved successor test. -/
structure NumberData (P : V → Prop) (M s : V) : Prop where
  room : probesFit M
  bound : nextCode+(0+1+1) ≤ M
  row : ∀ x, interp P 1 x (s+1+0) ↔ Numerical P x
  filter : Cuts (interp P 1) (Good (interp P 1))
  trials : ∃ m a D, ∃ C : Condition V m a, Rooted C ∧ Realized nextRel next_def M D C P

/-- Keep arbitrary separation requirements on the raw structure. Use the
arithmetic atom for successor and reserve a record for the numerical row. -/
theorem bst_with_numbers (model : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ M, ∃ P : V → Prop, PowerFragment nextRel N s M P ∧ NumberData P M s ∧
      ∃ w : World (interp P 1), w.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  obtain ⟨b,tests⟩ := (basis_available (V := V)).and good_cut
  let k := (N+b)+(unionCode+(subsetCode+collectCode))
  have nk : N ≤ k := le_self_add.trans le_self_add
  have bk : b ≤ k := le_add_self.trans le_self_add
  have hu : unionCode ≤ k := le_self_add.trans le_add_self
  have hs : subsetCode ≤ k := le_self_add.trans (le_add_self.trans le_add_self)
  have hc : collectCode ≤ k := le_add_self.trans (le_add_self.trans le_add_self)
  obtain ⟨L,lk,_,cover⟩ := separation_budget k
  let M := withProbes (L+((encloseCode+2)+(qqVerum+(0+1+1))+(nextCode+(0+1+1))))
  have lm : L ≤ M := le_self_add.trans le_self_add
  have large : k+1 ≤ M := lk.trans lm
  have bd : nextCode+(0+1+1) ≤ M := le_add_self.trans (le_add_self.trans le_self_add)
  have top : qqVerum+(0+1+1) ≤ M :=
    le_add_self.trans (le_self_add.trans (le_add_self.trans le_self_add))
  have room : probesFit M := probes_fit _
  obtain ⟨D,size⟩ := enough M
  have req : ∀ d : V, RequestsAt M s 0 d 0 :=
    fun _ _ h => (not_lt_of_ge zero_le h).elim
  let C := (initial s 0 (fun _ => 0) req).both (separated s 0)
  let tc := orderedTest nextRel next_def D s 0 (fun _ => 0) req
  have op := separated_open nextRel next_def M D s 0 (fun _ => 0) req model size
  have pos : 0 < s+1+0 := (zero_le.trans_lt (lt_add_one s)).trans_le le_self_add
  let args := trivialArgs pos
  have root : Rooted C := fun _ _ _ _ h => h.1.1 0 zero_le
  let tc' := tc.saved nextCode args
  have op' := save_open op (show allowedCode M nextCode 0 from ⟨bd,next_form⟩) args
  obtain ⟨v,act⟩ := start_active tc' size op'
  obtain ⟨P,real,sat,_⟩ := act.complete_model (pos.trans (lt_add_one _)) room
  have root' : Rooted (save C nextCode args) := fun A d t G h => root A d t G h.1
  have sep : Separation k P := fun u h sf =>
    real.separates tc' root' size room sat sf ((cover u h).trans lm)
  have enc : Enclosures P := real.enclosures tc' root' size room sat
    (le_self_add.trans (le_self_add.trans (le_add_self.trans le_self_add))) top
  have un := unions_of_separation sat sep enc hu ((add_le_add hu le_rfl).trans large)
  have col := real.collectors tc' root' size room sat ((add_le_add hc le_rfl).trans large) top
  have power := powers_of_collectors sat sep col hs ((add_le_add hs le_rfl).trans large)
  have nums : Numerals P nextRel s := by
    obtain ⟨A,t,F₀,W,run,_,_,eq⟩ := real 0 0 0
    have view : Seen P M (s+1+0+1+0) D t F₀ := eq
    intro i hi j hj
    have low (u : V) (h : u ≤ s) : u < s+1+0+1+0 :=
      (lt_succ_iff_le.mpr h).trans_le (le_self_add.trans (le_self_add.trans le_self_add))
    have both := raw_numerals (A := A) (F₀ := F₀) (run.seen.2.1.1.1 i hi) (run.seen.2.1.1.1 j hj)
    rw [run.rel] at both
    exact ⟨(view.read_pair run room (binary_rel (.inl rfl)) (low i hi) (low j hj)).trans both.1,
      (view.read_pair run room (binary_rel (.inr rfl)) (low i hi) (low j hj)).trans both.2⟩
  have frag : PowerFragment nextRel k s M P :=
    ⟨⟨large,sat,nums,real.bottom root' room,sep,enc,un⟩,power⟩
  obtain ⟨basis,cut⟩ := tests k M P bk ((lt_add_one _).le.trans large) sat sep
  have w := of_fragment frag basis
  have num := real.numerical_row pos root room sat bd
  obtain ⟨z,hz⟩ := inductive_row w real root' room sat bd num cut
  exact ⟨M,P,restrict_fragment frag nk,⟨room,bd,num,cut,_,_,D,_,root',real⟩,w,w.bst hz⟩

theorem bst_in_model (model : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ M, ∃ P : V → Prop, PowerFragment nextRel N s M P ∧
      ∃ w : World (interp P 1), w.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  obtain ⟨M,P,frag,_,w,h⟩ := bst_with_numbers model N s
  exact ⟨M,P,frag,w,h⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
