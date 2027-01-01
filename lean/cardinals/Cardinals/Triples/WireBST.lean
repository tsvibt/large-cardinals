module

public import Cardinals.Triples.WireInductive
public import Cardinals.Triples.SelectCompare

/-!
# The set quotient with the enriched numerical relation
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
structure WireData (P : V → Prop) (M s : V) : Prop where
  room : probesFit M
  bound : hopCode+(0+1+1) ≤ M
  regions : Regions P s (s+1) (s+1+1)
  agreement : AgreesBelow M P (s+1) (s+1+1)
  row : ∀ x, interp P 1 x (s+1+1+1) ↔ Tagged P x
  filter : Cuts (interp P 1) (Good (interp P 1))
  selected : qqVerum+(0+1+1) ≤ M ∧
    ∃ D, Enough D M ∧ Realized Wire.rel Wire.rel_def M D (cutCondition s) P
  trials : ∃ m a D, ∃ C : Condition V m a, Rooted C ∧ Realized Wire.rel Wire.rel_def M D C P

/-- Keep arbitrary separation requirements on the raw structure. Use the
arithmetic atom for successor and reserve a record for the numerical row. -/
theorem bst_wired (model : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ M, ∃ P : V → Prop, PowerFragment Wire.rel N s M P ∧ WireData P M s ∧
      ∃ w : World (interp P 1), w.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  obtain ⟨b,tests⟩ := (basis_available (V := V)).and good_cut
  let k := (N+b)+(unionCode+(subsetCode+collectCode))
  have nk : N ≤ k := le_self_add.trans le_self_add
  have bk : b ≤ k := le_add_self.trans le_self_add
  have hu : unionCode ≤ k := le_self_add.trans le_add_self
  have hs : subsetCode ≤ k := le_self_add.trans (le_add_self.trans le_add_self)
  have hc : collectCode ≤ k := le_add_self.trans (le_add_self.trans le_add_self)
  obtain ⟨L,lk,_,cover⟩ := separation_budget k
  let M := withProbes (L+((encloseCode+2)+(qqVerum+(0+1+1))+(hopCode+(0+1+1))))
  have lm : L ≤ M := le_self_add.trans le_self_add
  have large : k+1 ≤ M := lk.trans lm
  have bd : hopCode+(0+1+1) ≤ M := le_add_self.trans (le_add_self.trans le_self_add)
  have top : qqVerum+(0+1+1) ≤ M :=
    le_add_self.trans (le_self_add.trans (le_add_self.trans le_self_add))
  have room : probesFit M := probes_fit _
  obtain ⟨D,size⟩ := enough M
  let C := cutCondition s
  let tc := cutTest Wire.rel Wire.rel_def M D s
  have op := cut_open Wire.rel Wire.rel_def M D s model size
  have pos : 0 < s+1+1+1 := zero_le.trans_lt (lt_add_one _)
  let args := trivialArgs pos
  have root : Rooted C := fun _ _ _ _ h => h.1 0 zero_le
  let tc' := tc.saved hopCode args
  have op' := save_open op (show allowedCode M hopCode 0 from ⟨bd,hop_code_form⟩) args
  obtain ⟨v,act⟩ := start_active tc' size op'
  obtain ⟨P,real,sat,_⟩ := act.complete_model (pos.trans (lt_add_one _)) room
  have root' : Rooted (save C hopCode args) := fun A d t G h => root A d t G h.1
  have sep : Separation k P := fun u h sf =>
    real.separates tc' root' size room sat sf ((cover u h).trans lm)
  have enc : Enclosures P := real.enclosures tc' root' size room sat
    (le_self_add.trans (le_self_add.trans (le_add_self.trans le_self_add))) top
  have un := unions_of_separation sat sep enc hu ((add_le_add hu le_rfl).trans large)
  have col := real.collectors tc' root' size room sat ((add_le_add hc le_rfl).trans large) top
  have power := powers_of_collectors sat sep col hs ((add_le_add hs le_rfl).trans large)
  have old := real.before_save
  have nums := old.cut_numerals room
  have regions := old.regions Wire.has_forward room
  have agree := old.agrees_below Wire.has_forward room
  have frag : PowerFragment Wire.rel k s M P :=
    ⟨⟨large,sat,nums,real.bottom root' room,sep,enc,un⟩,power⟩
  obtain ⟨basis,cut⟩ := tests k M P bk ((lt_add_one _).le.trans large) sat sep
  have w := of_fragment frag basis
  have num := real.wired_row pos root room sat bd
  obtain ⟨z,hz⟩ := wired_inductive w real root' room sat bd num cut
  exact ⟨M,P,restrict_fragment frag nk,⟨room,bd,regions,agree,num,cut,⟨top,D,size,old⟩,_,_,D,_,root',real⟩,w,w.bst hz⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
