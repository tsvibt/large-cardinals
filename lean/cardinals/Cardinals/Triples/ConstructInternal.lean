module

public import Cardinals.Triples.ConstructProof

/-!
# The residual unary selection problem for the diagonal lower bound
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

def listedFormula : SetTheorySemisentence 1 :=
  let A := OrdinalRun.atDef Construct.enumeration
  f“x. ∃ i, !A i x”

theorem class_eq (α : Type) [SetStructure α] [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    guardClass (α := α) listedFormula = Construct.Member Construct.operations := by
  funext x
  change (α ⊧/![x] listedFormula) = (∃ i : α, OrdinalRun.At Construct.enumeration i x)
  simp [listedFormula]

theorem covering (α : Type) [SetStructure α] [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    Covering (Construct.Member (V := α) Construct.operations) := by
  intro Y
  obtain ⟨f,_,_,listed,cov⟩ := Construct.cover Construct.operations Y
  exact ⟨_,listed,cov⟩

variable {P : V → Prop} {G H S : V → V → V → Prop} {K : Interior P s a d b}

local notation "C" => Construct.Member (V := K.Sets) Construct.operations

theorem compiled [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : K.Interpretation B G)
    (tab : (ops (⌜listedFormula⌝ : V)).Built N (N+1) T)
    (big : T+N ≤ B) (bd : (⌜listedFormula⌝ : V)+1 ≤ B) (cost : outputRoom listedFormula T B) :
    (ℒₒᵣ-predicate (domain K.presentation C)) ∧
    Truth N (interp P 1) (translated T G) (domain K.presentation C) ∧
    (ListedSets K.presentation C (translated T G) N →
      Schemes (interp P 1) (domain K.presentation C) (translated T G) N) := by
  have club := Construct.inner_class K.Sets
  have cov := covering K.Sets
  rw [← class_eq K.Sets] at club cov ⊢
  exact ⟨guard_def K.presentation listedFormula R.truth R.domain bd,
    truth K.presentation listedFormula tab R.truth big,schemes R club cov tab big cost⟩

theorem allowed_zero [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
    (A : ArithmeticModel M s b P S) :
    Matrix.Allowed (domain K.presentation C) 0 := by
  have club := Construct.inner_class K.Sets
  have := Construct.inner_zfc K.Sets
  intro i
  rw [zget_far zero_le]
  refine ⟨K.zero_inside,?_⟩
  have mem : K.presentation.obj 0 K.zero_inside ∈ (ω : K.Sets) :=
    (K.numeric _).mp (A.value_mem zero_le)
  rw [← club.val_omega] at mem
  exact club.down (ω : Construct.Inner K.Sets).property mem

/-- Choose the formula table before constructing the model. It works
simultaneously for every proof through D and every reserved input through s
whose application fits in the requested bound. The parent budget may
be enlarged as a function of the bound and the compiled table, before
any of the structures are chosen. -/
theorem internal_model (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (D s L : V)
    (reserve : V → V → V) :
    ∃ N ≥ L, ∃ B ≥ N, ∃ T, reserve N T ≤ B ∧ (ops (⌜listedFormula⌝ : V)).Built N (N+1) T ∧
    T+N ≤ B ∧ outputRoom listedFormula T B ∧
    ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop, ∃ K : Interior P s (s+1) (s+1+1) b,
    ∃ _ : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙, K.Interpretation B G ∧
    (K.Sets↓[ℒₛₑₜ] ⊧ Construct.premise) ∧
    (Construct.Inner K.Sets)↓[ℒₛₑₜ] ⊧* diagonalTheory ∧
    (ℒₒᵣ-predicate (domain K.presentation (Construct.Member Construct.operations))) ∧
    Truth N (interp P 1) (translated T G) (domain K.presentation (Construct.Member Construct.operations)) ∧
    Matrix.Allowed (domain K.presentation (Construct.Member Construct.operations)) 0 ∧
    (ListedSets K.presentation (Construct.Member Construct.operations) (translated T G) N →
      ∀ l ≤ D, ∀ p, Proof diagonalTheory l p → translated T G p 0 0) ∧
    (∀ n ≤ s, application assertion n ≤ N →
        translated T G (application assertion n) 0 0 → Reflection.Holds syntaxTests.partialTrue n) := by
  obtain ⟨j,sound⟩ := proof_budget D
  let N := j+L
  obtain ⟨T,tab⟩ := (ops (⌜listedFormula⌝ : V)).table N
  obtain ⟨m,cost⟩ := output_bound listedFormula T
  let B := T+N+m+reserve N T+((⌜listedFormula⌝ : V)+1)
  have big : T+N ≤ B := le_self_add.trans (le_self_add.trans le_self_add)
  have nb : N ≤ B := le_add_self.trans big
  have extra : outputRoom listedFormula T B :=
    fun u hu => (cost u hu).trans (le_add_self.trans (le_self_add.trans le_self_add))
  obtain ⟨M,_,b,P,S,G,A,K,R,zf,wide,z,w,t,pair⟩ := ambient_model f large B s
  have same : (K.Sets↓[ℒₛₑₜ] ⊧ Construct.premise) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ Construct.premise) := by
    simpa [Matrix.empty_eq] using pair.pair.elementary Construct.premise ![]
  have prem := same.mpr (SequenceReflection.consequence Construct.uniform_enumeration
    K.Sets K.Wide K.system.world.Sets K.into (fun v => v.val) w t pair)
  have model := diagonal_interpreted K.Sets prem
  obtain ⟨dd,sat,sch⟩ := compiled R tab big le_add_self extra
  refine ⟨N,le_add_self,B,nb,T,le_add_self.trans le_self_add,tab,big,extra,b,P,G,K,zf,R,prem,model,dd,sat,allowed_zero (K := K) A,?_⟩
  have ok := allowed_zero (K := K) A
  have := Construct.inner_zfc K.Sets
  exact ⟨fun listed l hl p pr => sound N le_self_add model (restrict K.presentation _)
    sat dd (sch listed) l hl p pr 0 ok,
    fun n hn bd => readback A R (Construct.inner_class K.Sets) dd sat hn nb (by rwa [add_zero])⟩

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix Profile.Bottom Profile.Bottom.Restriction

noncomputable def diagonalReflection := sentence syntaxTests (proofTest diagonalTheory)

theorem diagonalReflection_iff :
    (ℕ↓[ℒₒᵣ] ⊧ diagonalReflection) ↔ ArithmeticReflection diagonalTheory :=
  reflection_iff (fun _ h => Or.inr (Or.inl (Or.inl h)))

/-- Only the unary selection step remains. Choose a sufficient parent
budget for each table before selecting the structures. -/
def EnumerationClosure : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∃ reserve : V → V → V,
    ∀ (N B T s b : V)
    (P : V → Prop) (G : V → V → V → Prop) (K : Interior P s (s+1) (s+1+1) b)
    [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    reserve N T ≤ B → (ops (⌜listedFormula⌝ : V)).Built N (N+1) T → T+N ≤ B → outputRoom listedFormula T B →
    K.Interpretation B G → K.Sets↓[ℒₛₑₜ] ⊧ Construct.premise →
    (ℒₒᵣ-predicate (domain K.presentation (Construct.Member Construct.operations))) →
    Truth N (interp P 1) (translated T G) (domain K.presentation (Construct.Member Construct.operations)) →
    ListedSets K.presentation (Construct.Member Construct.operations) (translated T G) N

theorem diagonal_of_enumerationClosure (closure : EnumerationClosure) :
    𝗣𝗔 ⊢ F 🡒 diagonalReflection := by
  apply Unbounded.complete
  intro V _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,h⟩
  obtain ⟨D,pr⟩ := (proofTest_iff diagonalTheory n).mp h
  obtain ⟨reserve,close⟩ := closure V
  obtain ⟨N,bd,B,_,T,rb,tab,big,cost,b,P,G,K,_,R,prem,_,dd,sat,_,sound,read⟩ :=
    internal_model f large D n (application assertion n) reserve
  have listed := close N B T n b P G K rb tab big cost R prem dd sat
  exact read n le_rfl bd (sound listed D le_rfl _ pr)

end Cardinals.Triples
