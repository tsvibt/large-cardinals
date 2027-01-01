module

public import Cardinals.Triples.InnerModel

/-!
# Reading nonstandard numerals inside the smaller structure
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

namespace Profile.Bottom.Interior

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable {P : V → Prop} {G : V → V → V → Prop} {t g : V}
variable (K : Interior P s a d b)

variable {K} (R : K.Interpretation N G)
variable {M : V} {S : V → V → V → Prop} (A : ArithmeticModel M s b P S)

theorem one (hx : Inside P a x) (I : V) :
    NamesFor K.presentation (prepend x I) ![K.presentation.obj x hx] :=
  NamesFor.push (e := ![]) (fun j => Fin.elim0 j) hx

include A K in
theorem usable (hi : i ≤ s) : Inside P a i :=
  ⟨K.region.numbers _ hi,A.usable hi⟩

namespace Interpretation

include R

theorem zero_test (hx : Inside P a x) (bd : numCode (0 : V)+1 ≤ N) (I : V) :
    G (numCode 0) 1 (prepend x I) ↔ Related (interp P 1) x 0 := by
  have eq : numCode (0 : V) = ⌜isEmpty⌝ := numberRec.result_zero _
  rw [eq] at bd ⊢
  have r := R.truth.read_standard isEmpty (K.one hx I) (by simpa using bd)
  rw [Nat.cast_one] at r
  refine r.trans ?_
  change SetTheory.IsEmpty (K.presentation.obj x hx) ↔ _
  rw [← K.presentation.obj_eq (hx := hx) (hy := K.zero_inside)]
  have z : SetTheory.IsEmpty (K.presentation.obj 0 K.zero_inside) :=
    fun u => K.system.is_zero u.val
  constructor
  · exact fun he => (K.extensionality _ _).mpr fun u => iff_of_false (he u) (z u)
  rintro e
  rwa [e]

theorem unroll (hx : Inside P a x) (bd : numCode (n+1)+1 ≤ N) (I : V) :
    G (numCode (n+1)) 1 (prepend x I) ↔
    ∃ y, ∃ hy : Inside P a y, G (numCode n) 1 (prepend y I) ∧
      ∀ z : K.Sets, z ∈ K.presentation.obj x hx ↔
        z = K.presentation.obj y hy ∨ z ∈ K.presentation.obj y hy := by
  rw [numCode_succ,Reflection.wrap] at bd ⊢
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1+1 : V) ⌜increment⌝ := by
    simpa [← one_add_one_eq_two] using Sentence.quote_isSemiformula (V := V) increment
  have h := raiseForm f (show (1 : V) ≤ 1+1 from le_self_add)
  have b : qqAnd (numCode n) ⌜increment⌝+(1+1) ≤ N := bindBudget bd (by simp)
  rw [R.truth.exs _ _ _ bd (IsSemiformula.and.mpr ⟨h,g⟩)]
  refine exists_congr fun y => ?_
  rw [R.truth.conj _ _ _ _ b h g,← padding R.truth f le_self_add
    (subBudget b (by simp)) (drop_second x y I)]
  have step (hy : Inside P a y) :
      G ⌜increment⌝ (1+1) (prepend y (prepend x I)) ↔
      ∀ z : K.Sets, z ∈ K.presentation.obj x hx ↔
        z = K.presentation.obj y hy ∨ z ∈ K.presentation.obj y hy := by
    have e : ((2 : ℕ) : V) = 1+1 := by norm_num
    have r := R.truth.read_standard increment ((K.one hx I).push hy)
      (by rw [e]; exact subBudget b (by simp))
    rw [e] at r
    exact r.trans (by simp [increment,isSucc]; rfl)
  exact ⟨fun ⟨hy,v,t⟩ => ⟨hy,v,(step hy).mp t⟩,fun ⟨hy,v,t⟩ => ⟨hy,v,(step hy).mpr t⟩⟩

include A

theorem denotes (small : n ≤ s) (bd : numCode n+1 ≤ N) (hx : Inside P a x) (I : V) :
    G (numCode n) 1 (prepend x I) ↔ Related (interp P 1) x n := by
  let Q := fun i : V => i ≤ s → numCode i+1 ≤ N → ∀ u, Inside P a u →
    (G (numCode i) 1 (prepend u I) ↔ Related (interp P 1) u i)
  have defQ : ℒₒᵣ-predicate Q := by
    have := R.truth.defined
    have := R.domain
    have := related_def A.model.arithmetic
    have : ℒₒᵣ-function₁[V] numCode := FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
    unfold Q
    definability
  refine Descent.induction defQ (fun _ h _ g => R.zero_test g h I) ?_ n small bd x hx
  intro i ih si bi u hu
  have hi := (lt_add_one i).le.trans si
  have b : numCode i+1 ≤ N := subBudget bi (by
    rw [numCode_succ,Reflection.wrap]
    exact lt_trans (show numCode i < qqAnd (numCode i) ⌜increment⌝ by simp) (by simp))
  have step (z : K.Sets) :
      z ∈ K.presentation.obj (i+1) (K.usable A si) ↔
        z = K.presentation.obj i (K.usable A hi) ∨ z ∈ K.presentation.obj i (K.usable A hi) := by
    obtain ⟨j,hj,rfl⟩ := K.presentation.onto z
    rw [K.presentation.obj_mem,K.presentation.obj_eq,K.presentation.obj_mem,
      K.system.successor (A.consecutive si)]
  rw [R.unroll hu bi,← K.presentation.obj_eq (hx := hu) (hy := K.usable A si)]
  constructor
  · rintro ⟨y,hy,dy,eq⟩
    have same := K.presentation.obj_eq (hx := hy) (hy := K.usable A hi) |>.mpr ((ih hi b y hy).mp dy)
    rw [same] at eq
    exact (K.extensionality _ _).mpr fun z => (eq z).trans (step z).symm
  intro eq
  refine ⟨i,K.usable A hi,(ih hi b i (K.usable A hi)).mpr (K.system.world.refl _),?_⟩
  rw [eq]
  exact step

end Interpretation

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
