module

public import Cardinals.Triples.ConstructPackedTruth
public import Cardinals.Triples.ConstructCollect

/-!
# Unary enumeration closure and uniform diagonal reflection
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

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace Stack
variable {P : V → Prop} {G : V → V → V → Prop}
variable {K : Interior P s a d b} {t A : V}

def Ready (N T B : V) :=
  Room B ∧ ∀ n ≤ N, ∀ t ≤ T, ∃ w, Pack.Plan n t w ∧ w+(n+1+1) ≤ B ∧
    LeastIndex.cost (zget w n) ≤ B ∧ LeastIndex.cost (Matrix.deny (zget w n)) ≤ B

theorem budget (N T : V) : ∃ k, ∀ B ≥ k, Ready N T B := by
  obtain ⟨D,plans⟩ := Pack.plan_bound N T
  have ar : ℒₒᵣ-relation[V] (fun u b =>
      b = LeastIndex.cost u + LeastIndex.cost (Matrix.deny u)) := by
    have := LeastIndex.cost_def (V := V)
    definability
  obtain ⟨q,bound⟩ := bounded_image ar (D+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨((⌜pairTest⌝ : V)+3)+((⌜edgeTest⌝ : V)+3)+(D+(N+1+1))+q,fun B big => ?_⟩
  have m := le_self_add.trans big
  have r := le_self_add.trans m
  refine ⟨⟨le_self_add.trans r,le_add_self.trans r⟩,fun n hn t ht => ?_⟩
  obtain ⟨w,hw,plan⟩ := plans n hn t ht
  obtain ⟨_,h,rfl⟩ := bound (zget w n) (lt_succ_iff_le.mpr ((get_le w n).trans hw))
  have e := h.le.trans (le_add_self.trans big)
  exact ⟨w,plan,(add_le_add hw (add_le_add (add_le_add hn le_rfl) le_rfl)).trans
    (le_add_self.trans m),le_self_add.trans e,le_add_self.trans e⟩

variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "C" => Construct.Member (V := K.Sets) Construct.operations
local notation "J" => domain K.presentation C

theorem from_binary (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (size : LeastIndex.cost t ≤ B) (ok : Matrix.Allowed J I) (X : K.Sets)
    (S : V → Prop)
    (read : ∀ A p, Row K.presentation n I A p → ∀ y,
      G t 2 (prepend (zget p 0) (prepend y I)) ↔ S (prepend y A)) :
    Bound K.presentation n I X S := by
  obtain ⟨Z,hZ,hit⟩ := LeastIndex.collect R sf size (I := I) (fun i => (ok i).choose) X
  have bd : t+2 ≤ B := le_self_add.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans size))))
  refine ⟨Z,hZ,?_⟩
  rintro A p h hx ⟨y,hy,r⟩
  have test (z : V) (hz : Inside P a z) :
      K.binary G t I h.input (K.presentation.obj _ hz) ↔ S (prepend z A) :=
    (K.binary_obj R.truth sf bd I (h.path 0) hz).trans (read A p h z)
  obtain ⟨v,m,e⟩ := hit h.input hx ⟨_,hy.choose_spec,(test y hy.choose).mpr r⟩
  obtain ⟨v,hv,rfl⟩ := K.presentation.onto v
  exact ⟨v,⟨hv,Construct.down (Construct.adequate K.Sets).toClosedList hZ m⟩,m,(test v hv).mp e⟩

theorem witnesses (R : K.Interpretation B G) (ready : Ready N T B)
    (tab : (ops (⌜listedFormula⌝ : V)).Built N (N+1) T) (big : T+N ≤ B)
    (dj : ℒₒᵣ-predicate J) :
    Witnesses K.presentation N (translated T G) := by
  intro n t sf bd I ok X _
  let u := Matrix.lookup T t (n+1)
  have f : IsSemiformula ℒₛₑₜ (n+1) u :=
    tab.preserves (atom_form _) (fun _ =>
      raiseForm (show IsSemiformula ℒₛₑₜ (1 : V) ⌜listedFormula⌝ by simp) le_add_self) sf bd
  obtain ⟨w,plan,size,l,r⟩ := ready.2 n (le_self_add.trans (le_add_self.trans bd))
    u ((get_le (zget T t) _).trans (get_le T t))
  obtain ⟨g,read⟩ := Pack.read R.truth ready.1 R.domain dj K.arithmetic K.system.world
    plan f ((bound_lookup T bd).trans big) size I
  refine ⟨from_binary R g l ok X _ read,
    from_binary R (equiv_form g (by simp)) r ok X _ ?_⟩
  intro A p h y
  have cost : Matrix.deny (zget w n)+2 ≤ B := le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans (le_self_add.trans r))))
  exact (denied R.truth g cost _).2.trans (not_congr (read A p h y))

end Stack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix Profile.Bottom Profile.Bottom.Restriction

theorem enumerationClosure : EnumerationClosure := by
  intro V _ _
  refine ⟨fun N T => (Stack.budget N T).choose,?_⟩
  intro N B T s b P G K _ rb tab big _ R _ dj sat
  have ready := (Stack.budget N T).choose_spec B rb
  exact Stack.cuts R.truth ready.1 R.domain dj K.arithmetic sat
    (Stack.witnesses R ready tab big dj)

theorem f_implies_diagonalReflection : 𝗣𝗔 ⊢ F 🡒 diagonalReflection :=
  diagonal_of_enumerationClosure enumerationClosure

end Cardinals.Triples
