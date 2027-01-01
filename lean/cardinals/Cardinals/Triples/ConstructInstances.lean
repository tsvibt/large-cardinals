module

public import Cardinals.Triples.ConstructReadback

/-!
# Ambient sets for both internal schemes, before class membership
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

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable {G H : V → V → V → Prop} {C : α → Prop}

variable {P : V → Prop} {K : Interior P s a d b} {φ : SetTheorySemisentence 1}
variable {t : V}

/-- The graph must reject outputs outside the class, even though the
input has already been chosen in a listed set. -/
def outputGuard (φ : SetTheorySemisentence 1) : SetTheorySemisentence 2 :=
  f“x y. !φ y”

def outputRoom (φ : SetTheorySemisentence 1) (T B : V) :=
  ∀ u ≤ T, qqAnd ⌜outputGuard φ⌝ u + 2 ≤ B

theorem output_bound (φ : SetTheorySemisentence 1) (T : V) :
    ∃ B, outputRoom φ T B := by
  have ar : ℒₒᵣ-relation[V] (fun u b => b = qqAnd ⌜outputGuard φ⌝ u + 2) := by
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    definability
  obtain ⟨k,bound⟩ := bounded_image ar (T+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k,fun u hu => ?_⟩
  obtain ⟨_,h,rfl⟩ := bound u (lt_succ_iff_le.mpr hu)
  exact h.le

/-- Exactness is tested on *all* ambient names, including those outside
the class. Thus any two witnesses denote the same ambient set. -/
def Exact (W : Matrix.Presentation E L α) (Y : α) (R : V → Prop) :=
  ∀ y, ∀ hy : L y, W.obj y hy ∈ Y ↔ R y

def cut (E : V → V → Prop) (H : V → V → V → Prop) (t I X y : V) :=
  Member E y X ∧ H t 1 (prepend y I)

def image (E : V → V → Prop) (H : V → V → V → Prop) (J : V → Prop) (t I X y : V) :=
  J y ∧ Output E H t I X y J

theorem cut_set (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 1 t)
    (bd : t+1 ≤ B) (hx : Inside P a X) (I : V) :
    ∃ Y, Exact K.presentation Y (cut (interp P 1) G t I X) := by
  obtain ⟨Y,hY⟩ := R.separate t sf bd I (K.presentation.obj X hx)
  refine ⟨Y,fun y hy => ?_⟩
  rw [hY,K.presentation.obj_mem,K.unary_obj R.truth sf bd]
  rfl

theorem guarded_graph (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (bd : qqAnd ⌜outputGuard φ⌝ t + 2 ≤ B) (hx : Inside P a x) (hy : Inside P a y) (I : V) :
    K.binary G (qqAnd ⌜outputGuard φ⌝ t) I (K.presentation.obj x hx) (K.presentation.obj y hy) ↔
      domain K.presentation (guardClass φ) y ∧ Graph G t I x y := by
  have g : IsSemiformula ℒₛₑₜ (2 : V) ⌜outputGuard φ⌝ := by
    simpa using Sentence.quote_isSemiformula (V := V) (outputGuard φ)
  have h := R.truth.read_standard (outputGuard φ) ((K.one hy I).push hx)
    (by norm_num; exact subBudget bd (by simp))
  have e : ((2 : ℕ) : V) = 2 := by norm_num
  rw [e] at h
  rw [K.binary_obj R.truth (IsSemiformula.and.mpr ⟨g,sf⟩) bd,Graph,
    R.truth.conj _ _ _ _ bd g sf,h]
  apply and_congr_left
  intro _
  have test : (K.Sets ⊧/![K.presentation.obj x hx,K.presentation.obj y hy] (outputGuard φ)) ↔
      guardClass φ (K.presentation.obj y hy) := by simp [outputGuard,guardClass]
  exact test.trans ⟨fun p => ⟨hy,p⟩,fun p => p.choose_spec⟩

theorem image_set (R : K.Interpretation B G) (c : Construct.InnerClub (guardClass (α := K.Sets) φ))
    (sf : IsSemiformula ℒₛₑₜ 2 t) (bd : qqAnd ⌜outputGuard φ⌝ t + 2 ≤ B)
    (ok : Matrix.Allowed (domain K.presentation (guardClass φ)) I)
    (fn : IsFunction (interp P 1) G t I (domain K.presentation (guardClass φ)))
    (hx : domain K.presentation (guardClass φ) X) :
    ∃ Y, Exact K.presentation Y
      (image (interp P 1) G (domain K.presentation (guardClass φ)) t I X) := by
  have g : IsSemiformula ℒₛₑₜ (2 : V) ⌜outputGuard φ⌝ := by
    simpa using Sentence.quote_isSemiformula (V := V) (outputGuard φ)
  let U := K.presentation.obj X hx.choose
  have sub {x : V} {h : Inside P a x} (m : K.presentation.obj x h ∈ U) :
      domain K.presentation (guardClass φ) x := ⟨h,c.down hx.choose_spec m⟩
  have total (u : K.Sets) (m : u ∈ U) : ∃! v, K.binary G (qqAnd ⌜outputGuard φ⌝ t) I u v := by
    obtain ⟨x,h,rfl⟩ := K.presentation.onto u
    obtain ⟨y,hy,hit,uniq⟩ := fn x (sub m)
    refine ⟨K.presentation.obj y hy.choose,(guarded_graph R sf bd h hy.choose I).mpr ⟨hy,hit⟩,?_⟩
    intro z yes
    obtain ⟨j,hj,rfl⟩ := K.presentation.onto z
    obtain ⟨a,b⟩ := (guarded_graph R sf bd h hj I).mp yes
    exact K.presentation.obj_eq.mpr (uniq j a b)
  obtain ⟨Y,mem⟩ := R.replace _ (IsSemiformula.and.mpr ⟨g,sf⟩) bd I
    (fun i => (ok i).choose) U total
  refine ⟨Y,fun y hy => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨u,m,h⟩
    obtain ⟨x,hx,rfl⟩ := K.presentation.onto u
    obtain ⟨j,v⟩ := (guarded_graph R sf bd hx hy I).mp h
    exact ⟨j,x,sub m,K.presentation.obj_mem.mp m,v⟩
  rintro ⟨j,x,gx,m,h⟩
  exact ⟨K.presentation.obj x gx.choose,K.presentation.obj_mem.mpr m,
    (guarded_graph R sf bd gx.choose hy I).mpr ⟨j,h⟩⟩

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
