module

public import Cardinals.Triples.ArithModel

/-!
# Choose sufficient height before obtaining the trial from F
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

/-- The construction of Tuples.compile_domains with the quantifiers on the
world and base moved inside the height bound. Only N enters the schedule. -/
theorem before_trial (N : V) (small : r ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h →
      ∀ {w B H : V} (t : Valid false (graph w) (unit w) (carrier w)) (L : Slots t (point t B H)) (le : r ≤ h)
      (E : RankTest L r) (F G : Signs (L.prod L) (1+1)),
      Column t H B → (point t B H).val = base w → Bounded L →
      Safe (twoQualified E le) F (0+1) → Safe (twoQualified E le) G (0+1) →
      Compiled E le F G N := by
  obtain ⟨bound,build⟩ := supply N
  refine ⟨bound,fun h high w B H t L le E F G start hb bd f g => ?_⟩
  obtain ⟨D,size⟩ := enough N
  obtain ⟨d,one⟩ := bd.frame hb
  obtain ⟨T,fr⟩ := frames bd hb (width D N)
  have framesAt : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n) := by
    intro n hn
    apply fr
    unfold width
    rw [add_comm (D+1),add_comm (D+1)]
    exact add_le_add_left hn _
  let provider := fields E (answers F G) D h T d
  have dg : ℒₒᵣ-function₁ provider := fields_def E (answers_def F G) D h T d
  obtain ⟨b,packed⟩ := build h high (share provider) (share_def dg)
  have hw : world (compile b) = w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world E _ _ _ _ _)
  exact ⟨D,b,size,packed.1,packed.2.1,hw,packed.2.2.1,literals size f g framesAt packed hw,fun c n fit sf =>
    verify_trial small size start hb f g framesAt one packed hw packed.2.1 fit sf⟩


namespace Trial
variable (D : Trial V)

abbrev other := Cell.predecessor D.t 5 D.B D.H D.hb (plain V) D.h

def Bank (N m b : V) :=
  Enough m N ∧ limit b = N ∧ Syntax.height b = D.h ∧ world (compile b) = D.w ∧ Room b ∧
    LiteralLaw D.signs D.other m b ∧
    ∀ c n, c+n ≤ N → IsSemiformula ℒₛₑₜ n c → Verified D.E D.high m b c n

end Trial

theorem with_program (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N n : V) :
    ∃ (D : Trial V) (T a m b : V), D.rel = R ∧ D.Realized T a ∧
      (∀ j ≤ n, ∃ u, D.Number T j u) ∧ D.Bank N m b := by
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  obtain ⟨bound,go⟩ := before_trial N six
  have high : (5+1 : V) ≤ bound+1+(5+1) := by rw [add_comm (bound+1)]; exact le_self_add
  obtain ⟨D,T,a,eq,eqH,eqh,full,nums⟩ := in_model model R ar _ n high
  have above : bound < D.h := by rw [eqh]; exact (lt_add_one bound).trans_le le_self_add
  have tall : (1+1 : V) < D.h := D.two_lt
  have start : Column D.t D.H D.B := by
    have same : D.H = D.h := eqH.trans eqh.symm
    rw [same]
    exact full.1.edge.source
  have ld := bounded_labels (Ground.pool D.t D.H D.B
    (Cell.policy D.t 5 D.B D.H D.hb (plain V) D.h)) D.t D.hb
  have f := Cell.arithmetic_safe D.t 5 D.B D.H D.hb (plain V) D.h D.rel D.ar D.high tall
  have g := Cell.predecessor_safe D.t 5 D.B D.H D.hb (plain V) D.h start D.high tall
  obtain ⟨m,b,ok⟩ := go _ above D.t D.L D.high D.E D.signs D.other start D.hb ld f g
  exact ⟨D,T,a,m,b,eq,full,nums,ok⟩

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
