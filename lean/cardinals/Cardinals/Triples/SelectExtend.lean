module

public import Cardinals.Triples.SelectHold
public import Cardinals.Triples.ClauseClosure

/-!
# An intermediate record can be added while keeping all earlier answers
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {P : V → Prop}
variable {A : Trial V} {F₀ : Page V} {C : Condition V m s}

theorem add_range (run : Realizes R N C A D b F₀)
    (hi : i < s) (hj : j < s)
    (pair : Window.Paired A F₀.col a (zget F₀.names j)) (gap : Window.Gap A.w a)
    (old : Window.mixed A ⟪zget F₀.names i,a⟫)
    (bd : qqVerum+(0+1+1) ≤ N) (path : Chain A.t A.h (blocks A.h (k+1)) F₀.col W) :
    ∃ G Y, Realizes R N ((C.more le_rfl (lt_add_one s).le).both (rangeCondition m hi hj)) A D b G ∧
      Chain A.t A.h (blocks A.h k) G.col Y := by
  rw [insert_blocks,insertLength] at path
  obtain ⟨_,chain,_⟩ := path.split_at
    (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  obtain ⟨X,front,rest⟩ := chain.split_add
  obtain ⟨Y,first,next⟩ := rest.split_add
  obtain ⟨Z,second,_⟩ := next.split_add
  obtain ⟨q,r,held,encl,inside'⟩ :=
    Window.install_between A run.bank bd pair gap (run.names i hi).1 old front first second
  obtain ⟨E,J,later,mov⟩ := run.advance front.edge
  obtain ⟨I,keep,last⟩ := append_value J s r
  have names : Names A (s+1) X I := by
    intro u hu
    rcases (lt_succ_iff_le.mp hu).lt_or_eq with lt|rfl
    · rw [keep u lt]; exact later.names u lt
    rw [last]; exact held.2.1
  obtain ⟨B,spare,_⟩ := rest.split_at
    (show blocks A.h k ≤ _ from le_add_self.trans le_add_self)
  refine ⟨⟨X,F₀.codes,E,I⟩,B,⟨later.rel,later.baseCol,later.bank,later.av,later.ledger,
    later.below,names,rename_tail later keep,names i (hi.trans (lt_add_one _)),
    names j (hj.trans (lt_add_one _)),?_⟩,spare⟩
  dsimp only
  rw [keep i hi,keep j hj,mov i hi,mov j hj,last]
  exact ⟨encl,inside',q,held⟩

def fixedCuts (s l : V) := (cutCondition s).more le_rfl
  (show s+1+1+1 ≤ s+1+1+1+l from le_self_add)

theorem Realized.range_open (real : Realized R ar N D (cutCondition s) P)
    (fwd : Forward R) (room : probesFit N) (bd : qqVerum+(0+1+1) ≤ N)
    (hi : i < s+1+1+1+l) (hj : s+1+1 < s+1+1+1+l)
    (old : interp P 0 i (s+1))
    (agree : ∀ z, Tokens.Legal N (s+1+1+1+l) z →
      (P z ↔ Tokens.sat N (s+1+1+1+l) v ⟪z,0⟫)) :
    Open R N (restrict R ar N D (added N v (fixedCuts s l) (lt_add_one _).le
      (rangeCondition 0 hi hj))) := by
  intro floor k
  obtain ⟨M,b,F₀,Y,run,high,path,view⟩ := real l floor k
  have eq : Seen P N (s+1+1+1+l) D b F₀ := view
  have lockV : (lock N 0 (s+1+1+1+l) v).holds M D b F₀ := by
    apply (lock_iff run).mpr
    intro z ok
    exact ⟨fun yes => (view z ok).1.mp ((agree z ok).mpr yes),
      fun no => (view z ok).2.mp (mt (agree z ok).mp no)⟩
  have kept : Realizes R N (restrict R ar N D ((fixedCuts s l).both (lock N 0 (s+1+1+1+l) v)))
      M D b F₀ := ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
        run.seen.1,run.seen.2,lockV⟩
  have hit := (eq.inside run fwd room hi ((lt_add_one _).trans hj)).mp old
  obtain ⟨G,Z,more,tail⟩ := add_range kept hi hj run.seen.2.2.1 run.seen.2.2.2 hit bd path
  exact ⟨M,D,b,G,Z,⟨more.rel,more.baseCol,more.bank,more.av,more.ledger,more.below,more.names,
    more.seen.1.1,more.seen.1.2,more.seen.2⟩,high,tail⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
