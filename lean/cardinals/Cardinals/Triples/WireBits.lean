module

public import Cardinals.Triples.WireGuard

/-!
# Both literal tests for a successor witness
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

variable {A : Trial V} {F₀ : Page V} {P : V → Prop} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] Wire.rel}

def hopBody (u v : V) := qqAnd (qqRel 2 0 u) (qqRel 2 1 v)

theorem hop_form (hu : IsSemitermVec ℒₛₑₜ (2 : V) n u) (hv : IsSemitermVec ℒₛₑₜ (2 : V) n v) :
    IsSemiformula ℒₛₑₜ n (hopBody u v) :=
  IsSemiformula.and.mpr ⟨IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),hu⟩,
    IsSemiformula.rel.mpr ⟨binary_rel (.inr rfl),hv⟩⟩

theorem Compositional.hop_iff (sat : Compositional N P) (bd : hopBody u v+n ≤ N)
    (hu : IsSemitermVec ℒₛₑₜ (2 : V) n u) (hv : IsSemitermVec ℒₛₑₜ (2 : V) n v) (I : V) :
    P ⟪hopBody u v,n,I⟫ ↔
    interp P 0 (addrVal n I u.[0]) (addrVal n I u.[1]) ∧
    interp P 1 (addrVal n I v.[0]) (addrVal n I v.[1]) := by
  have op : BinaryOp 0 (hopBody u v) (qqRel 2 0 u) (qqRel 2 1 v) := .inl ⟨rfl,rfl⟩
  exact (sat.booleans.conj _ _ _ _ bd (IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),hu⟩)
    (IsSemiformula.rel.mpr ⟨binary_rel (.inr rfl),hv⟩)).trans
      (and_congr (sat.atoms.rel _ _ _ _ _ (binary_rel (.inl rfl)) hu (subBudget bd op.lt.1))
        (sat.atoms.rel _ _ _ _ _ (binary_rel (.inr rfl)) hv (subBudget bd op.lt.2)))

theorem hop_hit (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (fit : fitsAt N (hopBody u v) n)
    (hu : IsSemitermVec ℒₛₑₜ (2 : V) n u) (hv : IsSemitermVec ℒₛₑₜ (2 : V) n v)
    (ok : Accepts A.L (width D n) (point A.t F₀.col 0) q)
    (old : A.Number F₀.col k x) (new : A.Number F₀.col (k+1) y)
    (e : argsAt n u q = ⟪y,x⟫) (f : argsAt n v q = ⟪x,y⟫) :
    bitAt b (slot 0) ⟪hopBody u v,n,F₀.col,q⟫ := by
  have op : BinaryOp 0 (hopBody u v) (qqRel 2 0 u) (qqRel 2 1 v) := .inl ⟨rfl,rfl⟩
  have a := IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),hu⟩
  have c := IsSemiformula.rel.mpr ⟨binary_rel (.inr rfl),hv⟩
  apply conj_hit run fit a c ok
  · obtain ⟨fitB,high,_⟩ := limits run (fit.child op.lt.1 a)
    have law := (run.bank.1.2.2.2.2.2.1 _ _ _ _ (binary_rel (.inl rfl)) hu).1 fitB
      F₀.col q (run.av.edge.target.truncate high.le) ok
    rw [e] at law
    rw [show slot (0 : V) = 11 by simp [slot]]
    apply law.1.mpr
    have yes := (first_numbers A new old).mpr (by rw [run.rel]; exact .inl rfl)
    simpa [dispatch,Tuples.side] using yes
  obtain ⟨fitB,high,_⟩ := limits run (fit.child op.lt.2 c)
  have law := (run.bank.1.2.2.2.2.2.1 _ _ _ _ (binary_rel (.inr rfl)) hv).1 fitB
    F₀.col q (run.av.edge.target.truncate high.le) ok
  rw [f] at law
  rw [show slot (0 : V) = 11 by simp [slot]]
  apply law.1.mpr
  have low : π₁ (π₂ ⟪x,y⟫) = base A.w := by rw [pi₂_pair]; exact new.2.2.1
  have yes : A.other.pos.holds F₀.col ⟪x,y⟫ := by
    apply (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h (S := F₀.col) low).1.mpr
    simp [Cell.smaller,old.2.2.1,old.2.2.2,new.2.2.2]
  simpa [dispatch,Tuples.side] using yes

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
