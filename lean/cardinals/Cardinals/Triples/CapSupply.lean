module

public import Cardinals.Triples.CapRegion

/-!
# One pair of strict regions for every formula through the requested bound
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
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

/-- No assumption about compatibility or future length remains in this
statement. Both regions live at the same column of the same table. -/
structure ComparisonAt (N D b T a d : V) : Prop where
  bank : Ordered A N D b
  small : usable A T a
  large : usable A T d
  strict : mixed A ⟪a,d⟫ ∧ ¬mixed A ⟪a,a⟫
  includes : ∀ u, usable A T u → mixed A ⟪u,a⟫ → mixed A ⟪u,d⟫
  bottom : ∀ u, usable A T u → π₁ u = base A.w → mixed A ⟪u,a⟫
  down : ∀ u v, usable A T u → usable A T v → A.other.pos.holds T ⟪u,v⟫ →
    (mixed A ⟪v,a⟫ → mixed A ⟪u,a⟫) ∧ (mixed A ⟪v,d⟫ → mixed A ⟪u,d⟫)
  signs : ∀ c n u, c+(n+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1) c →
    Small A T a D n u → Compatible b c n T u a d

theorem supply_pair (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N l k : V) :
    ∃ (A : Trial V), ∃ D b T W a d, A.rel = R ∧ ComparisonAt A N D b T a d ∧
      Available A.t A.H A.h A.B T ∧ Chain A.t A.h l T W ∧
      ∀ m ≤ k, ∃ u, A.Number T m u ∧ mixed A ⟪u,a⟫ ∧ mixed A ⟪u,d⟫ := by
  obtain ⟨M,D,b,S,O,U,T,Z,p,f,eq,_,bank,L,seen⟩ := in_model model R ar N 0 k (fun h => h+l)
  let a := M.L.extend (point M.t O 0) (point M.t T 0) p
  let d := M.L.push f (point M.t O 0) (point M.t T 0) p
  obtain ⟨W,path,_⟩ := L.tail.split_at (k := l) le_add_self
  have av := L.av.next (L.first.trans L.start)
  have smaller := L.small
  have larger := L.large
  have includeAD {u : V} := nested (u := u) M L.first smaller larger
  have bot {u : V} := below_base (u := u) M L.av smaller
  refine ⟨M,D,b,T,W,a,d,eq,⟨bank,smaller.1,larger.1,
    ⟨middle M L.first smaller larger,irreflexive M smaller⟩,
    fun _ h => includeAD h.1,fun _ h => bot h.1,?_,?_⟩,av,path,?_⟩
  · intro u v hu hv mem
    exact ⟨closed M smaller hu.1 hv.1 mem,closed M larger hu.1 hv.1 mem⟩
  · intro c n u bd sf old
    have fit : Fit b c (n+1) := bd.trans bank.1.2.1.ge
    have cost := ((bank.1.2.2.2.2.1 c fit.code).1).trans_eq bank.1.2.2.1
    exact compare M bank L old bd sf ((lt_iff_succ_le.mp cost).trans le_self_add)
  intro m mk
  have past := Present.mono (y := point M.t S 0) (y' := point M.t T 0) seen
    (M.t.table.le_of_lt ((L.first.trans L.start).sep zero_le zero_le))
  obtain ⟨u,hu⟩ := M.number (T := T) past mk
  have hit := bot hu.1 hu.2.2.1
  exact ⟨u,hu,hit,includeAD hu.1 hit⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
