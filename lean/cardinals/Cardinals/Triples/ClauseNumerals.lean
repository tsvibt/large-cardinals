module

public import Cardinals.Triples.ClauseAtoms

/-!
# The arithmetic and predecessor interpretations on numeral names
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

variable {A : Trial V} {F₀ : Page V} {P : V → Prop}
    {R : V → V → Prop} {ar : ℒₒᵣ-relation R}

theorem binary_rel (hr : r = 0 ∨ r = 1) : (ℒₛₑₜ).IsRel (2 : V) r := by
  change V ⊧/![(2 : V),r] (“a b. a = 2 ∧ (b = 0 ∨ b = 1)” : ArithmeticSemisentence 2)
  simpa using hr

theorem Seen.negative_pair (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (hr : (ℒₛₑₜ).IsRel (2 : V) r) (hx : x < s) (hy : y < s) :
    ¬interp P r x y ↔ dispatch (firstSigns A) A.other r 1 F₀.col ⟪zget F₀.names x,zget F₀.names y⟫ := by
  let I := prepend x (prepend y 0)
  have zero : Below s 0 := fun j => (get_le 0 j).trans_lt (zero_le.trans_lt hx)
  have lo : Below s I := (zero.cons hy).cons hx
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) 2 ?[qqBvar 0,qqBvar 1] := by simp
  have fit : fitsAt N (probe r) 2 := ⟨room r hr,by simp [probe,hr]⟩
  obtain ⟨q,ok,read⟩ := Aligned.make D 2 lo run.names
  obtain ⟨fitB,high,_⟩ := limits run fit
  have law := (run.bank.1.2.2.2.2.2.1 _ _ _ _ hr vec).1 fitB F₀.col q
    (run.av.edge.target.truncate high.le) ok.1
  have arg : argsAt 2 ?[qqBvar 0,qqBvar 1] q = ⟪zget F₀.names x,zget F₀.names y⟫ := by
    have h1 : (1 : V) < width D 2 := by
      unfold width
      exact (by norm_num : (1 : V) < 2).trans_le le_add_self
    rw [argsAt,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,bound_position,bound_position,
      read.2 _ (_root_.zero_lt_one.trans h1),read.2 _ h1]
    have one (j I : V) : zget (prepend j I) 1 = zget I 0 := by simpa using tl_addr j I 0
    unfold I
    rw [one,hd_addr,hd_addr]
  rw [arg] at law
  have ans := (seen _ (fit.legal lo)).2.trans (on_tuple fit lo read b F₀.col 1)
  rw [show slot (1 : V) = 12 by simp [slot]] at ans
  exact ans.trans law.2

theorem raw_numerals (hx : A.Number F₀.col i (zget F₀.names x))
    (hy : A.Number F₀.col j (zget F₀.names y)) :
    (rawAtom A F₀ 0 x y ↔ A.rel i j) ∧ (rawAtom A F₀ 1 x y ↔ i < j) := by
  simp only [rawAtom,dispatch,Tuples.side]
  constructor
  · simpa using first_numbers A hx hy
  have low : π₁ (π₂ ⟪zget F₀.names x,zget F₀.names y⟫) = base A.w := by
    rw [pi₂_pair]; exact hy.2.2.1
  have eq := (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h (S := F₀.col) low).1
  have ans : A.other.pos.holds F₀.col ⟪zget F₀.names x,zget F₀.names y⟫ ↔ i < j := by
    exact eq.trans (by simp [Cell.smaller,hx.2.2.1,hx.2.2.2,hy.2.2.2])
  simpa using ans

def Numerals (P : V → Prop) (R : V → V → Prop) (s : V) :=
  ∀ i ≤ s, ∀ j ≤ s, (interp P 0 i j ↔ R i j) ∧ (interp P 1 i j ↔ i < j)

theorem Realized.numerals {H₀ : V → V} {req : ∀ d, RequestsAt N s m d (H₀ d)}
    (real : Realized R ar N D (initial s m H₀ req) P) (room : probesFit N) :
    Numerals P R s := by
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real 0 0 0
  have view : Seen P N (s+1+m+0) D b F₀ := eq
  intro i hi j hj
  have low (u : V) (hu : u ≤ s) : u < s+1+m+0 :=
    (lt_succ_iff_le.mpr hu).trans_le (le_self_add.trans le_self_add)
  have both := raw_numerals (A := M) (F₀ := F₀) (run.seen.2.1 i hi) (run.seen.2.1 j hj)
  rw [run.rel] at both
  exact ⟨(view.read_pair run room (binary_rel (.inl rfl)) (low i hi) (low j hj)).trans both.1,
    (view.read_pair run room (binary_rel (.inr rfl)) (low i hi) (low j hj)).trans both.2⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
