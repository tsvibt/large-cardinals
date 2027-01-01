module
public import Replay.Bounded
public import Replay.Coded
public import Replay.Duel

@[expose] public section

/-! Concrete simultaneous closure under the operations used in the transfer.
The size function can be chosen first. No input to any operation mentions
the cut, the outcome of a game there, or a truth set. -/
set_option autoImplicit false
namespace Replay.Product.Family
open Upper Logic
noncomputable section

instance : Nonempty TestMatrix := ⟨.atom .isZero []⟩

def matrixAt : ℕ → TestMatrix := (exists_surjective_nat TestMatrix).choose

/-- Number and table projections can share a slot. Slot 20 names
a variable initial cut K and a numerical parameter A for quantitative bounds. Unused projections
and ill-shaped inputs default to the empty data record. -/
def library (d : ℕ) (N K A : ℕ → ℕ) : Family d where
  size := N
  extra k i xs := match k,xs with
    | 0,[x,y] => {num := x.num + y.num}
    | 1,[x,y] => {num := x.num * y.num}
    | 2,[a,b] => {word := duelWord a.policy b.policy}
    | 3,[] => {num := A i, state := Lower.view (K i) [] [] [], left := i+1}
    | 5,[a,w,t] => {num := policyAddr a.policy w.word t.num}
    | 6,[a] => {word := policyTape a.policy}
    | 7,[x] => {word := Clock.digits (N i) x.num}
    | 8,[w] => {policy := unpackTape w.word}
    | k+9,vs => {num := boundedOp k (vs.map Data.num),
                  table := compileTable d (matrixAt k) (vs.map Data.word)}
    | _,_ => {}

variable (d : ℕ) (N K A : ℕ → ℕ)

theorem library_arithmetic : Arithmetic (library d N K A).enrich := by
  refine ⟨rich _,?_,?_⟩
  · intro x y i
    unfold num
    rw [preserved (k := 0)]
    rfl
  · intro x y i
    unfold num
    rw [preserved (k := 1)]
    rfl

theorem library_tape : TapeClosed (library d N K A).enrich := by
  refine ⟨⟨⟨⟨rich _,?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a w t i
    unfold num
    rw [preserved (k := 5)]
    rfl
  · intro a i
    unfold word
    rw [preserved (k := 6)]
    rfl
  · intro x i
    unfold word
    rw [preserved (k := 7)]
    rfl
  · intro a b i
    unfold word
    rw [preserved (k := 2)]
    rfl
  · intro w i
    unfold pol
    rw [preserved (k := 8)]
    rfl

theorem library_bounded : HasBounded (library d N K A).enrich := by
  intro k xs
  refine ⟨.app (((k+9)+8)+9) xs,fun i => ?_⟩
  unfold num
  rw [preserved]
  change boundedOp k ((xs.map ((library d N K A).enrich.eval i)).map Data.num) = _
  rw [List.map_map]
  rfl

theorem library_tables : HasTables (library d N K A).enrich := by
  intro M xs
  have surj : Function.Surjective matrixAt := (exists_surjective_nat TestMatrix).choose_spec
  obtain ⟨k,rfl⟩ := surj M
  refine ⟨.app (((k+9)+8)+9) xs,fun i => ?_⟩
  unfold tab
  rw [preserved]
  change compileTable d (matrixAt k) ((xs.map ((library d N K A).enrich.eval i)).map Data.word) = _
  rw [List.map_map]
  rfl

end
end Replay.Product.Family
