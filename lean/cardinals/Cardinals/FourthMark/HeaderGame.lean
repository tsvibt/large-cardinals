module

public import Cardinals.FourthMark.Header

/-! Conditional reduction to a game on finite prefix tests. No ultrafilter or families
occur in the game hypothesis. A header succeeds if it admits a growing branch. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark

structure PrefixTests where
  test : ℕ → Path → Trace → Prop
  local_test : ∀ h x y T V, (∀ l ≤ h, x l = y l ∧ T l = V l) → test h x T → test h y V

namespace PrefixTests
variable (C : PrefixTests)

def Branch (x : Path) (T : Trace) :=
  (∀ h, C.test h x T) ∧ (∀ i j, i ≤ j → through (T j) i = T i) ∧ T 0 = ∅

def Appears (k : ℕ) (x : Path) (H : Finset ℕ) (j : ℕ) :=
  H ∈ columns k j ∧ H.card = 4 ∧ Mark 4 H j ∧
  ∃ T, C.Branch x T ∧ Grows T ∧ T j = H

/-- The greatest characteristic string on four marks has the earliest increasing
tuple. A loses if no header succeeds. -/
def EvenFirst (k : ℕ) (x : Path) :=
  ∃ H j, C.Appears k x H j ∧ j % 2 = 0 ∧
    ∀ R i, C.Appears k x R i → LexLE R H

def Determined (k : ℕ) :=
  (∃ σ : Plan false, ∀ u, C.EvenFirst k (σ.outcome u)) ∨
  (∃ σ : Plan true, ∀ u, ¬ C.EvenFirst k (σ.outcome u))

end PrefixTests

namespace Arena
variable {k : ℕ} (A : Arena k)

def reference : Series k false :=
  A.series ⟨fun _ _ => false,fun _ _ _ _ => rfl⟩

def tests : PrefixTests where
  test h x T := ∀ᶠ i in U, ∃ q, A.reference.Near x T i h q
  local_test h x y T V eq e := by
    apply Filter.Eventually.mono e
    rintro i ⟨q,src,near⟩
    exact ⟨q,src,fun l le => ⟨(near l le).1.trans (eq l le).1,
      (near l le).2.trans (eq l le).2⟩⟩

theorem branch_iff {x : Path} {T : Trace} : A.tests.Branch x T ↔ A.reference.Fiber x T :=
  ⟨fun e => e.1, fun mem => ⟨mem,fun _ _ le => mem.coherent le,mem.zero⟩⟩

theorem appears {x : Path} {T : Trace} {j : ℕ} (mem : A.reference.Fiber x T) (g : Grows T)
    (m : Mark 4 (T j) j) : A.tests.Appears k x (T j) j :=
  ⟨(mem.header m).2,(mem.header m).1,m,T,A.branch_iff.mpr mem,g,rfl⟩

theorem payoff_iff (x : Path) : A.payoff x ↔ A.tests.EvenFirst k x := by
  change (∃ V, A.reference.Selected x V) ↔ _
  constructor
  · rintro ⟨V,mem,g,⟨l,j,m,even⟩,dom⟩
    have mark := mem.lower_mark m
    refine ⟨_,j,A.appears mem g mark,even,?_⟩
    rintro R i ⟨_,_,mi,T,br,gt,rfl⟩
    have mt := A.branch_iff.mp br
    exact mt.header_le mem (dom T mt gt) mi mark
  · rintro ⟨H,j,⟨_,_,mj,T,br,gt,rfl⟩,even,earliest⟩
    have mt := A.branch_iff.mp br
    have mem := Series.greedy_mem mt gt
    have g := Series.greedy_grows mt gt
    obtain ⟨i,mi⟩ := Series.fourth_exists mem g
    have eq := (mt.header_le mem (Series.greedy_dominates mt gt) mj mi).antisymm
      (earliest _ i (A.appears mem g mi))
    exact ⟨_,mem,g,⟨i,j,eq ▸ mj,even⟩,fun _ m t => Series.greedy_dominates m t⟩

end Arena

theorem A4_of_header_games (det : ∀ k, 4 ≤ k → ∀ C : PrefixTests, C.Determined k) : A4 := by
  apply A4_of_determinacy
  intro k A
  rcases det k A.hk A.tests with ⟨σ,win⟩ | ⟨σ,win⟩
  · exact .inl ⟨σ, fun u => (A.payoff_iff _).mpr (win u)⟩
  exact .inr ⟨σ, fun u w => win u ((A.payoff_iff _).mp w)⟩

end Cardinals.FourthMark
