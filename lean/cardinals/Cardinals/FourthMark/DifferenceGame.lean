module

public import Cardinals.FourthMark.Difference
public import Cardinals.FourthMark.QuadHeader

/-! The two payoffs of the alternating bit game have decreasing difference
presentations at the same level. Transfer a general determinacy assumption. -/

@[expose] public section
namespace Cardinals.FourthMark

namespace DST

/-- Ordinary binary determinacy, A first, against all opposing bit streams. -/
def Determined (P : Moves → Prop) : Prop :=
  (∃ σ : Plan false, ∀ u, P (σ.stream u)) ∨
  (∃ σ : Plan true, ∀ u, ¬ P (σ.stream u))

/-- Only the ambiguous part of the level is needed. -/
def AmbiguousDet (k : ℕ) : Prop :=
  ∀ P : Moves → Prop, Difference k P → Difference k (fun x => ¬ P x) → Determined P

end DST

open DST

namespace PrefixTests
variable (C : PrefixTests) {k : ℕ}

def hit (i : Index k) (x : Moves) :=
  C.Appears k (readPlay x) (Quad.unpack i).marks (Quad.unpack i).d

theorem hit_analytic (i : Index k) : Analytic (C.hit i) :=
  C.appears_analytic _ _ _

theorem first_iff (k : ℕ) (x : Moves) :
    C.EvenFirst k (readPlay x) ↔
      ∃ i : Index k, LeastHit C.hit x i ∧ (Quad.unpack i).d % 2 = 0 := by
  constructor
  · rintro ⟨H,j,h,e,dom⟩
    obtain ⟨i,rfl,rfl⟩ := Quad.enumerate h.1 h.2.1 h.2.2.1
    exact ⟨i,⟨h,fun l a => (Quad.priority_iff i l).mp (dom _ _ a)⟩,e⟩
  · rintro ⟨i,⟨a,least⟩,e⟩
    refine ⟨_,_,a,e,?_⟩
    intro H j h
    obtain ⟨l,rfl,rfl⟩ := Quad.enumerate h.1 h.2.1 h.2.2.1
    exact (Quad.priority_iff i l).mpr (least l h)

theorem first_hit {x : Moves} {i : Index k} (h : LeastHit C.hit x i) :
    C.EvenFirst k (readPlay x) ↔ (Quad.unpack i).d % 2 = 0 := by
  rw [C.first_iff]
  refine ⟨?_,fun e => ⟨i,h,e⟩⟩
  rintro ⟨l,b,e⟩
  rwa [le_antisymm (h.2 l b.1) (b.2 i h.1)]

theorem no_hit {x : Moves} (h : ¬ ∃ i : Index k, C.hit i x) :
    ¬ C.EvenFirst k (readPlay x) := by
  rw [C.first_iff]
  exact fun ⟨i,b,_⟩ => h ⟨i,b.1⟩

/-- The first possible last mark is c + 1. Delay by one if it is even,
and make the even endpoint fail when there is no hit. -/
theorem even_difference (k : ℕ) :
    Difference k (fun x => C.EvenFirst k (readPlay x)) := by
  apply difference_of_scan (fun r => Quad.third r % 2) False C.hit_analytic
  · intro x i h
    rw [C.first_hit h]
    simp only [Quad.unpack,delay,ofLex_toLex]
    omega
  · exact fun _ h => iff_false_intro (C.no_hit h)

/-- Delay by one if c + 1 is odd. In the default case all tests pass,
including the test at the even endpoint, giving odd length. -/
theorem complement_difference (k : ℕ) :
    Difference k (fun x => ¬ C.EvenFirst k (readPlay x)) := by
  apply difference_of_scan (fun r => (Quad.third r + 1) % 2) True C.hit_analytic
  · intro x i h
    rw [C.first_hit h]
    simp only [Quad.unpack,delay,ofLex_toLex]
    omega
  · exact fun _ h => iff_true_intro (C.no_hit h)

theorem determined_of_ambiguous (det : AmbiguousDet k) : C.Determined k := by
  rcases det _ (C.even_difference k) (C.complement_difference k) with ⟨σ,win⟩ | ⟨σ,win⟩
  · exact .inl ⟨σ,fun u => by simpa only [Plan.read_stream] using win u⟩
  exact .inr ⟨σ,fun u => by simpa only [Plan.read_stream] using win u⟩

end PrefixTests

theorem A4_of_ambiguous_determinacy (det : ∀ k, 4 ≤ k → AmbiguousDet k) : A4 :=
  A4_of_header_games fun k hk C => C.determined_of_ambiguous (det k hk)

/-- The full difference-class determinacy input also suffices. -/
theorem A4_of_difference_determinacy
    (det : ∀ k, 4 ≤ k → ∀ P : Moves → Prop, Difference k P → Determined P) : A4 :=
  A4_of_ambiguous_determinacy fun k hk P h _ => det k hk P h

namespace Arena

theorem payoff_difference {k : ℕ} (A : Arena k) :
    Difference k (fun x => A.payoff (readPlay x)) ∧
    Difference k (fun x => ¬ A.payoff (readPlay x)) := by
  have eq : A.payoff = A.tests.EvenFirst k := funext fun x => propext (A.payoff_iff x)
  rw [eq]
  exact ⟨A.tests.even_difference k,A.tests.complement_difference k⟩

theorem determined_of_ambiguous {k : ℕ} (A : Arena k) (det : AmbiguousDet k) :
    A.Determined := by
  rcases A.tests.determined_of_ambiguous det with ⟨σ,win⟩ | ⟨σ,win⟩
  · exact .inl ⟨σ,fun u => (A.payoff_iff _).mpr (win u)⟩
  exact .inr ⟨σ,fun u h => win u ((A.payoff_iff _).mp h)⟩

end Arena

open Filter in
/-- The fixed-k argument uses only that level. Even the height needed
for a pass stays bounded uniformly over all sufficiently large dimensions. -/
theorem uniform_height_of_ambiguous {k : ℕ} (hk : 4 ≤ k) (det : AmbiguousDet k) :
    ∃ N, k < N ∧ ∀ n, N ≤ n → ∀ F : Family k n, Rich F →
      ∃ D ∈ F, ∃ a h, k ≤ a ∧ a < h ∧ h ≤ N ∧ Pass 4 F D a h := by
  classical
  by_contra bad
  have counter (i : ℕ) : ∃ n, k + 1 + i ≤ n ∧ ∃ F : Family k n, Rich F ∧
      ¬ ∃ D ∈ F, ∃ a h, k ≤ a ∧ a < h ∧ h ≤ k + 1 + i ∧ Pass 4 F D a h := by
    by_contra none
    apply bad
    refine ⟨k + 1 + i,by omega,fun n le F rich => ?_⟩
    by_contra failure
    exact none ⟨n,le,F,rich,failure⟩
  let n := fun i => Classical.choose (counter i)
  have large (i) : k + 1 + i ≤ n i := (Classical.choose_spec (counter i)).1
  let witness := fun i => (Classical.choose_spec (counter i)).2
  let A : Arena k := ⟨n,fun i => by have := large i; omega,hk,
    fun i => by have := large i; omega,fun i => Classical.choose (witness i)⟩
  obtain ⟨a,h,ka,ah,e⟩ := A.common_of_determined (A.determined_of_ambiguous det)
    (fun i => (Classical.choose_spec (witness i)).1)
  have late : ∀ᶠ i in U, h ≤ i := (eventually_ge_atTop h).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,⟨_,D,mem,pass⟩,le⟩ := (e.and late).exists
  exact (Classical.choose_spec (witness i)).2 ⟨D,mem,a,h,ka,ah,by omega,pass⟩

end Cardinals.FourthMark
