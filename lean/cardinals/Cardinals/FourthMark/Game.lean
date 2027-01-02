module

public import Cardinals.FourthMark.Policy
public import Cardinals.FourthMark.Selection

/-! Conditional upper bound in Lean's metatheory. No determinacy theorem is imported. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark
open Filter

abbrev Moves := ℕ → Bool

def turn (s : Bool) (j : ℕ) := 2*j + (if s then 2 else 1)

structure Plan (s : Bool) where
  play : Moves → Moves
  causal : ∀ u v i, (∀ j, turn (!s) j < turn s i → u j = v j) → play u i = play v i

variable {s : Bool} {k n : ℕ}

def pad (u : Fin n → Bool) (j : ℕ) := if h : j < n then u ⟨j,h⟩ else false

def Plan.short (σ : Plan s) (n : ℕ) : Strategy s n where
  play u i := σ.play (pad u) i.val
  causal u v i eq := by
    apply σ.causal
    intro j lt
    by_cases h : j < n
    · simpa [pad,h] using eq ⟨j,h⟩ lt
    simp [pad,h]

def Plan.outcome (σ : Plan s) (u : Moves) : Path :=
  fun _ t i => if t = s then σ.play u i.val else u i.val

def Path.moves (x : Path) (s : Bool) : Moves :=
  fun j => x (j+1) s ⟨j,Nat.lt_succ_self j⟩

theorem Plan.project (σ : Plan s) (u : Fin n → Bool) (x : Path) (h : ℕ) (hn : h ≤ n)
    (eq : ∀ l ≤ h, clip ((σ.short n).row u) l = x l) :
    σ.outcome (x.moves (!s)) h = x h := by
  have free (j : ℕ) (lt : j < h) : x.moves (!s) j = pad u j := by
    unfold Path.moves
    rw [← eq (j+1) lt]
    have jn := lt.trans_le hn
    simp [clip,pad,jn,Strategy.free]
  funext t i
  have small := i.isLt.trans_le hn
  rw [← eq h le_rfl]
  by_cases e : t = s
  · subst t
    simp only [outcome,ite_true,clip,small,dite_eq_left,Strategy.row,short]
    apply σ.causal
    intro j lt
    apply free
    unfold turn at lt
    split at lt <;> split at lt <;> omega
  · simpa [outcome,clip,small,Strategy.row,e,pad] using free i.val i.isLt

structure Arena (k : ℕ) where
  dim : ℕ → ℕ
  big : ∀ i, i ≤ dim i
  hk : 4 ≤ k
  hn : ∀ i, k < dim i
  fam : ∀ i, Family k (dim i)

namespace Arena
variable (A : Arena k)

def series (σ : Plan s) : Series k s :=
  ⟨A.dim,A.big,A.hk,A.hn,A.fam,fun i => σ.short (A.dim i)⟩

theorem compatible_limit (σ : Plan s) {p : (A.series σ).Query}
    (hp : (A.series σ).Valid p) :
    ∃ u, σ.outcome u = (A.series σ).path p := by
  let B := A.series σ
  refine ⟨(B.path p).moves (!s),?_⟩
  funext h
  have big : ∀ᶠ i in U, h ≤ i := (eventually_ge_atTop h).filter_mono Nat.hyperfilter_le_atTop
  have e : ∀ᶠ i in U, ∀ l ∈ Finset.range (h+1), clip (p i).1 l = B.path p l :=
    (eventually_all_finset _).mpr fun l _ => B.row_eq p l
  obtain ⟨i,⟨_,row⟩,le,eq⟩ := (Eventually.and hp (big.and e)).exists
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp row
  apply σ.project u _ h (le.trans (A.big i))
  intro l lh
  exact (congrArg (fun y => clip y l) hu).trans (eq l (Finset.mem_range.mpr (Nat.lt_succ_of_le lh)))

/-- A wins exactly on the even fourth mark of the greatest growing column.
The fiber depends only on the families. The constant plan supplies the index false
to Selected and does not constrain the starts or the path. -/
def payoff (x : Path) : Prop :=
  ∃ V, (A.series (s := false) ⟨fun _ _ => false,fun _ _ _ _ => rfl⟩).Selected x V

def Determined : Prop :=
  (∃ σ : Plan false, ∀ u, A.payoff (σ.outcome u)) ∨
  (∃ σ : Plan true, ∀ u, ¬ A.payoff (σ.outcome u))

theorem favorable (det : A.Determined) : ∃ s, ∃ σ : Plan s, (A.series σ).Favorable := by
  rcases det with ⟨σ,win⟩ | ⟨σ,win⟩
  · refine ⟨false,σ,?_⟩
    intro p hp _
    obtain ⟨u,e⟩ := A.compatible_limit σ hp
    rw [← e]
    exact win u
  · refine ⟨true,σ,?_⟩
    rintro p hp ⟨T,mem,g⟩
    have best := Series.greedy_mem mem g
    have grows := Series.greedy_grows mem g
    obtain ⟨j,mark⟩ := Series.fourth_exists best grows
    have odd : j % 2 = 1 := by
      by_contra ne
      obtain ⟨u,e⟩ := A.compatible_limit σ hp
      apply win u
      rw [e]
      exact ⟨_,best,grows,⟨j,j,mark,show j % 2 = 0 by omega⟩,
        fun _ m t => Series.greedy_dominates m t⟩
    exact ⟨_,best,grows,⟨j,j,mark,odd⟩,fun _ m t => Series.greedy_dominates m t⟩

theorem common_of_determined (det : A.Determined) (rich : ∀ i, Rich (A.fam i)) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ A.dim i ∧
      ∃ D ∈ A.fam i, Pass 4 (A.fam i) D a h := by
  obtain ⟨s,σ,win⟩ := A.favorable det
  exact (A.series σ).success_of_favorable win rich

end Arena

/-- The only remaining premise is game determinacy for these projected start sets. -/
theorem A4_of_determinacy (det : ∀ k, ∀ A : Arena k, A.Determined) : A4 := by
  classical
  intro k hk
  by_contra bad
  let n := fun i : ℕ => k+1+i
  have chooseBad (i : ℕ) : ∃ F : Family k (n i), Rich F ∧ ¬Success F := by
    by_contra none
    apply bad
    refine ⟨n i,by unfold n; omega,fun F rich => ?_⟩
    by_contra failure
    exact none ⟨F,rich,failure⟩
  let A : Arena k := ⟨n,fun i => by unfold n; omega,hk,fun i => by unfold n; omega,
    fun i => Classical.choose (chooseBad i)⟩
  obtain ⟨a,h,ka,ah,e⟩ := A.common_of_determined (det k A)
    (fun i => (Classical.choose_spec (chooseBad i)).1)
  obtain ⟨i,hn,D,mem,pass⟩ := e.exists
  exact (Classical.choose_spec (chooseBad i)).2 ⟨D,mem,a,h,ka,ah,hn,pass⟩

end Cardinals.FourthMark
