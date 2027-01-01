module
public import Replay.WSeedPoint
public import Replay.ComparisonStep

@[expose] public section

/-! A branch mapped coherently into one well-founded structure is
sound for the total maps used by the comparison argument. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.SeedImage
open Hom Hom.Comparison Hom.Code Replay.ClosedGame

variable {D : Type} {R : D → D → Prop} {M : FullRank R}

/-- The embeddings on the branch are allowed to have different
transitive domains. The order into which they map may be external. -/
def BranchCone (R : D → D → Prop) (J : ℕ → D → D) : Prop :=
  ∃ (m : ℕ → D) (i : ∀ n, Points R (m n) → Points R (m (n+1))),
    (∀ n, TransitiveSet R (m n)) ∧ (∀ n, J n = extend (i n)) ∧
    ∃ (B : Type) (r : B → B → Prop) (e : ∀ n, Points R (m n) → B),
      WellFounded r ∧
      (∀ n (x y : Points R (m n)), R x.val y.val → r (e n x) (e n y)) ∧
      ∀ n x, e (n+1) (i n x) = e n x

/-- Starting outside the models does not introduce extra
counterexamples. A descent must enter the branch at some stage,
and transitivity prevents it from leaving thereafter. -/
theorem BranchCone.no_fall {J : ℕ → D → D} (h : BranchCone R J)
    (wf : WellFounded R) (a : ℕ → D) : ¬∀ n, R (a (n+1)) (J n (a n)) := by
  intro fall
  obtain ⟨m,i,tr,eq,B,r,e,good,mono,comm⟩ := h
  have enters : ∃ n, R (a n) (m n) := by
    by_contra no
    apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    refine ⟨a,fun n => ?_⟩
    have out : ¬R (a n) (m n) := fun h => no ⟨n,h⟩
    have q : extend (i n) (a n) = a n := by
      unfold extend
      exact dite_eq_right out
    have step := fall n
    rwa [eq,q] at step
  obtain ⟨k,hk⟩ := enters
  have step (n : ℕ) (hn : R (a n) (m n)) :
      R (a (n+1)) (i n ⟨a n,hn⟩).val := by
    have q : extend (i n) (a n) = (i n ⟨a n,hn⟩).val := by
      unfold extend
      exact dite_eq_left hn
    have s := fall n
    rwa [eq,q] at s
  have inside (n : ℕ) : R (a (k+n)) (m (k+n)) := by
    induction n with
    | zero => exact hk
    | succ n ih => exact tr (k+n+1) _ (i (k+n) ⟨a (k+n),ih⟩).property _ (step (k+n) ih)
  let x : ∀ n, Points R (m (k+n)) := fun n => ⟨_,inside n⟩
  apply (wellFounded_iff_isEmpty_descending_chain.mp good).false
  refine ⟨fun n => e (k+n) (x n),fun n => ?_⟩
  have less := mono (k+n+1) (x (n+1)) (i (k+n) (x n)) (step (k+n) (inside n))
  rwa [comm] at less

theorem sound_of_cone (J : Maps (ranks M))
    (h : BranchCone R J.even ∨ ∃ u : Tape,
      BranchCone R (fun i => J.odd (past u (i+2)))) :
    Sound J := by
  apply sound_of_branch
  rcases h with even|⟨u,odd⟩
  · exact Or.inl (even.no_fall M.wellFounded)
  exact Or.inr ⟨u,odd.no_fall M.wellFounded⟩

theorem iterable_of_cones (F : Frame (ranks M))
    (h : ∀ s : ℕ → F.State, F.root (s 0) → (∀ i, F.step i (s i) (s (i+1))) →
      BranchCone R (F.maps s).even ∨ ∃ u : Tape,
        BranchCone R (fun i => (F.maps s).odd (past u (i+2)))) : F.Iterable :=
  fun s start step => sound_of_cone (F.maps s) (h s start step)

end Replay.Refutation.Hilbert.W.SeedImage
