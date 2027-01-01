module
public import Replay.Coanalytic
public import Replay.EvenLevel
public import Replay.RelayWidth

@[expose] public section

/-! The measurable case needs no representation assumption. For larger
depths the only additional operation needed is complementation after
forgetting a single bit track of an already strong tower. -/
set_option autoImplicit false
namespace Replay.Hom
variable {I Y : Type} (s : Seed I Y) (b : Y)

include s b in
theorem Seed.base {P : Predicate} (h : PiLevel 1 P) : StrongAt I P := by
  cases h with
  | step h =>
    cases h with
    | base h => exact Ordered.coanalytic s b (Code.projection (Code.both h).1)

include s b in
theorem Seed.first_pair : (Qd 1 ∧ RWd 1) ∧ (Qd 2 ∧ RWd 2) :=
  paired_upper 0 fun _ h => (s.base b h).tree

end Replay.Hom

namespace Replay.Refutation.Hilbert.W
open Hom Host Arith
variable {D : Type} {R : D → D → Prop} {a b : D} {n : ℕ} {P : Predicate}

theorem Measurable.first_pair (m : Measurable R b) (M : FullRank R) :
    (Qd 1 ∧ RWd 1) ∧ (Qd 2 ∧ RWd 2) := by
  obtain ⟨o,_,ob⟩ := m.2.1
  obtain ⟨s⟩ := m.seed M ob
  exact s.first_pair o

theorem Woodin.first_pair (w : Woodin R b) (M : FullRank R) :
    (Qd 1 ∧ RWd 1) ∧ (Qd 2 ∧ RWd 2) := by
  obtain ⟨o,_,ob⟩ := w.2.2.1
  obtain ⟨_,_,_,m⟩ := w.measurable_above M.axioms ob
  exact m.first_pair M

/-- From the project's one-Woodin sentence in a full, well-founded
domain, obtain both versions of the PA formulas at depths one and two.
All assignments here are in ordinary arithmetic. -/
theorem one_woodin_first_pair [Nonempty D]
    (h : Models R (Sets.nonlogical [sentence])) (wf : WellFounded R)
    (full : ∀ a, ∀ P : D → Prop, ∃ c, ∀ x, R x c ↔ R x a ∧ P x) :
    ∀ (ρ : ℕ → ℕ) (fixed : Bool),
      Fm.raw standard standardBinary.key ρ (PA.feedbackAt fixed 1) ∧
      Fm.raw standard standardBinary.key ρ (PA.feedbackAt fixed 2) := by
  obtain ⟨Z,_,w⟩ := (models_iff R).mp h
  obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := w.first_pair ⟨Z,wf,full⟩
  exact fun ρ t => ⟨(PA.feedbackAt_standard ρ t 1).mpr u,
    (PA.feedbackAt_standard ρ t 2).mpr v⟩

/-- Restricted Martin–Steel input. Only projections of strong systems
are used. General Baire-indexed weak systems are unnecessary here. -/
def TrackFlip (R : D → D → Prop) (d : D) : Prop :=
  ∀ P, StrongAt (Points R d) P → ∀ c, R c d → StrongAt (Points R c) (coProj P)

theorem FlipAt.track (f : FlipAt R b) : TrackFlip R b :=
  fun _ h _ ha => flip_projection f ha h.projected

theorem Stack.by_tracks (s : Stack R n b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → TrackFlip R d) (h : PiLevel (n+1) P) :
    ∀ a, R a b → StrongAt (Points R a) P := by
  induction s generalizing P with
  | top m =>
    intro a ha
    obtain ⟨u⟩ := m.seed M ha
    exact u.base a h
  | add w lt _ ih =>
    intro a ha
    cases h with
    | step g => exact ms _ w _ (ih g _ lt) a ha

theorem Stack.track_trees (s : Stack R n b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → TrackFlip R d) : TreesAt (n+1) := by
  intro P h
  obtain ⟨a,ha⟩ := s.inhabited
  exact (s.by_tracks M ms h a ha).tree

theorem Stack.track_pair {k : ℕ} (s : Stack R (k+k) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → TrackFlip R d) :
    (Qd (k+k+1) ∧ RWd (k+k+1)) ∧ (Qd (k+k+2) ∧ RWd (k+k+2)) :=
  paired_upper k (s.track_trees M ms)

theorem Chain.track_pair {k : ℕ} (h : Chain R (k+k) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → TrackFlip R d) :
    (Qd (k+k+1) ∧ RWd (k+k+1)) ∧ (Qd (k+k+2) ∧ RWd (k+k+2)) := by
  obtain ⟨o,_,ob⟩ := h.first.2.2.1
  obtain ⟨_,_,s⟩ := h.cap M.axioms o ob
  exact s.track_pair M ms

def AmbientTrack : Prop :=
  ∀ (D : Type) (R : D → D → Prop), FullRank R → ∀ d, Woodin R d → TrackFlip R d

theorem AmbientFlip.track (ms : AmbientFlip) : AmbientTrack :=
  fun E S M d w => (ms E S M d w).track

theorem track_upper (ms : AmbientTrack) (h : FiniteRanks) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (i : ℕ) : TreesAt (i+1) := by
    obtain ⟨E,S,M,d,c⟩ := h i
    obtain ⟨o,_,od⟩ := c.first.2.2.1
    obtain ⟨_,_,s⟩ := c.cap M.axioms o od
    exact s.track_trees M (ms E S M)
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

theorem omega_track_upper [Nonempty D] (M : FullRank R) (h : Models R omegaAxioms)
    (ms : ∀ d, Woodin R d → TrackFlip R d) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (i : ℕ) : TreesAt (i+1) := by
    obtain ⟨_,s⟩ := sequence_stacks h i
    exact s.track_trees M ms
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

end Replay.Refutation.Hilbert.W
