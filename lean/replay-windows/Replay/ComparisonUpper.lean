module
public import Replay.ComparisonStep
public import Replay.MeasuredUpper

@[expose] public section

/-! Finish the comparison argument and specialize it to the RW
induction. All constructions of ordinal diagrams remain explicit. -/
set_option autoImplicit false
namespace Replay.Hom.Comparison
open Code ClosedGame Filter Descent

variable {I J Y K : Type} {L : Ranks} {D : Frame L}
  {T : WeakTower I Y} {S : Support T} {r : K → K → Prop} {d : Label Y K}

namespace Construction
variable (C : Construction J S D r d)

/-- The only tests required at stage n compare the word scheduled
for n with its immediate predecessor. -/
def current (T : WeakTower I Y) (r : K → K → Prop) (d : Label Y K) (p : Public)
    (n : ℕ) (w : List (Label Y K)) : Prop :=
  ∀ u k, slot u (k+1) = n →
    lower T r p u k (w.getD (slot u (k+1)) d) (w.getD (slot u k) d)

theorem supported (p : Public) (n : ℕ) :
    ∀ᶠ w in (C.row p n).μ.toFilter, current T r d p n w := by
  have cc := (C.laws p).2.1 n
  unfold current
  apply intersect_tapes cc
  intro u
  apply cc
  intro k
  by_cases e : slot u (k+1) = n
  · exact (C.compare p n _ (C.valid p n) u k e).mono fun _ hw _ => hw
  exact Eventually.of_forall fun _ he => (e he).elim

theorem extract (p : Public) (a : C.tower.accept p.1 p.2.1 p.2.2) :
    ∃ f, Branch T r d p f := by
  obtain ⟨f,hf⟩ := (C.accepted p).mp a _ (C.supported p)
  refine ⟨f,(branch_iff T r d p f).mpr ?_⟩
  intro u k
  have h := hf _ u k rfl
  rwa [get_past f d (Nat.lt_succ_self (slot u (k+1))),
    get_past f d (Nat.lt_succ_of_lt (slot_lt u k))] at h

theorem correct [Nonempty Y] (wf : WellFounded r) (iter : D.Iterable) (p : Public) :
    C.tower.accept p.1 p.2.1 p.2.2 ↔ ¬T.accept p.1 p.2.1 p.2.2 := by
  refine ⟨fun a => ?_,C.cover iter p⟩
  obtain ⟨f,hf⟩ := C.extract p a
  exact exclude T r d p wf hf

include C in
theorem complement [Nonempty Y] (wf : WellFounded r) (iter : D.Iterable) :
    StrongAt J (fun x y z => ¬T.accept x y z) := by
  refine ⟨Label Y K,⟨d⟩,C.tower,?_⟩
  funext x y z
  exact propext (C.correct wf iter (x,y,z)).symm

end Construction

/-- The tree theorem and the one-step construction, for an arbitrary
fixed system of supports. The latter supplies no infinite branch. -/
def Diagrams (J : Type) {T : WeakTower I Y} (S : Support T) : Prop :=
  ∃ (L : Ranks) (D : Frame L), D.Iterable ∧
    ∃ (K : Type) (r : K → K → Prop) (d : Label Y K), WellFounded r ∧
      Nonempty (Construction J S D r d)

theorem of_diagrams [Nonempty Y] (h : Diagrams J S) :
    StrongAt J (fun x y z => ¬T.accept x y z) := by
  obtain ⟨_,_,iter,_,_,_,wf,⟨C⟩⟩ := h
  exact C.complement wf iter

end Replay.Hom.Comparison

namespace Replay.Refutation.Hilbert.W
open Hom Host Arith
variable {D : Type} {R : D → D → Prop} {b : D}

/-- Only the weak systems coming from forgetting a single public
stream are needed. The rank alphabet and diagram may depend on the
desired degree of completeness. -/
def DiagramsAt (R : D → D → Prop) (b : D) : Prop :=
  ∀ (Y : Type) [Nonempty Y] (U : StrongTower (Points R b) Y)
    (S : Comparison.Support U.forget), ∀ a, R a b → Comparison.Diagrams (Points R a) S

theorem DiagramsAt.track (h : DiagramsAt R b) : TrackFlip R b := by
  rintro _ ⟨Y,hy,U,rfl⟩ a ha
  let _ : Nonempty Y := hy
  obtain ⟨S⟩ := Comparison.support_exists U.forget
  change StrongAt _ (fun x y z => ¬Hom.Code.project U.accept x y z)
  rw [U.projected]
  exact Comparison.of_diagrams (h Y U S a ha)

theorem diagrams_upper (H : ∀ (E : Type) (U : E → E → Prop),
    FullRank U → ∀ d, Woodin U d → DiagramsAt U d) (h : FiniteRanks) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback :=
  track_upper (fun E U M d w => (H E U M d w).track) h

theorem omega_diagrams_upper [Nonempty D] (M : FullRank R) (h : Models R omegaAxioms)
    (H : ∀ d, Woodin R d → DiagramsAt R d) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback :=
  omega_track_upper M h (fun d w => (H d w).track)

end Replay.Refutation.Hilbert.W
