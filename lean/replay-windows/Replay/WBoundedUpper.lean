module
public import Replay.WAlphabet

@[expose] public section

/-! Keep the support universe fixed through the RW induction. The
highest Woodin supplies the ceiling and a measurable for the base.
Only strictly lower Woodins are used to complement projections. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Hom Hom.Comparison Host Arith

variable {D Y : Type} {R : D → D → Prop} {n : ℕ} {d l b a : D} {P : Predicate}

def BoundedStrong (R : D → D → Prop) (l a : D) (P : Predicate) : Prop :=
  ∃ Y : Type, Nonempty Y ∧ Fits R l Y ∧ ∃ T : StrongTower (Points R a) Y, P = T.accept

theorem BoundedStrong.forget (h : BoundedStrong R l a P) : StrongAt (Points R a) P := by
  obtain ⟨Y,hy,_,t,e⟩ := h
  exact ⟨Y,hy,t,e⟩

theorem measurable_start (M : FullRank R) (wd : Woodin R d) (ld : Level R d l)
    (ad : R a d) (h : PiLevel 1 P) : BoundedStrong R l a P := by
  obtain ⟨k,ak,kd,mk⟩ := wd.measurable_above M.axioms ad
  obtain ⟨s⟩ := mk.small_seed M ak
  cases h with
  | step h =>
    cases h with
    | base h =>
      obtain ⟨T,ht,e⟩ := Hom.Code.projection (Hom.Code.both h).1
      let x : Points R k := ⟨a,ak⟩
      have fits : Fits R l (Points R k) :=
        ⟨k,(ld.ordinals M.axioms (ld.1.mem kd)).mpr kd,id,fun _ _ eq => eq⟩
      refine ⟨Points R k,⟨x⟩,fits,Ordered.system s x T,?_⟩
      funext p q z
      exact propext ((not_congr (e p q z)).trans (Ordered.system_iff s x T p q z ht).symm)

/-- At b below the ceiling d, use a diagram only for a bounded
alphabet. Ranks on its nodes are supplied at arbitrarily high
measurables below d. The output comparison scale must fit too. -/
def BoundedDiagrams (R : D → D → Prop) : Prop :=
  ∀ d, Woodin R d → ∀ l, Level R d l → ∀ b, R b d → Woodin R b →
    ∀ (Y : Type) [Nonempty Y], Fits R l Y →
    (∀ c, R c d → ∃ k, R c k ∧ R k d ∧ Measurable R k ∧ Nonempty (SeedImage.Coding R Y k)) →
    ∀ (T : StrongTower (Points R b) Y) (S : Hom.Comparison.Support T.forget), ∀ a, R a b →
      ∃ (L : Ranks) (F : Frame L), F.Iterable ∧
        ∃ K : Type, Fits R l K ∧ ∃ (r : K → K → Prop) (z : Hom.Comparison.Label Y K),
          WellFounded r ∧ Nonempty (Hom.Comparison.Construction (Points R a) S F r z)

theorem BoundedDiagrams.step (H : BoundedDiagrams R) (M : FullRank R)
    (wd : Woodin R d) (ld : Level R d l) (bd : R b d) (wb : Woodin R b)
    (h : BoundedStrong R l b P) (ab : R a b) : BoundedStrong R l a (coProj P) := by
  obtain ⟨Y,hy,fit,T,rfl⟩ := h
  let _ : Nonempty Y := hy
  obtain ⟨S⟩ := support_exists T.forget
  obtain ⟨x,xl,e,inj⟩ := fit
  obtain ⟨_,_,iter,K,small,r,z,wf,⟨C⟩⟩ :=
    H d wd l ld b bd wb Y ⟨x,xl,e,inj⟩
      (fun _ c => SeedImage.bounded_ranks M wd ld xl e inj c) T S a ab
  have input : Fits R l Y := ⟨x,xl,e,inj⟩
  refine ⟨Hom.Comparison.Label Y K,⟨z⟩,input.labels small M wd ld,C.tower,?_⟩
  change (fun x y z => ¬Hom.Code.project T.accept x y z) = C.tower.accept
  rw [T.projected]
  funext x y z
  exact propext (C.correct wf iter (x,y,z)).symm

/-- The top of the chain can be fixed before the predicate or
the desired lower completeness is specified. -/
theorem Chain.bounded (h : Chain R n b) (M : FullRank R) (H : BoundedDiagrams R) :
    ∃ d l, Woodin R d ∧ Level R d l ∧ (b = d ∨ R b d) ∧
      ∀ P, PiLevel (n+1) P → ∀ a, R a b → BoundedStrong R l a P := by
  induction h with
  | last w =>
    obtain ⟨l,ld,_⟩ := w.2.2.2
    exact ⟨_,l,w,ld,Or.inl rfl,fun _ hp _ ha => measurable_start M w ld ha hp⟩
  | @next n b c w bc _ ih =>
    obtain ⟨d,l,wd,ld,le,prev⟩ := ih
    have bd : R b d := by
      rcases le with e|cd
      · rwa [← e]
      exact ld.1.1 _ cd _ bc
    refine ⟨d,l,wd,ld,Or.inr bd,?_⟩
    intro P hp a ha
    cases hp with
    | step g => exact H.step M wd ld bd w (prev _ g _ bc) ha

theorem Chain.bounded_trees (h : Chain R n b) (M : FullRank R)
    (H : BoundedDiagrams R) : TreesAt (n+1) := by
  obtain ⟨_,_,_,_,_,go⟩ := h.bounded M H
  obtain ⟨o,_,ob⟩ := h.first.2.2.1
  exact fun P hp => (go P hp o ob).forget.tree

theorem bounded_upper (H : ∀ (E : Type) (U : E → E → Prop), FullRank U → BoundedDiagrams U)
    (h : FiniteRanks) : Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (i : ℕ) : TreesAt (i+1) := by
    obtain ⟨E,U,M,d,c⟩ := h i
    exact c.bounded_trees M (H E U M)
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

theorem sequence_chains [Nonempty D] (h : Models R omegaAxioms) (n : ℕ) :
    ∃ b, Chain R n b := by
  obtain ⟨o,f,ho,hf,_⟩ := omega_pair R h
  have go (r : ℕ) : ∀ i, R i o → ∀ a, App R f i a → Chain R r a := by
    induction r with
    | zero =>
      intro i hi a ha
      exact .last (hf.2.2 i a ha)
    | succ r ih =>
      intro i hi a ha
      obtain ⟨j,hj,ij⟩ := ho.1.2.2 i hi
      obtain ⟨x,hx,_⟩ := hf.1.2 _ hj
      exact .next (hf.2.2 i a ha) (hf.2.1 i j ij a ha x hx) (ih j hj x hx)
  obtain ⟨i,hi⟩ : ∃ i, R i o := by
    by_contra! e
    exact ho.1.2.1 e
  obtain ⟨a,ha,_⟩ := hf.1.2 _ hi
  exact ⟨a,go n i hi a ha⟩

theorem omega_bounded_upper [Nonempty D] (M : FullRank R) (h : Models R omegaAxioms)
    (H : BoundedDiagrams R) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  obtain ⟨q,r⟩ := diagonal_of_trees (fun i => by
    obtain ⟨_,c⟩ := sequence_chains h i
    exact c.bounded_trees M H)
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

end Replay.Refutation.Hilbert.W
