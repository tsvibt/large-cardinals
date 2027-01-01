module
public import Replay.WSeedValue
public import Replay.RankTransport

@[expose] public section

/-! From evaluations at actual image points to the data in the
comparison argument. A commuting triangle and movement of the older
seed give both the projection law and the rank factor equation. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.SeedImage
open Filter Hom Hom.Descent Hom.Comparison

variable {D Y : Type} {R : D → D → Prop} {d l A k a t u v m j n : D}
  {φ : Points R u → Points R m} {ψ : Points R u → Points R n}

def ranks (M : FullRank R) : Ranks := ⟨D,R,M.wellFounded⟩

/-- A single bound in the source for ranks of all well-founded
relations on the coding domain. No agreement between ranks chosen
for different relations is required. -/
structure Coding (R : D → D → Prop) (Y : Type) (h : D) where
  rank : ∀ r : Node Y → Node Y → Prop, WellFounded r → Node Y → D
  bound : ∀ r wf x, R (rank r wf x) h
  strict : ∀ (r : Node Y → Node Y → Prop) (wf : WellFounded r) (x y : Node Y), r x y → R (rank r wf x) (rank r wf y)

structure Realizes (M : FullRank R) (φ : Points R u → Points R m)
    (X : Points R u) (p : Points R m) (decode : D → List Y)
    {h : D} (C : Coding R Y h) (P : Point Y (ranks M)) : Prop where
  measure : ∀ E : List Y → Prop, (∀ᶠ w in P.μ.toFilter, E w) ↔
    Large φ X p (fun x => E (decode x))
  eval : ∀ r wf (f : List Y → Node Y), Value φ X p (fun x => C.rank r wf (f (decode x))) (P.value r wf f)

theorem map_complete {I : Type} {μ : Ultrafilter D} (h : Intersects I μ) (decode : D → List Y) :
    Intersects I (μ.map decode) :=
  fun E e => h (fun i x => E i (decode x)) e

/-- A genuine comparison point over words, built from a segment
and an internal support. The only alphabet size assumption is Coding
with its bound in the indicated limit rank. -/
theorem point {o : D} (M : FullRank R) (S : Segment R A k a t u v m j φ)
    (X H : Points R u) (p : Points R m) (hp : R p.val (φ X).val)
    (hd : LimitOrd R d) (ld : Level R d l) (kd : R k d) (dt : R d t)
    (xl : R X.val l) (hl : R H.val l) (ho : Omega R o) (ok : R o k)
    (decode : D → List Y) (C : Coding R Y H.val) :
    ∃ P : Point Y (ranks M), Realizes M φ X p decode C P ∧
      (∀ i, R i k → Intersects (Points R i) P.μ) ∧ Intersects ℕ P.μ := by
  obtain ⟨μ,hm,all,cc⟩ := family M S X p hp hd ld kd dt xl ho ok
  have vals (r : Node Y → Node Y → Prop) (wf : WellFounded r) (f : List Y → Node Y) :
      ∃ z, Value φ X p (fun x => C.rank r wf (f (decode x))) z := by
    obtain ⟨z,hz,_⟩ := value_exists M S hp hd ld dt xl hl
      (fun x => C.rank r wf (f (decode x))) (fun x _ => C.bound r wf (f (decode x)))
    exact ⟨z,hz⟩
  let e := fun r wf f => Classical.choose (vals r wf f)
  have val := fun r wf f => Classical.choose_spec (vals r wf f)
  refine ⟨⟨μ.map decode,e,?_⟩,⟨fun E => hm (fun x => E (decode x)),val⟩,
    fun i ik => map_complete (all i ik) decode,map_complete cc decode⟩
  intro r wf f g small
  apply value_lt S M.axioms (val r wf f) (val r wf g)
  apply (hm _).mp
  change ∀ᶠ x in μ.toFilter, r (f (decode x)) (g (decode x)) at small
  exact small.mono fun _ hx => C.strict r wf _ _ hx

/-- A map between the two transitive targets, elementary there
and commuting with the two embeddings of the source. -/
structure Triangle (φ : Points R u → Points R m) (ψ : Points R u → Points R n)
    (ι : Points R m → Points R n) : Prop where
  commutes : ∀ x, ι (φ x) = ψ x
  elementary : ∀ (f : Form) (s : ℕ → Points R m),
    f.eval (induced R m) s ↔ f.eval (induced R n) (ι ∘ s)

variable {ι : Points R m → Points R n} {X B : Points R u} {p : Points R m} {q : Points R n}

theorem Triangle.mem (T : Triangle φ ψ ι) (p : Points R m) (G : Points R u) :
    R p.val (φ G).val ↔ R (ι p).val (ψ G).val := by
  rw [← T.commutes G]
  exact T.elementary (.mem 0 1) (fun i => if i = 0 then p else φ G)

theorem Triangle.large (T : Triangle φ ψ ι) (E : D → Prop) :
    Large φ X p E ↔ Large ψ X (ι p) E := by
  unfold Large
  exact exists_congr fun G => and_congr Iff.rfl (T.mem p G)

theorem Triangle.value (T : Triangle φ ψ ι) (tm : TransitiveSet R m) (tn : TransitiveSet R n)
    {f : D → D} {b : D} (v : Value φ X p f b) :
    Value ψ X (ι p) f (ι ⟨b,v.1⟩).val := by
  obtain ⟨bm,G,hG,e⟩ := v
  let z : Points R m := ⟨b,bm⟩
  let σ : ℕ → Points R m := fun i => if i = 0 then φ G else if i = 1 then p else z
  have tr := T.elementary (app 0 1 2 3) σ
  rw [app_eval _ _ (by decide) (by decide) (by decide),
    app_eval _ _ (by decide) (by decide) (by decide)] at tr
  refine ⟨(ι z).property,G,hG,?_⟩
  rw [← T.commutes G]
  exact (induced_app tn (ι (φ G)) (ι p) (ι z)).mp
    (tr.mp ((induced_app tm (φ G) p z).mpr e))

noncomputable def extend (ι : Points R m → Points R n) (x : D) : D := by
  classical
  exact if h : R x m then (ι ⟨x,h⟩).val else x

/-- The old image point is obtained by applying the moved projection
to the new point. The new measures and values then satisfy both
transition laws used by the comparison construction. -/
theorem transition {M : FullRank R} {h : D} {C : Coding R Y h}
    {old new : D → List Y} {P Q : Point Y (ranks M)}
    (S : Segment R A k a t u v n j ψ) (tm : TransitiveSet R m)
    (T : Triangle φ ψ ι) (e : Realizes M φ X p old C P) (g : Realizes M ψ B q new C Q)
    (hq : R q.val (ψ B).val) {π : D → D} (proj : Value ψ B q π (ι p).val)
    (res : ∀ x, R x B.val → R (π x) X.val)
    (i : ℕ) (cutback : ∀ x, R x B.val → old (π x) = (new x).take (i+1)) :
    Projects P Q i ∧ Factor P Q i (extend ι) := by
  constructor
  · intro E
    rw [e.measure,g.measure,T.large]
    obtain ⟨_,G,hG,img⟩ := proj
    rw [← project M S B q hq X (ι p) G π res hG img (fun x => E (old x))]
    obtain ⟨U,hU⟩ := cut M S B (fun x => E (old (π x)))
    have hV : Cut B (fun x => E ((new x).take (i+1))) U := by
      intro x
      rw [hU]
      exact and_congr_right fun hx => Iff.of_eq (congrArg E (cutback x hx))
    exact (read M.axioms hU).trans (read M.axioms hV).symm
  intro r wf f
  have V := e.eval r wf f
  have moved := T.value tm S.target V
  change Q.value r wf (fun w => f (w.take (i+1))) = extend ι (P.value r wf f)
  have ei (x : D) (hx : R x m) : extend ι x = (ι ⟨x,hx⟩).val := by
    unfold extend
    exact dite_eq_left hx
  refine Eq.trans ?_ (ei _ V.1).symm
  refine composition S hq M.axioms proj res moved (g.eval r wf (fun w => f (w.take (i+1)))) ?_
  intro x hx
  exact congrArg (fun z => C.rank r wf (f z)) (cutback x hx).symm

end Replay.Refutation.Hilbert.W.SeedImage
