module
public import Replay.WProjectionLevels

@[expose] public section

/-! Collect all iterates in one internal function. The strong
representation invariant can then use a single relation H. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.Iteration
variable {D : Type} {R : D → D → Prop} {A E B o f H : D}

/-- Collection gives a set containing a pair for each natural. Separate
the actual graph, including at nonstandard naturals. -/
theorem graph (Z : Sets.Axioms R) (ho : Omega R o) (A E B : D) :
    ∃ g, FunOn R g o ∧ Run R A E B g ∧
      ∀ n p, App R g n p ↔ R n o ∧ Reach R A E B n p := by
  let σ := fun i : ℕ => if i = 2 then A else if i = 3 then E else if i = 4 then B else o
  let build := exP fun p => conj (pair 0 p 1) (reachP 2 3 4 0 p)
  have e (n z : D) : (build 6).eval R (assign (assign σ 0 n) 1 z) ↔
      ∃ p, Pair R n p z ∧ Reach R A E B n p := by
    simp (disch := omega) only [build,exP_eval,conj_eval,pair_eval,reach_eval,assign_lt,assign_same]
    rfl
  obtain ⟨u,hu⟩ := Z.collect (build 6) σ o (by
    intro n hn
    obtain ⟨p,hp,_⟩ := total Z ho A E B n hn
    obtain ⟨z,hz⟩ := pair_exists Z n p
    exact ⟨z,(e n z).mpr ⟨p,hz,hp⟩⟩)
  let test := exP fun n => conj (mem n 5)
    (exP fun p => conj (pair n p 0) (reachP 2 3 4 n p))
  obtain ⟨g,hg⟩ := Z.separate (test 6) σ u
  have keep (z) : R z g ↔ R z u ∧ ∃ n, R n o ∧ ∃ p, Pair R n p z ∧ Reach R A E B n p := by
    rw [hg]
    simp (disch := omega) only [test,exP_eval,conj_eval,mem_eval,pair_eval,reach_eval,
      assign_lt,assign_same]
    rfl
  have spec (n p) : App R g n p ↔ R n o ∧ Reach R A E B n p := by
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨_,j,hj,q,hq,r⟩ := (keep z).mp hz
      obtain ⟨rfl,rfl⟩ := hp.inj hq
      exact ⟨hj,r⟩
    rintro ⟨hn,hp⟩
    obtain ⟨z,hz,v⟩ := hu n hn
    obtain ⟨q,hq,r⟩ := (e n z).mp v
    have eq := (total Z ho A E B n hn).unique hp r
    subst q
    exact ⟨z,(keep z).mpr ⟨hz,n,hn,p,hq,r⟩,hq⟩
  refine ⟨g,⟨?_,?_⟩,?_,spec⟩
  · intro z hz
    obtain ⟨_,n,hn,p,hp,_⟩ := (keep z).mp hz
    exact ⟨n,hn,p,hp⟩
  · intro n hn
    obtain ⟨p,hp,uniq⟩ := total Z ho A E B n hn
    exact ⟨p,(spec n p).mpr ⟨hn,hp⟩,fun q hq => uniq q ((spec n q).mp hq).2⟩
  intro n p hp
  obtain ⟨hn,h⟩ := (spec n p).mp hp
  rcases ho.cases hn with empty|⟨j,jn,sj⟩
  · exact Or.inl ⟨empty,h.initial empty⟩
  obtain ⟨q,hq,st⟩ := h.previous Z sj
  exact Or.inr ⟨j,q,sj,(spec j q).mpr ⟨ho.1.1.1 _ hn _ jn,hq⟩,st⟩

/-- Strong representation of the first complemented projection, then
a single-track operation only between entries of the sequence. -/
def TrackRules (R : D → D → Prop) (A E B f H : D) : Prop :=
  (∀ i a, App R f i a → ∀ k, R a k → Measurable R k →
    ∀ q, Next R A E B q → App R H a q) ∧
  (∀ i a, App R f i a → ∀ j d, App R f j d → R a d → Woodin R d →
    ∀ p, App R H d p → ∀ q, Next R A E p q → App R H a q)

def nextAt (R : D → D → Prop) (A E f g H n : D) : Prop :=
  ∀ i a, App R f i a → ∀ p, App R g n p → ∀ q, Next R A E p q → App R H a q

def nextAtP (A E f g H n : ℕ) : Pred :=
  allP fun i => allP fun a => imp (app f i a) (allP fun p => imp (app g n p)
    (allP fun q => imp (nextP A E p q) (app H a q)))

theorem track_graph (Z : Sets.Axioms R) (ho : Omega R o) (hf : Sequence R o f)
    (r : TrackRules R A E B f H) :
    ∃ g, FunOn R g o ∧ Run R A E B g ∧ ∀ n, R n o → nextAt R A E f g H n := by
  obtain ⟨g,hg,run,_⟩ := graph Z ho A E B
  refine ⟨g,hg,run,?_⟩
  let σ := fun i : ℕ => if i = 1 then A else if i = 2 then E else
    if i = 3 then f else if i = 4 then g else H
  refine internal_induction Z ho.1.1.1 (nextAt R A E f g H)
    (nextAtP 1 2 3 4 5 0 6) σ ?_ ?_
  · intro n
    simp (disch := omega) only [nextAtP,nextAt,allP_eval,imp_eval,app_eval,next_eval,
      assign_lt,assign_same]
    rfl
  intro n _ ih i a ha p hp q hq
  obtain ⟨j,d,hd,ad,w⟩ := higher ho hf ha
  rcases run n p hp with ⟨_,rfl⟩|⟨l,t,sl,ht,st⟩
  · obtain ⟨k,ak,_,m⟩ := w.measurable_above Z ad
    exact r.1 i a ha k ak m q hq
  exact r.2 i a ha j d hd ad w p (ih l sl.self j d hd t ht p st) q hq

end Replay.Refutation.Hilbert.W.Iteration
