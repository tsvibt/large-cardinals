module
public import Replay.WInternalUpper

@[expose] public section

/-! Iterating complemented projection *inside* a set structure.
A is the space of positions, E the relation extending a tuple by one
real and B the initial subset. Their interpretation is immaterial
to existence and uniqueness, even at nonstandard indices. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.Iteration

def nextP (A E p q : ℕ) : Pred :=
  allP fun x => iffP (mem x q) (conj (mem x A)
    (neg (exP fun y => conj (app E x y) (mem y p))))

def runP (A E B g : ℕ) : Pred :=
  allP fun i => allP fun p => imp (app g i p)
    (disj (conj (zero i) (eqv p B))
      (exP fun j => exP fun q =>
        conj (successor j i) (conj (app g j q) (nextP A E q p))))

def reachP (A E B n p : ℕ) : Pred :=
  exP fun g => conj (runP A E B g) (app g n p)

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

def Next (A E p q : D) : Prop :=
  ∀ x, R x q ↔ R x A ∧ ¬∃ y, App R E x y ∧ R y p

/-- A relation may contain additional entries. Every entry must
supply its immediate predecessor or be the specified initial set. -/
def Run (A E B g : D) : Prop :=
  ∀ i p, App R g i p → (EmptySet R i ∧ p = B) ∨
    ∃ j q, Successor R j i ∧ App R g j q ∧ Next R A E q p

def Reach (A E B n p : D) : Prop :=
  ∃ g, Run R A E B g ∧ App R g n p

theorem next_eval {A E p q t : ℕ} (ha : A < t) (he : E < t) (hp : p < t) (hq : q < t) :
    (nextP A E p q t).eval R s ↔ Next R (s A) (s E) (s p) (s q) := by
  simp (disch := omega) only [nextP,Next,allP_eval,iffP_eval,conj_eval,mem_eval,neg_eval,
    exP_eval,app_eval,assign_same,assign_lt]

theorem run_eval {A E B g t : ℕ} (ha : A < t) (he : E < t) (hb : B < t) (hg : g < t) :
    (runP A E B g t).eval R s ↔ Run R (s A) (s E) (s B) (s g) := by
  simp (disch := omega) only [runP,Run,allP_eval,imp_eval,app_eval,disj_eval,conj_eval,
    zero_eval,eqv_eval,exP_eval,successor_eval,next_eval,assign_same,assign_lt]

theorem reach_eval {A E B n p t : ℕ} (ha : A < t) (he : E < t) (hb : B < t)
    (hn : n < t) (hp : p < t) :
    (reachP A E B n p t).eval R s ↔ Reach R (s A) (s E) (s B) (s n) (s p) := by
  simp (disch := omega) only [reachP,Reach,exP_eval,conj_eval,run_eval,app_eval,
    assign_same,assign_lt]

variable {R} {A E B g n m p q o : D}

theorem Reach.initial (h : Reach R A E B n p) (hn : EmptySet R n) : p = B := by
  obtain ⟨_,hg,hp⟩ := h
  rcases hg _ _ hp with e|⟨j,_,hj,_,_⟩
  · exact e.2
  exact (hn _ hj.self).elim

variable (Z : Sets.Axioms R)
include Z

theorem next_exists (A E p : D) : ∃ q, Next R A E p q := by
  let φ := neg (exP fun y => conj (app 1 0 y) (mem y 2))
  let σ := fun i : ℕ => if i = 1 then E else p
  obtain ⟨q,hq⟩ := Z.separate (φ 3) σ A
  refine ⟨q,fun x => ?_⟩
  rw [hq]
  simp (disch := omega) only [φ,neg_eval,exP_eval,conj_eval,app_eval,mem_eval,assign_same,
    assign_lt]
  rfl

theorem Next.unique (l : Next R A E p q) {q' : D} (r : Next R A E p q') : q = q' :=
  Z.ext _ _ fun x => (l x).trans (r x).symm

private theorem same_predecessor {j : D} (h : Successor R n m) (e : Successor R j m) :
    j = n := by
  rcases (h j).mp e.self with jn|rfl
  · rcases (e n).mp h.self with nj|eq
    · obtain ⟨t,ht⟩ := Z.pairing j n
      obtain ⟨x,hx,hmin⟩ := Z.foundation t ⟨j,(ht j).mpr (.inl rfl)⟩
      rcases (ht x).mp hx with rfl|rfl
      · exact (hmin _ nj ((ht _).mpr (.inr rfl))).elim
      exact (hmin _ jn ((ht _).mpr (.inl rfl))).elim
    exact eq.symm
  rfl

theorem Reach.previous (h : Reach R A E B m p) (sm : Successor R n m) :
    ∃ q, Reach R A E B n q ∧ Next R A E q p := by
  obtain ⟨g,hg,hp⟩ := h
  rcases hg _ _ hp with ⟨hm,_⟩|⟨j,q,hj,hq,step⟩
  · exact (hm _ sm.self).elim
  have e := same_predecessor Z sm hj
  subst j
  exact ⟨q,⟨g,hg,hq⟩,step⟩

theorem first (A E B : D) (hn : EmptySet R n) : Reach R A E B n B := by
  obtain ⟨t,ht⟩ := pair_exists Z n B
  obtain ⟨g,hg⟩ := Z.pairing t t
  refine ⟨g,?_,t,(hg t).mpr (.inl rfl),ht⟩
  rintro i p ⟨z,hz,e⟩
  have eq : z = t := ((hg z).mp hz).elim id id
  subst z
  obtain ⟨rfl,rfl⟩ := e.inj ht
  exact .inl ⟨hn,rfl⟩

theorem Reach.extend (h : Reach R A E B n p) (sm : Successor R n m)
    (step : Next R A E p q) : Reach R A E B m q := by
  obtain ⟨g,hg,hp⟩ := h
  obtain ⟨t,ht⟩ := pair_exists Z m q
  obtain ⟨u,hu⟩ := Z.pairing t t
  obtain ⟨v,hv⟩ := Z.pairing g u
  obtain ⟨f,hf⟩ := Z.union v
  have inc (i y : D) : App R g i y → App R f i y := by
    rintro ⟨z,hz,e⟩
    exact ⟨z,(hf z).mpr ⟨g,(hv _).mpr (.inl rfl),hz⟩,e⟩
  refine ⟨f,?_,t,(hf t).mpr ⟨u,(hv u).mpr (.inr rfl),(hu t).mpr (.inl rfl)⟩,ht⟩
  rintro i y ⟨z,hz,e⟩
  obtain ⟨w,hw,zw⟩ := (hf z).mp hz
  rcases (hv w).mp hw with rfl|rfl
  · rcases hg i y ⟨z,zw,e⟩ with start|⟨j,x,hj,hx,st⟩
    · exact .inl start
    exact .inr ⟨j,x,hj,inc j x hx,st⟩
  have eq : z = t := ((hu z).mp zw).elim id id
  subst z
  obtain ⟨rfl,rfl⟩ := e.inj ht
  exact .inr ⟨n,p,sm,inc n p hp,step⟩

def uniqueP (A E B n : ℕ) : Pred :=
  exP fun p => conj (reachP A E B n p)
    (allP fun q => imp (reachP A E B n q) (eqv q p))

/-- No recursive construction on external membership. In particular
the witnesses at nonstandard n are genuine sets of the model. -/
theorem total (ho : Omega R o) (A E B : D) :
    ∀ n, R n o → ∃! p, Reach R A E B n p := by
  let σ := fun i : ℕ => if i = 1 then A else if i = 2 then E else B
  refine internal_induction Z ho.1.1.1 (fun n => ∃! p, Reach R A E B n p)
    (uniqueP 1 2 3 0 4) σ ?_ ?_
  · intro n
    simp (disch := omega) only [uniqueP,exP_eval,conj_eval,reach_eval,allP_eval,
      imp_eval,eqv_eval,assign_lt,assign_same]
    rfl
  intro m hm ih
  rcases ho.cases hm with empty|⟨n,nm,sm⟩
  · exact ⟨B,first Z A E B empty,fun _ h => h.initial empty⟩
  obtain ⟨p,hp,uniq⟩ := ih n nm
  obtain ⟨q,hq⟩ := next_exists Z A E p
  refine ⟨q,hp.extend Z sm hq,fun r hr => ?_⟩
  obtain ⟨p',hp',hs⟩ := hr.previous Z sm
  rw [uniq p' hp'] at hs
  exact hs.unique Z hq

end Replay.Refutation.Hilbert.W.Iteration
