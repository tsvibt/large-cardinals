module
public import Replay.WProjectionRun

@[expose] public section

/-! Uniform depth calculation inside the set language. The two
relations L and H are parameters, so the statement does not assume
the existence of a set coding all classes in an unbounded universe.
Only their behavior along the given sequence matters. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.Iteration

def allAtP (A E B f L n : ℕ) : Pred :=
  allP fun i => allP fun d => imp (app f i d)
    (allP fun p => imp (reachP A E B n p) (app L d p))

/-- L(d,p) says the projection of p is weakly homogeneous at d.
H(d,p) says p is homogeneous at d. These are relations of pairs,
not necessarily functions. Both are bounded using the sequence. -/
def rulesP (A E B f L H : ℕ) : Pred :=
  let start := allP fun i => allP fun d => imp (app f i d)
    (allP fun k => imp (mem d k) (imp (measurableP k) (app L d B)))
  let flip := allP fun d => imp (woodin d) (allP fun p => imp (app L d p)
    (allP fun q => imp (nextP A E p q)
      (allP fun a => imp (mem a d) (app H a q))))
  let forget := allP fun a => allP fun p => imp (app H a p) (app L a p)
  conj start (conj flip forget)

def outputP (A E B o f L H : ℕ) : Pred :=
  allP fun n => imp (mem n o)
    (conj (uniqueP A E B n) (conj (allAtP A E B f L n)
      (allP fun m => imp (successor n m) (allAtP A E B f H m))))

def propagateP (o f : ℕ) : Pred :=
  allP fun A => allP fun E => allP fun B => allP fun L => allP fun H =>
    imp (rulesP A E B f L H) (outputP A E B o f L H)

def uniform : Form :=
  exP (fun o => exP fun f =>
    conj (omega o) (conj (sequenceP o f) (propagateP o f))) 0

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

def AllAt (A E B f L n : D) : Prop :=
  ∀ i d, App R f i d → ∀ p, Reach R A E B n p → App R L d p

def Rules (A E B f L H : D) : Prop :=
  (∀ i d, App R f i d → ∀ k, R d k → Measurable R k → App R L d B) ∧
  (∀ d, Woodin R d → ∀ p, App R L d p → ∀ q, Next R A E p q →
    ∀ a, R a d → App R H a q) ∧
  (∀ a p, App R H a p → App R L a p)

def Output (A E B o f L H : D) : Prop :=
  ∀ n, R n o → (∃! p, Reach R A E B n p) ∧ AllAt R A E B f L n ∧
    ∀ m, Successor R n m → AllAt R A E B f H m

theorem allAt_eval {A E B f L n t : ℕ} (ha : A < t) (he : E < t) (hb : B < t)
    (hf : f < t) (hl : L < t) (hn : n < t) :
    (allAtP A E B f L n t).eval R s ↔ AllAt R (s A) (s E) (s B) (s f) (s L) (s n) := by
  simp (disch := omega) only [allAtP,AllAt,allP_eval,app_eval,imp_eval,reach_eval,
    assign_same,assign_lt]

theorem unique_eval {A E B n t : ℕ} (ha : A < t) (he : E < t) (hb : B < t)
    (hn : n < t) :
    (uniqueP A E B n t).eval R s ↔ ∃! p, Reach R (s A) (s E) (s B) (s n) p := by
  simp (disch := omega) only [uniqueP,ExistsUnique,exP_eval,conj_eval,allP_eval,
    reach_eval,imp_eval,eqv_eval,assign_same,assign_lt]

set_option maxHeartbeats 800000 in
theorem rules_eval {A E B f L H t : ℕ} (ha : A < t) (he : E < t) (hb : B < t)
    (hf : f < t) (hl : L < t) (hh : H < t) :
    (rulesP A E B f L H t).eval R s ↔ Rules R (s A) (s E) (s B) (s f) (s L) (s H) := by
  simp (disch := omega) only [rulesP,Rules,conj_eval,allP_eval,imp_eval,app_eval,
    mem_eval,measurableP_eval,woodin_eval,next_eval,assign_same,assign_lt]

theorem output_eval {A E B o f L H t : ℕ} (ha : A < t) (he : E < t) (hb : B < t)
    (ho : o < t) (hf : f < t) (hl : L < t) (hh : H < t) :
    (outputP A E B o f L H t).eval R s ↔
      Output R (s A) (s E) (s B) (s o) (s f) (s L) (s H) := by
  simp (disch := omega) only [outputP,Output,allP_eval,imp_eval,mem_eval,conj_eval,
    unique_eval,allAt_eval,successor_eval,assign_same,assign_lt]

set_option maxHeartbeats 800000 in
theorem uniform_eval :
    uniform.eval R s ↔ ∃ o f, Omega R o ∧ Sequence R o f ∧
      ∀ A E B L H, Rules R A E B f L H → Output R A E B o f L H := by
  simp (disch := omega) only [uniform,propagateP,exP_eval,conj_eval,omega_eval,
    sequenceP_eval,allP_eval,imp_eval,rules_eval,output_eval,assign_same,assign_lt]

theorem uniform_scope : uniform.inScope 0 = true := by decide +kernel

variable {R} {A E B o f L H n m : D}

theorem higher (ho : Omega R o) (hf : Sequence R o f) {i d : D} (h : App R f i d) :
    ∃ j b, App R f j b ∧ R d b ∧ Woodin R b := by
  obtain ⟨j,hj,ij⟩ := ho.1.2.2 _ (hf.1.dom h)
  obtain ⟨b,hb,_⟩ := hf.1.2 _ hj
  exact ⟨j,b,hb,hf.2.1 _ _ ij _ h _ hb,hf.2.2 j b hb⟩

/-- Apply one flip at a strictly higher entry. It is essential that
the induction hypothesis works simultaneously at every entry. -/
theorem Rules.advance (r : Rules R A E B f L H) (Z : Sets.Axioms R)
    (ho : Omega R o) (hf : Sequence R o f) (sm : Successor R n m)
    (ih : AllAt R A E B f L n) : AllAt R A E B f H m := by
  intro i d h p hp
  obtain ⟨j,b,hb,db,w⟩ := higher ho hf h
  obtain ⟨q,hq,e⟩ := hp.previous Z sm
  exact r.2.1 b w q (ih j b hb q hq) p e d db

theorem propagate (Z : Sets.Axioms R) (ho : Omega R o) (hf : Sequence R o f)
    (r : Rules R A E B f L H) : Output R A E B o f L H := by
  let σ := fun i : ℕ => if i = 1 then A else if i = 2 then E else
    if i = 3 then B else if i = 4 then f else L
  have all : ∀ n, R n o → AllAt R A E B f L n := by
    refine internal_induction Z ho.1.1.1 (AllAt R A E B f L)
      (allAtP 1 2 3 4 5 0 6) σ ?_ ?_
    · intro i
      simp (disch := omega) only [allAt_eval,assign_same]
      rfl
    intro j hj ih i d hd p hp
    rcases ho.cases hj with empty|⟨l,lj,sl⟩
    · obtain ⟨_,_,_,db,w⟩ := higher ho hf hd
      obtain ⟨k,dk,_,mk⟩ := w.measurable_above Z db
      rw [hp.initial empty]
      exact r.1 i d hd k dk mk
    exact r.2.2 d p (r.advance Z ho hf sl (ih l lj) i d hd p hp)
  exact fun n hn => ⟨total Z ho A E B n hn,all n hn,
    fun _ sm => r.advance Z ho hf sm (all n hn)⟩

theorem internal_levels [Nonempty D] (h : Models R omegaAxioms) : uniform.eval R s := by
  obtain ⟨Z,o,ho,f,hf⟩ := (omega_models R).mp h
  exact (uniform_eval R s).mpr ⟨o,f,ho,hf,fun _ _ _ _ _ => propagate Z ho hf⟩

/-- Equivalence of classes of models, including ill-founded ones.
The added clause is an implication about codes, not their existence. -/
theorem uniform_models [Nonempty D] :
    Models R (Sets.nonlogical [uniform]) ↔ Models R omegaAxioms := by
  constructor
  · intro h
    obtain ⟨Z,hf⟩ := (Sets.models_nonlogical R [uniform]).mp h
    let σ : ℕ → D := fun _ => Classical.arbitrary D
    obtain ⟨o,f,ho,seq,_⟩ := (uniform_eval R σ).mp (hf uniform (by simp) σ)
    exact (omega_models R).mpr ⟨Z,o,ho,f,seq⟩
  intro h
  refine (Sets.models_nonlogical R [uniform]).mpr ⟨((omega_models R).mp h).1,?_⟩
  intro p hp σ
  obtain rfl := List.mem_singleton.mp hp
  exact internal_levels σ h

end Replay.Refutation.Hilbert.W.Iteration
