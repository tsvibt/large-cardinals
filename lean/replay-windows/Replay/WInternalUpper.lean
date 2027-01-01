module
public import Replay.WMeasurables

@[expose] public section

/-! Two internal statements for the upper bound. Both work in arbitrary
models. The second is an induction rule for a definable hierarchy,
not an assertion that the representation theorems have been internalized. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

def measureP (k U : ℕ) : Pred :=
  let sub := allP fun x => imp (mem x U) (subset x k)
  let high := allP fun x => imp (mem x U) (allP fun i => imp (mem i k)
    (exP fun y => conj (mem y x) (mem i y)))
  let chooseSide := allP fun x => allP fun y => imp (subset x k) (imp (subset y k)
    (imp (allP fun z => imp (mem z k) (disj (mem z x) (mem z y)))
      (disj (mem x U) (mem y U))))
  let complete := allP fun i => imp (mem i k) (allP fun f => imp (funTo f i U)
    (allP fun x => imp (subset x k) (imp (allP fun z => imp (mem z k)
      (imp (allP fun b => imp (mem b i)
        (exP fun y => conj (app f b y) (mem z y))) (mem z x))) (mem x U))))
  conj sub (conj (mem k U) (conj high (conj chooseSide complete)))

def measurableP (k : ℕ) : Pred :=
  conj (card k) (conj (exP fun o => conj (omega o) (mem o k)) (exP (measureP k)))

def supplied : Form :=
  exP (fun o => exP fun f => conj (omega o) (conj (sequenceP o f)
    (allP fun i => imp (mem i o) (exP fun k => conj (measurableP k)
      (allP fun j => imp (disj (mem j i) (eqv j i))
        (exP fun a => conj (app f j a) (conj (woodin a) (mem a k)))))))) 0

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

set_option maxHeartbeats 800000 in
theorem measureP_eval {k U n : ℕ} (hk : k < n) (hu : U < n) :
    (measureP k U n).eval R s ↔ Measure R (s k) (s U) := by
  simp (disch := omega) only [measureP,conj_eval,mem_eval,allP_eval,imp_eval,subset_eval,
    exP_eval,disj_eval,funTo_eval,app_eval,assign_same,assign_lt]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  exact fun h => ⟨h.subsets,h.whole,h.unbounded,h.decides,h.complete⟩

theorem measurableP_eval {k n : ℕ} (hk : k < n) :
    (measurableP k n).eval R s ↔ Measurable R (s k) := by
  simp (disch := omega) only [measurableP,Measurable,conj_eval,card_eval,exP_eval,
    omega_eval,mem_eval,measureP_eval,assign_same,assign_lt]

theorem supplied_scope : supplied.inScope 0 = true := by decide +kernel

theorem supplied_eval :
    supplied.eval R s ↔ ∃ o f, Omega R o ∧ Sequence R o f ∧
      ∀ i, R i o → ∃ k, Measurable R k ∧
        ∀ j, R j i ∨ j = i → ∃ a, App R f j a ∧ Woodin R a ∧ R a k := by
  simp (disch := omega) only [supplied,exP_eval,conj_eval,omega_eval,sequenceP_eval,
    allP_eval,imp_eval,mem_eval,measurableP_eval,disj_eval,eqv_eval,app_eval,woodin_eval,
    assign_same,assign_lt]

theorem internal_resources [Nonempty D] (h : Models R omegaAxioms) :
    supplied.eval R s :=
  (supplied_eval R s).mpr (resources h)

/-- Adding the measurable requirement at every initial segment does
not change the class of models, even when omega is nonstandard. -/
theorem supplied_models [Nonempty D] :
    Models R (Sets.nonlogical [supplied]) ↔ Models R omegaAxioms := by
  constructor
  · intro h
    obtain ⟨Z,hf⟩ := (Sets.models_nonlogical R [supplied]).mp h
    let σ : ℕ → D := fun _ => Classical.arbitrary D
    obtain ⟨o,f,ho,seq,_⟩ := (supplied_eval R σ).mp (hf supplied (by simp) σ)
    exact (omega_models R).mpr ⟨Z,o,ho,f,seq⟩
  intro h
  refine (Sets.models_nonlogical R [supplied]).mpr ⟨((omega_models R).mp h).1,?_⟩
  intro p hp σ
  obtain rfl := List.mem_singleton.mp hp
  exact internal_resources R σ h

variable {R} {o x : D}

theorem Omega.cases (ho : Omega R o) (hx : R x o) :
    EmptySet R x ∨ ∃ y, R y x ∧ Successor R y x := by
  by_cases h : EmptySet R x
  · exact .inl h
  right
  have ox := ho.1.1.mem hx
  have notLimit := ho.2 x hx
  have maximal : ∃ y, R y x ∧ ¬∃ z, R z x ∧ R y z := by
    by_contra bad
    apply notLimit
    exact ⟨ox,h,fun y hy => Classical.byContradiction fun hn => bad ⟨y,hy,hn⟩⟩
  obtain ⟨y,hy,top⟩ := maximal
  refine ⟨y,hy,fun z => ⟨fun hz => ?_,?_⟩⟩
  · rcases (ox.2 _ hz).2 _ hy with a|e|a
    · exact .inl a
    · exact .inr e
    exact (top ⟨z,hz,a⟩).elim
  rintro (a|rfl)
  · exact ox.1 _ hy _ a
  exact hy

/-- If the property at depth n is definable, every internal depth
is reached using just a measurable base case and a single-step rule.
The induction invariant is simultaneous over the whole sequence.

Slots 0,1,2,3,4 stand for n, the sequence, omega, its index and the
cardinal at that index. Higher slots are available for parameters. -/
theorem climb {f : D} (Z : Sets.Axioms R) (ho : Omega R o) (hf : Sequence R o f)
    (P : D → D → Prop) (p : Form) (env : ℕ → D) (ef : env 1 = f) (eo : env 2 = o)
    (meaning : ∀ n i a,
      p.eval R (assign (assign (assign env 0 n) 3 i) 4 a) ↔ P n a)
    (base : ∀ z, EmptySet R z → ∀ a k, R a k → Measurable R k → P z a)
    (step : ∀ n, R n o → ∀ m, Successor R n m → ∀ a b,
      Woodin R a → R a b → P n b → P m a) :
    ∀ n, R n o → ∀ i, R i o → ∀ a, App R f i a → P n a := by
  let inv := allP fun i => imp (mem i 2) (allP fun a => imp (app 1 i a) (fun _ => p))
  let Q := fun n => ∀ i, R i o → ∀ a, App R f i a → P n a
  refine internal_induction Z ho.1.1.1 Q (inv 3) env ?_ ?_
  · intro n
    have e1 : assign env 0 n 1 = f := ef
    have e2 : assign env 0 n 2 = o := eo
    simp (disch := omega) only [Q,inv,allP_eval,imp_eval,mem_eval,app_eval,assign_lt,
      assign_same,meaning,e1,e2]
  intro n hn ih i hi a ha
  obtain ⟨j,hj,ij⟩ := ho.1.2.2 i hi
  obtain ⟨b,hb,_⟩ := hf.1.2 j hj
  have ab := hf.2.1 i j ij a ha b hb
  rcases ho.cases hn with empty|⟨m,mn,sm⟩
  · obtain ⟨k,ak,_,mk⟩ := (hf.2.2 j b hb).measurable_above Z ab
    exact base n empty a k ak mk
  exact step m (ho.1.1.1 _ hn _ mn) n sm a b (hf.2.2 i a ha) ab (ih m mn j hj b hb)

end Replay.Refutation.Hilbert.W
