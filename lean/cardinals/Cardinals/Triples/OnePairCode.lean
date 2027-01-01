module

public import Cardinals.Triples.OnePairReading

/-!
# Arithmetic of the one-pair reading

Quantify over internal word lengths and arrays, including for the
composite. In this module the table, tests, comparison and cutoff are
fixed. The two saved columns, parameters, query and input vary.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}
    {L K : Slots t b} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

open IsMapping

def coded (R : Comparison K) (low : RankTest K 1) (N : RankTest (L.prod K) r)
    (a : Labels s) (O D p T u : V) : Prop :=
  ∃ n w, Allowed t b n w ∧
    (∀ i < n, cmp q g e a (zget w i)) ∧
    (∀ i ≤ 1, ties q g e (run n g w (coord t O i)) (coord t T i)) ∧
    (¬cmp q g e (coord t T (1+1)) (run n g w (coord t D r))) ∧
    ∀ m j k c, Allowed t b m j → Allowed t b k c →
      (∀ i ∈ s, run k g c i = run m g j (run n g w i)) →
      (¬run m g j (coord t T (1+1)) = e) →
      ∀ X, Column t r X →
        (∀ i ≤ r, ties q g e (run k g c (coord t D i)) (coord t X i)) →
        cmp q g e (run m g j (coord t T 0)) (coord t X 0) →
        ∀ z, K.valid (coord t X 0) z → low.holds X z →
          R.rel (coord t X 0) (K.send m j (coord t T 0) (coord t X 0) u) z →
          ¬N.holds X ⟪L.send k c (coord t O 0) (coord t X 0) p,z⟫

theorem read_iff_coded :
    Read R low N a O D p T u ↔ coded R low N a O D p T u := by
  constructor
  · rintro ⟨w,fix,loc,cap,test⟩
    refine ⟨w.length,w.code,w.allowed,(act_fix_iff t w.allowed.1 a).mp fix,
      fun i hi => (t.rep.tied (w.fn (point t O i)) (point t T i)).mpr (loc i hi),
      fun le => cap ((t.rep.le (point t T (1+1)) (w.fn (point t D r))).mp le),?_⟩
    intro m j k c hj hc eq live X col sent reach z hz good rel opp
    let f : Action t b := ⟨m,j,hj⟩
    let d : Action t b := ⟨k,c,hc⟩
    have law : d.fn = f.fn ∘ w.fn := funext fun x => Subtype.ext (eq _ x.property)
    exact test f d law (fun h => live (congrArg Subtype.val h)) X col
      (fun i hi => (t.rep.tied (d.fn (point t D i)) (point t X i)).mp (sent i hi))
      ((t.rep.le (f.fn (point t T 0)) (point t X 0)).mp reach) z hz good rel opp
  rintro ⟨n,w,hw,fix,loc,cap,test⟩
  let d : Action t b := ⟨n,w,hw⟩
  refine ⟨d,act_fix t hw.1 fix,fun i hi =>
    (t.rep.tied (d.fn (point t O i)) (point t T i)).mp (loc i hi),
    fun le => cap ((t.rep.le (point t T (1+1)) (d.fn (point t D r))).mpr le),?_⟩
  intro j c law live X col sent reach z hz good rel opp
  exact test j.length j.code c.length c.code j.allowed c.allowed
    (fun i hi => congrArg Subtype.val (congrFun law ⟨i,hi⟩)) (fun h => live (Subtype.ext h))
    X col (fun i hi => (t.rep.tied (c.fn (point t D i)) (point t X i)).mpr (sent i hi))
    ((t.rep.le (j.fn (point t T 0)) (point t X 0)).mpr reach) z hz good rel opp

set_option maxHeartbeats 1600000 in
theorem read_arith (dr : ℒₒᵣ-relation₃ R.rel) (low : RankTest K 1)
    (N : RankTest (L.prod K) r) (a : Labels s) :
    ℒₒᵣ-relation₅ (Read R low N a) := by
  have hk := K.defined
  have ks := K.send_defined
  have ls := L.send_defined
  have dh := low.defined
  have dn := N.defined
  have d : ℒₒᵣ-relation₅ (coded R low N a) := by
    unfold coded
    iterate 2 apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    iterate 4 apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₄.comp (F := run) <;> infer_instance
      apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₄.comp (F := run) <;> infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Column t) <;> infer_instance
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := K.valid)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := low.holds) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := R.rel)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₅.comp (F := K.send)
        · infer_instance
        · infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
        infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := N.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₅.comp (F := L.send)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    infer_instance
  exact d.of_iff fun _ => read_iff_coded

end Cardinals.Triples.Code.Internal.OnePair
end
