module

public import Cardinals.Triples.Statements
public import Cardinals.Triples.Words
public import Cardinals.Triples.Descent
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
# Internally coded words

A word is an arithmetic array read in order of application. Lengths, array
codes and indices are elements of the same PA model as the table. The
action is defined by primitive recursion there, even at nonstandard lengths.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def plan : PR.Blueprint 3 where
  zero := .mkSigma “z g w x. z = x”
  succ := .mkSigma “u z i g w x. ∃ a, !zgetDef a w i ∧ !opDef u g a z”

def evaluator : PR.Construction V plan where
  zero v := v 2
  succ v i z := op (v 0) (zget (v 1) i) z
  zero_defined := .mk fun v => by simp [plan]
  succ_defined := .mk fun v => by simp [plan]

def run (n g w x : V) : V := evaluator.result ![g,w,x] n

instance run_defined : 𝚺ᴬ₁-Function₄ (run : V → V → V → V → V) via plan.resultDef :=
  .mk fun v => by
    rw [evaluator.result_defined_iff]
    simp [run, Matrix.fun_eq_vec_three]

@[simp] theorem run_zero (g w x : V) : run 0 g w x = x :=
  evaluator.result_zero _

theorem run_succ (n g w x : V) :
    run (n + 1) g w x = op g (zget w n) (run n g w x) :=
  evaluator.result_succ _ _

instance run_definable : ℒₒᵣ-function₄[V] run :=
  FFL.FirstOrder.Defined.to_definable ⟨run_defined.df⟩

local instance : ℒₒᵣ-function₂[V] zget :=
  FFL.FirstOrder.Defined.to_definable ⟨zget_defined.df⟩

local instance : ℒₒᵣ-function₃[V] op :=
  FFL.FirstOrder.Defined.to_definable ⟨op_defined.df⟩

local instance : ℒₒᵣ-relation[V] (· ∈ ·) :=
  FFL.FirstOrder.Defined.to_definable ⟨bit_defined.df⟩

local instance (q : Bool) : ℒₒᵣ-relation₄[V] (cmp q) :=
  FFL.FirstOrder.Defined.to_definable ⟨(cmp_defined q).df⟩

local instance (q : Bool) : ℒₒᵣ-relation₄[V] (ties q) :=
  FFL.FirstOrder.Defined.to_definable ⟨(ties_defined q).df⟩

open Language

def ValidWord (s w n : V) : Prop := ∀ i < n, zget w i ∈ s

variable {q : Bool} {g e s w n x y : V}

theorem ValidWord.init (h : ValidWord s w (n+1)) : ValidWord s w n :=
  fun i hi => h i (hi.trans (lt_add_one n))

theorem ValidWord.last (h : ValidWord s w (n+1)) : zget w n ∈ s :=
  h n (lt_add_one n)

theorem word_definable (s w : V) : ℒₒᵣ-predicate (ValidWord s w) := by
  unfold ValidWord
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · infer_instance

theorem run_length (g w x : V) : ℒₒᵣ-function₁ (fun i => run i g w x) := by
  apply DefinableFunction₄.comp (F := run) <;> infer_instance

theorem closed (t : Valid q g e s) (h : ValidWord s w n) (hx : x ∈ s) :
    run n g w x ∈ s := by
  revert h
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    exact DefinableRel.comp (P := (· ∈ ·)) (run_length g w x) (.const _)
  case zero => simp [hx]
  case step n ih =>
    intro h
    rw [run_succ]
    exact (t.2.2.1 _ h.last _ (ih h.init)).1

theorem run_e (t : Valid q g e s) (h : ValidWord s w n) :
    run n g w e = e := by
  revert h
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    exact DefinableRel.comp (P := Eq) (run_length g w e) (.const _)
  case zero => simp
  case step n ih =>
    intro h
    rw [run_succ, ih h.init]
    exact (t.2.1 _ h.last).2.1.symm

theorem run_op (t : Valid q g e s) (h : ValidWord s w n) (hx : x ∈ s) (hy : y ∈ s) :
    run n g w (op g x y) = op g (run n g w x) (run n g w y) := by
  revert h
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    exact DefinableRel.comp (P := Eq) (run_length g w (op g x y))
      (DefinableFunction₃.comp (F := op) (.const _) (run_length g w x) (run_length g w y))
  case zero => simp
  case step n ih =>
    intro h
    rw [run_succ, run_succ, run_succ, ih h.init]
    exact (t.2.2.2 _ h.last _ (closed t h.init hx) _ (closed t h.init hy)).1

/-- Evaluation on the decoded carrier of the table. -/
def act (t : Valid q g e s) (h : ValidWord s w n) (x : Labels s) : Labels s :=
  ⟨run n g w x, closed t h x.property⟩

theorem act_end (t : Valid q g e s) (h : ValidWord s w n) : t.table.End (act t h) where
  map_e := Subtype.ext (run_e t h)
  map_op x y := Subtype.ext (run_op t h x.property y.property)

theorem extensive (t : Valid q g e s) (h : ValidWord s w n) (x : Labels s) :
    t.table.le x (act t h x) := by
  apply (t.rep.le _ _).mp
  change cmp q g e x (run n g w x)
  revert h
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    exact DefinableRel₄.comp (P := cmp q) (.const _) (.const _) (.const _) (run_length g w x)
  case zero =>
    intro _
    rw [run_zero]
    exact (t.rep.le x x).mpr (t.table.le_refl _)
  case step n ih =>
    intro h
    rw [run_succ]
    let z : Labels s := ⟨zget w n, h.last⟩
    have prev := (t.rep.le x (act t h.init x)).mp (ih h.init)
    exact (t.rep.le x (t.table.op z (act t h.init x))).mpr
      (t.table.le_trans prev (t.table.extensive _ _))

/-- Every letter is weakly above the specified level. -/
def Above (q : Bool) (g e w a n : V) : Prop := ∀ i < n, cmp q g e a (zget w i)

theorem above_definable (q : Bool) (g e w a : V) : ℒₒᵣ-predicate (Above q g e w a) := by
  unfold Above
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  · apply DefinableRel₄.comp (P := cmp q)
    · infer_instance
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem act_fix (t : Valid q g e s) (h : ValidWord s w n) {a : Labels s}
    (high : Above q g e w a n) : t.table.Fix (act t h) a := by
  intro x hx
  apply (t.rep.tied _ _).mp
  change ties q g e (run n g w x) x
  revert h high
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    apply Definable.imp (above_definable q g e w a)
    exact DefinableRel₄.comp (P := ties q) (.const _) (.const _) (run_length g w x) (.const _)
  case zero =>
    intro _ _
    rw [run_zero]
    exact (t.rep.tied x x).mpr (t.table.tie_refl _)
  case step n ih =>
    intro h high
    rw [run_succ]
    let z : Labels s := ⟨zget w n, h.last⟩
    have az := (t.rep.le a z).mp (high n (lt_add_one n))
    have prev := (t.rep.tied (act t h.init x) x).mp
      (ih h.init (fun i hi => high i (hi.trans (lt_add_one n))))
    exact (t.rep.tied (t.table.op z (act t h.init x)) x).mpr
      (t.table.tie_trans ((t.table.left_end z).tie prev) (t.table.left_fix az x hx))

/-- A word sends each input at least as high as any single letter does. -/
theorem letter_le (t : Valid q g e s) (h : ValidWord s w n) (x : Labels s)
    {i : V} (hi : i < n) :
    t.table.le (t.table.op ⟨zget w i, h i hi⟩ x) (act t h x) := by
  apply (t.rep.le _ _).mp
  change cmp q g e (op g (zget w i) x) (run n g w x)
  revert h hi
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    · exact DefinableRel₄.comp (P := cmp q) (.const _) (.const _) (.const _) (run_length g w x)
  case zero => simp
  case step n ih =>
    intro h hi
    rw [run_succ]
    let b : Labels s := ⟨zget w n, h.last⟩
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hlt | rfl
    · let a : Labels s := ⟨zget w i, h.init i hlt⟩
      have prev := (t.rep.le (t.table.op a x) (act t h.init x)).mp (ih h.init hlt)
      exact (t.rep.le (t.table.op a x) (t.table.op b (act t h.init x))).mpr
        (t.table.le_trans prev (t.table.extensive _ _))
    · exact (t.rep.le (t.table.op b x) (t.table.op b (act t h.init x))).mpr
        ((t.table.left_end b).le (extensive t h.init x))

theorem act_fix_iff (t : Valid q g e s) (h : ValidWord s w n) (a : Labels s) :
    t.table.Fix (act t h) a ↔ Above q g e w a n := by
  refine ⟨?_, act_fix t h⟩
  intro fix i hi
  let z : Labels s := ⟨zget w i, h i hi⟩
  apply (t.rep.le a z).mpr
  by_contra low
  exact t.table.raise (t.table.le_refl z) (t.table.ne_of_lt low)
    (t.table.le_trans (letter_le t h z hi) (fix z low).1)

instance run_sigma : 𝚺ᴬ₁-Function₄[V] run := run_defined.to_definable

/-- Existence of the internal array obtained by applying one word to
every letter of another. -/
theorem map_letters (g u m w n : V) :
    ∃ v : V, ∀ i < n, zget v i = run m g u (zget w i) := by
  have d : 𝚺ᴬ₁-Relation (fun i y => y = run m g u (zget w i)) := by
    apply Bounding.HierarchySymbol.DefinableRel.comp (P := Eq) inferInstance
    · simp
    · apply Bounding.HierarchySymbol.DefinableFunction₄.comp (F := run)
      · simp
      · simp
      · simp
      · apply Bounding.HierarchySymbol.DefinableFunction₂.comp (F := zget) <;> simp
  obtain ⟨v,hv,dom,good⟩ := sigmaOne_skolem d (s := under n) (fun _ _ => ⟨_, rfl⟩)
  exact ⟨v, fun _ hi => good _ _ (hv.zget_mem (by simpa [dom] using hi))⟩

variable {u m v : V}

/-- The pointwise image of the spelling commutes with evaluation, in the
sense of the word transport identity. -/
theorem run_map (t : Valid q g e s) (hu : ValidWord s u m) (hw : ValidWord s w n)
    (hv : ∀ i < n, zget v i = run m g u (zget w i)) (hx : x ∈ s) :
    run n g v (run m g u x) = run m g u (run n g w x) := by
  revert hw hv
  induction n using Descent.induction
  · apply Definable.imp (word_definable s w)
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      · apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        · apply DefinableFunction₄.comp (F := run)
          · infer_instance
          · infer_instance
          · infer_instance
          · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · exact DefinableRel.comp (P := Eq) (run_length g v (run m g u x))
        (DefinableFunction₄.comp (F := run) (.const _) (.const _) (.const _) (run_length g w x))
  case zero => simp
  case step n ih =>
    intro hw hv
    rw [run_succ, run_succ, ih hw.init (fun i hi => hv i (hi.trans (lt_add_one n))),
      hv n (lt_add_one n), run_op t hu hw.last (closed t hw.init hx)]

/-- Transport of an internal word through another internal word.
The transported spelling keeps its original, possibly nonstandard length. -/
theorem transport (t : Valid q g e s) (hu : ValidWord s u m) (hw : ValidWord s w n)
    {a : Labels s} (fix : t.table.Fix (act t hw) a) :
    ∃ v, ∃ hv : ValidWord s v n, t.table.Fix (act t hv) (act t hu a) ∧
      ∀ x, act t hv (act t hu x) = act t hu (act t hw x) := by
  obtain ⟨v,letters⟩ := map_letters g u m w n
  have hv : ValidWord s v n := by
    intro i hi
    rw [letters i hi]
    exact closed t hu (hw i hi)
  refine ⟨v, hv, act_fix t hv ?_, fun x => Subtype.ext (run_map t hu hw letters x.property)⟩
  intro i hi
  rw [letters i hi]
  let z : Labels s := ⟨zget w i, hw i hi⟩
  have high := (t.rep.le a z).mp ((act_fix_iff t hw a).mp fix i hi)
  exact (t.rep.le (act t hu a) (act t hu z)).mpr ((act_end t hu).le high)

/-- Evaluation splits at any internal index. Only the suffix must agree with
the second array. -/
theorem run_split (g x : V) (match' : ∀ i < n, zget v (m + i) = zget w i) :
    run (m + n) g v x = run n g w (run m g v x) := by
  revert match'
  induction n using Descent.induction
  · apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      · apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₂.comp (F := zget)
          · infer_instance
          · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₄.comp (F := run)
        · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
        · infer_instance
        · infer_instance
        · infer_instance
      · exact run_length _ _ _
  case zero => simp
  case step n ih =>
    intro match'
    rw [← add_assoc, run_succ, run_succ, match' n (lt_add_one n),
      ih (fun i hi => match' i (hi.trans (lt_add_one n)))]

theorem append_letters (u m w n : V) :
    ∃ v : V, (∀ i < m, zget v i = zget u i) ∧
      (∀ i < n, zget v (m + i) = zget w i) := by
  let P := fun i y => (i < m ∧ y = zget u i) ∨ ∃ j, i = m + j ∧ y = zget w j
  have d : 𝚺ᴬ₁-Relation P := by unfold P; definability
  have ok (i : V) : ∃ y, P i y := by
    rcases lt_or_ge i m with h | h
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
      exact ⟨_, .inr ⟨j, rfl, rfl⟩⟩
  obtain ⟨v,hv,dom,good⟩ := sigmaOne_skolem d (s := under (m + n)) (fun i _ => ok i)
  have get (i : V) (hi : i < m + n) : P i (zget v i) :=
    good _ _ (hv.zget_mem (by simpa [dom] using hi))
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    rcases get i (lt_of_lt_of_le hi le_self_add) with h | ⟨j, rfl, _⟩
    · exact h.2
    · exact (not_lt_of_ge le_self_add hi).elim
  · intro i hi
    rcases get (m + i) (add_lt_add_right hi m) with h | ⟨j, e, hj⟩
    · exact (not_lt_of_ge le_self_add h.1).elim
    · simpa only [add_left_cancel e] using hj

/-- Composition is witnessed by an internal word of the sum length. -/
theorem comp (t : Valid q g e s) (hu : ValidWord s u m) (hw : ValidWord s w n) :
    ∃ v, ∃ hv : ValidWord s v (m + n), act t hv = act t hw ∘ act t hu := by
  obtain ⟨v,first,last⟩ := append_letters u m w n
  have hv : ValidWord s v (m + n) := by
    intro i hi
    rcases lt_or_ge i m with h | h
    · rw [first _ h]
      exact hu i h
    · obtain ⟨j,rfl⟩ := le_iff_exists_add.mp h
      have hj := lt_of_add_lt_add_left hi
      rw [last _ hj]
      exact hw j hj
  refine ⟨v, hv, ?_⟩
  funext x
  apply Subtype.ext
  change run (m + n) g v x = run n g w (run m g u x)
  have fst : run m g v x = run m g u x := by
    simpa using run_split (v := v) (w := u) (m := 0) (n := m) g x
      (by simpa using first)
  rw [run_split g _ last, fst]

theorem empty (t : Valid q g e s) :
    ∃ v, ∃ hv : ValidWord s v 0, act t hv = id := by
  refine ⟨0, by simp [ValidWord], ?_⟩
  funext x
  exact Subtype.ext (run_zero g 0 x)

theorem single (t : Valid q g e s) (x : Labels s) :
    ∃ v, ∃ hv : ValidWord s v 1, act t hv = t.table.op x := by
  have d : 𝚺ᴬ₁-Relation (fun _ y : V => y = x.val) := by definability
  obtain ⟨v,hv,dom,good⟩ := sigmaOne_skolem d (s := under 1) (fun _ _ => ⟨_, rfl⟩)
  have get (i : V) (hi : i < 1) : zget v i = x :=
    good _ _ (hv.zget_mem (by simpa [dom] using hi))
  refine ⟨v, fun i hi => (get i hi).symm ▸ x.property, ?_⟩
  funext y
  apply Subtype.ext
  change run 1 g v y = op g x y
  simpa only [zero_add, run_zero, get 0 _root_.zero_lt_one] using run_succ 0 g v y

/-- The old finite spelling calculus embeds in the internal one. -/
theorem of_word (t : Valid q g e s) {f : Labels s → Labels s} (h : t.table.Word f) :
    ∃ n w, ∃ hw : ValidWord s w n, act t hw = f := by
  induction h with
  | nil => exact ⟨0, empty t⟩
  | cons x _ ih =>
    obtain ⟨m,u,hu,rfl⟩ := ih
    obtain ⟨w,hw,ew⟩ := single t x
    obtain ⟨v,hv,ev⟩ := comp t hu hw
    exact ⟨m+1,v,hv, by rw [ev, ew]⟩

end Cardinals.Triples.Code.Internal
end
