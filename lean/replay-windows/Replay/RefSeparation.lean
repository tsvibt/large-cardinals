module
public import Replay.RefTemplate

@[expose] public section

/-! Separation and Collection with arbitrary parameters. Slots 0 and
1 denote x and y. Universal closure of the hole at slots 2 and 3
prevents accidental capture by the domain and the collecting set.
A uniform renaming recovers every ordinary instance. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Schemas

def neg (p : Template) : Template := .imp p .bot
def both (p q : Template) : Template := neg (.imp p (neg q))
def equiv (p q : Template) : Template := both (.imp p q) (.imp q p)
def someAt (i : ℕ) (p : Template) : Template := neg (.all i (neg p))
def body : Template := .all 2 (.all 3 .hole)

/-- For every a there is a b containing exactly the x in a satisfying
the predicate. Slot 1 remains available as a parameter here. -/
def separation : Template :=
  .all 2 (someAt 3 (.all 0 (equiv (.mem 0 3) (both (.mem 0 2) body))))

/-- If witnesses exist for all x in a, one set b contains a witness
for each of them. -/
def collection : Template :=
  .all 2 (.imp (.all 0 (.imp (.mem 0 2) (someAt 1 body)))
    (someAt 3 (.all 0 (.imp (.mem 0 2) (someAt 1 (both (.mem 1 3) body))))))

variable {D : Type} (R : D → D → Prop) (s : ℕ → D) (f : Form)

theorem both_eval (p q : Template) :
    ((both p q).fill f).eval R s ↔ (p.fill f).eval R s ∧ (q.fill f).eval R s := by
  simp only [both,neg,Template.fill,Form.eval]
  tauto

theorem equiv_eval (p q : Template) :
    ((equiv p q).fill f).eval R s ↔ ((p.fill f).eval R s ↔ (q.fill f).eval R s) := by
  rw [equiv,both_eval]
  exact iff_iff_implies_and_implies.symm

theorem someAt_eval (i : ℕ) (p : Template) :
    ((someAt i p).fill f).eval R s ↔ ∃ x, (p.fill f).eval R (assign s i x) := by
  simp [someAt,neg,Template.fill,Form.eval]

private theorem same (i : ℕ) (x : D) : assign s i x i = x := by simp [assign]

private theorem erase (a b : D) (i : ℕ) (h : i ≠ 2) (k : i ≠ 3) :
    assign (assign s 2 a) 3 b i = s i := by simp [assign,h,k]

/-- Writing at the two reserved slots before testing the body is
irrelevant. Other slots, including both argument slots, must agree. -/
theorem body_congr (t : ℕ → D) (h : ∀ i, i ≠ 2 → i ≠ 3 → s i = t i) :
    (body.fill f).eval R s ↔ (body.fill f).eval R t := by
  simp only [body,Template.fill,Form.eval]
  refine forall_congr' fun u => forall_congr' fun v => ?_
  have e : assign (assign s 2 u) 3 v = assign (assign t 2 u) 3 v := by
    funext i
    by_cases hi : i = 3
    · subst i
      rw [same,same]
    by_cases hj : i = 2
    · subst i
      simp [assign]
    rw [erase _ _ _ _ hj hi,erase _ _ _ _ hj hi,h i hj hi]
  rw [e]

private theorem sepBody (a b x : D) :
    (body.fill f).eval R (assign (assign (assign s 2 a) 3 b) 0 x) ↔
      ∀ u v, f.eval R (assign (assign (assign s 0 x) 2 u) 3 v) := by
  apply body_congr R _ f (assign s 0 x)
  intro i h k
  simp [assign,h,k]

private theorem collLeft (a x y : D) :
    (body.fill f).eval R (assign (assign (assign s 2 a) 0 x) 1 y) ↔
      ∀ u v, f.eval R (assign (assign (assign (assign s 0 x) 1 y) 2 u) 3 v) := by
  apply body_congr R _ f (assign (assign s 0 x) 1 y)
  intro i h _
  simp [assign,h]

private theorem collRight (a b x y : D) :
    (body.fill f).eval R (assign (assign (assign (assign s 2 a) 3 b) 0 x) 1 y) ↔
      ∀ u v, f.eval R (assign (assign (assign (assign s 0 x) 1 y) 2 u) 3 v) := by
  apply body_congr R _ f (assign (assign s 0 x) 1 y)
  intro i h k
  simp [assign,h,k]

theorem separation_eval :
    (separation.fill f).eval R s ↔
      ∀ a, ∃ b, ∀ x, R x b ↔ R x a ∧
        ∀ u v, f.eval R (assign (assign (assign s 0 x) 2 u) 3 v) := by
  simp only [separation,Template.fill,Form.eval,someAt_eval,equiv_eval,both_eval,sepBody]
  simp [assign]

theorem collection_eval :
    (collection.fill f).eval R s ↔
      ∀ a, (∀ x, R x a → ∃ y, ∀ u v,
        f.eval R (assign (assign (assign (assign s 0 x) 1 y) 2 u) 3 v)) →
      ∃ b, ∀ x, R x a → ∃ y, R y b ∧ ∀ u v,
        f.eval R (assign (assign (assign (assign s 0 x) 1 y) 2 u) 3 v) := by
  simp only [collection,Template.fill,Form.eval,someAt_eval,both_eval,collLeft,collRight]
  simp [assign]

/-- Move every name at least two up two places, uniformly for free and
bound occurrences. The first two names still supply x and y. -/
def slot (i : ℕ) : ℕ := if i < 2 then i else i+2

def move : Form → Form
  | .bot => .bot
  | .mem i j => .mem (slot i) (slot j)
  | .eq i j => .eq (slot i) (slot j)
  | .imp p q => .imp (move p) (move q)
  | .all i p => .all (slot i) (move p)

private theorem shifted (i : ℕ) (x : D) :
    (fun j => assign s (slot i) x (slot j)) = assign (fun j => s (slot j)) i x := by
  funext j
  have e : slot j = slot i ↔ j = i := by unfold slot; split_ifs <;> omega
  simp [assign,e]

theorem move_eval :
    (move f).eval R s ↔ f.eval R (fun i => s (slot i)) := by
  induction f generalizing s with
  | bot | mem | eq => rfl
  | imp p q hp hq => simp only [move,Form.eval,hp,hq]
  | all i p hp =>
    simp only [move,Form.eval,hp]
    exact forall_congr' fun x => by rw [shifted]

/-- Supply all previous parameters at their new names. -/
def relocate (s : ℕ → D) (i : ℕ) : D := if i < 2 then s i else s (i-2)

private theorem recover : (fun i => relocate s (slot i)) = s := by
  funext i
  by_cases h : i < 2
  · simp [slot,relocate,h]
  simp [slot,relocate,h]

private theorem erase_slots (u v : D) :
    (fun i => assign (assign s 2 u) 3 v (slot i)) = (fun i => s (slot i)) := by
  funext i
  apply erase <;> unfold slot <;> split <;> omega

private theorem arg0 (x : D) :
    (fun i => assign s 0 x (slot i)) = assign (fun i => s (slot i)) 0 x :=
  shifted s 0 x

private theorem arg1 (y : D) :
    (fun i => assign s 1 y (slot i)) = assign (fun i => s (slot i)) 1 y :=
  shifted s 1 y

theorem separation_instance :
    (separation.fill (move f)).eval R (relocate s) ↔
      ∀ a, ∃ b, ∀ x, R x b ↔ R x a ∧ f.eval R (assign s 0 x) := by
  let _ : Nonempty D := ⟨s 0⟩
  simp only [separation_eval,move_eval,erase_slots,arg0,recover,forall_const]

theorem collection_instance :
    (collection.fill (move f)).eval R (relocate s) ↔
      ∀ a, (∀ x, R x a → ∃ y, f.eval R (assign (assign s 0 x) 1 y)) →
        ∃ b, ∀ x, R x a → ∃ y, R y b ∧ f.eval R (assign (assign s 0 x) 1 y) := by
  let _ : Nonempty D := ⟨s 0⟩
  simp only [collection_eval,move_eval,erase_slots,arg1,arg0,recover,forall_const]

/-- The full schema has exactly its usual meaning, including arbitrary
parameters that originally occupied the reserved positions. -/
theorem separation_schema :
    (∀ f s, (separation.fill f).eval R s) ↔
      ∀ f : Form, ∀ s a, ∃ b, ∀ x, R x b ↔ R x a ∧ f.eval R (assign s 0 x) := by
  constructor
  · exact fun h f s => (separation_instance R s f).mp (h _ _)
  exact fun h f s => (separation_eval R s f).mpr (h (.all 2 (.all 3 f)) s)

theorem collection_schema :
    (∀ f s, (collection.fill f).eval R s) ↔
      ∀ f : Form, ∀ s a, (∀ x, R x a → ∃ y, f.eval R (assign (assign s 0 x) 1 y)) →
        ∃ b, ∀ x, R x a → ∃ y, R y b ∧ f.eval R (assign (assign s 0 x) 1 y) := by
  constructor
  · exact fun h f s => (collection_instance R s f).mp (h _ _)
  exact fun h f s => (collection_eval R s f).mpr (h (.all 2 (.all 3 f)) s)

end Replay.Refutation.Hilbert.Schemas
