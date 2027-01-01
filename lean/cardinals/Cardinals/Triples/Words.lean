module

public import Cardinals.Triples.Algebra

/-!
Word transport, lower audit L1. Transport may depend on the spelling
of a word, so the lemma asserts existence without choosing a spelling.
-/
@[expose] public section

namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r) {a b x y : α}

/-- The action of some word of left translations. -/
inductive Word (T : Table α r) : (α → α) → Prop
  | nil : Word T id
  | cons (x : α) {f : α → α} : Word T f → Word T (T.op x ∘ f)

/-- Level fixation below a cutoff. -/
def Fix (f : α → α) (a : α) : Prop := ∀ x, T.lt x a → T.tie (f x) x

theorem Fix.comp {T : Table α r} {f g : α → α} (hf : T.Fix f a)
    (hg : T.Fix g a) : T.Fix (f ∘ g) a := by
  intro x hx
  have h := hg x hx
  exact T.tie_trans (hf _ (T.lt_of_le_of_lt h.1 hx)) h

theorem Fix.mono {T : Table α r} {f : α → α} (hf : T.Fix f b) (hab : T.le a b) :
    T.Fix f a := fun x hx => hf x (T.lt_of_lt_of_le hx hab)

theorem left_fix (h : T.le a x) : T.Fix (T.op x) a :=
  fun _ hy => T.fix_below (T.lt_of_lt_of_le hy h)

theorem ne_of_lt (h : T.lt x y) : x ≠ T.e :=
  (T.lt_e_iff x).mp (T.lt_of_lt_of_le h (T.le_e y))

theorem End.strict {T : Table α r} {f : α → α} (hf : T.End f)
    (h : T.lt x y) (hy : f y ≠ T.e) : T.lt (f x) (f y) :=
  hf.lt h (T.tie_ne_of_le (hf.le (T.le_of_lt h)) hy)

namespace Word
variable {T : Table α r} {f g : α → α}

theorem single (x : α) : T.Word (T.op x) := .cons x .nil

theorem map (hf : T.Word f) : T.End f := by
  induction hf with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons x _ ih => exact (T.left_end x).comp ih

theorem extensive (hf : T.Word f) (x : α) : T.le x (f x) := by
  induction hf with
  | nil => exact T.le_refl x
  | cons a _ ih => exact T.le_trans ih (T.extensive a _)

theorem comp (hf : T.Word f) (hg : T.Word g) : T.Word (f ∘ g) := by
  induction hf with
  | nil => exact hg
  | cons x _ ih => exact .cons x ih

theorem transport (hf : T.Word f) (hg : T.Word g) (fix : T.Fix g a) :
    ∃ j, T.Word j ∧ T.Fix j (f a) ∧ ∀ x, j (f x) = f (g x) := by
  induction hg with
  | nil => exact ⟨id, .nil, fun y _ => T.tie_refl y, fun _ => rfl⟩
  | @cons b g h ih =>
    have fixed : T.Fix g a := fun x hx =>
      ⟨T.le_trans (T.extensive b (g x)) (fix x hx).1, h.extensive x⟩
    have high : T.le a b := by
      apply Classical.byContradiction
      intro low
      exact T.raise (T.le_refl b) (T.ne_of_lt low)
        (T.le_trans ((T.left_end b).le (h.extensive b)) (fix b low).1)
    obtain ⟨j,w,k,e⟩ := ih fixed
    refine ⟨T.op (f b) ∘ j, .cons _ w, (T.left_fix (hf.map.le high)).comp k, ?_⟩
    intro x
    simp only [Function.comp_apply, e, hf.map.map_op]

end Word
end Cardinals.Triples.Table
