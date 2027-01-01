module
public import Replay.RefCompact

@[expose] public section

/-! The fixed axioms of ZFC in the first-order language with membership
and equality. The two axiom schemes are separate. A variable name keeps
its index underneath a binder with a different name. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Sets

def negF (p : Form) : Form := .imp p .bot
def orF (p q : Form) : Form := .imp (negF p) q
def ex (i : ℕ) (p : Form) : Form := negF (.all i (negF p))

def empty : Form := ex 0 (.all 1 (negF (.mem 1 0)))

def pairing : Form :=
  .all 0 (.all 1 (ex 2 (.all 3 ((Form.mem 3 2).iffF (orF (.eq 3 0) (.eq 3 1))))))

def union : Form :=
  .all 0 (ex 1 (.all 2 ((Form.mem 2 1).iffF (ex 3 ((Form.mem 3 0).andF (.mem 2 3))))))

def power : Form :=
  .all 0 (ex 1 (.all 2 ((Form.mem 2 1).iffF (.all 3 (.imp (.mem 3 2) (.mem 3 0))))))

/-- The inductive set at slot zero contains an empty set and, with
each x, a set with exactly the members of x together with x. -/
def infinity : Form :=
  let start := ex 1 ((Form.mem 1 0).andF (.all 2 (negF (.mem 2 1))))
  let succ := Form.all 3 ((Form.mem 3 2).iffF (orF (.mem 3 1) (.eq 3 1)))
  ex 0 (start.andF (.all 1 (.imp (.mem 1 0)
    (ex 2 ((Form.mem 2 0).andF succ)))))

def foundation : Form :=
  let disjoint := Form.all 2 (.imp (.mem 2 1) (negF (.mem 2 0)))
  .all 0 (.imp (ex 1 (.mem 1 0)) (ex 1 ((Form.mem 1 0).andF disjoint)))

/-- A family of pairwise disjoint nonempty sets has a set meeting
each member in exactly one element. -/
def choice : Form :=
  let inhabited := Form.all 1 (.imp (.mem 1 0) (ex 2 (.mem 2 1)))
  let disjoint := Form.all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 0)
    (.all 3 (.imp (.mem 3 1) (.imp (.mem 3 2) (.eq 1 2)))))))
  let selects := fun i => (Form.mem i 2).andF (.mem i 1)
  let unique := ex 3 ((selects 3).andF (.all 4 (.imp (selects 4) (.eq 4 3))))
  .all 0 (.imp inhabited (.imp disjoint (ex 1 (.all 2 (.imp (.mem 2 0) unique)))))

def fixed : List Form :=
  [extensionality,empty,pairing,union,power,infinity,foundation,choice]

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

theorem negF_eval (p : Form) : (negF p).eval R s ↔ ¬ p.eval R s := Iff.rfl

theorem orF_eval (p q : Form) :
    (orF p q).eval R s ↔ p.eval R s ∨ q.eval R s := by
  simp only [orF,Form.eval,negF_eval]
  tauto

theorem ex_eval (i : ℕ) (p : Form) :
    (ex i p).eval R s ↔ ∃ x, p.eval R (assign s i x) := by
  simp only [ex,negF_eval,Form.eval,not_forall,not_not]

theorem empty_eval : empty.eval R s ↔ ∃ e, ∀ x, ¬ R x e := by
  simp only [empty,ex_eval,Form.eval,negF_eval]
  rfl

theorem pairing_eval :
    pairing.eval R s ↔ ∀ x y, ∃ a, ∀ z, R z a ↔ z = x ∨ z = y := by
  simp only [pairing,Form.eval,ex_eval,iffF_eval,orF_eval]
  rfl

theorem union_eval :
    union.eval R s ↔ ∀ a, ∃ u, ∀ z, R z u ↔ ∃ x, R x a ∧ R z x := by
  simp only [union,Form.eval,ex_eval,iffF_eval,andF_eval]
  rfl

theorem power_eval :
    power.eval R s ↔ ∀ a, ∃ p, ∀ x, R x p ↔ ∀ z, R z x → R z a := by
  simp only [power,Form.eval,ex_eval,iffF_eval]
  rfl

theorem infinity_eval :
    infinity.eval R s ↔ ∃ i, (∃ e, R e i ∧ ∀ x, ¬ R x e) ∧
      ∀ x, R x i → ∃ y, R y i ∧ ∀ z, R z y ↔ R z x ∨ z = x := by
  simp only [infinity,Form.eval,ex_eval,andF_eval,negF_eval,iffF_eval,orF_eval]
  rfl

theorem foundation_eval :
    foundation.eval R s ↔ ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ z, R z y → ¬ R z a := by
  simp only [foundation,Form.eval,ex_eval,andF_eval,negF_eval]
  rfl

theorem choice_eval :
    choice.eval R s ↔ ∀ a, (∀ b, R b a → ∃ x, R x b) →
      (∀ b c, R b a → R c a → ∀ x, R x b → R x c → b = c) →
      ∃ t, ∀ b, R b a → ∃! x, R x b ∧ R x t := by
  simp only [choice,Form.eval,ex_eval,andF_eval,ExistsUnique]
  rfl

/-- Semantics in the structure itself, including its own notion of
membership. No well-foundedness of R in Lean is required. -/
structure Fixed : Prop where
  ext : ∀ x y, (∀ z, R z x ↔ R z y) → x = y
  empty : ∃ e, ∀ x, ¬ R x e
  pairing : ∀ x y, ∃ a, ∀ z, R z a ↔ z = x ∨ z = y
  union : ∀ a, ∃ u, ∀ z, R z u ↔ ∃ x, R x a ∧ R z x
  power : ∀ a, ∃ p, ∀ x, R x p ↔ ∀ z, R z x → R z a
  infinity : ∃ i, (∃ e, R e i ∧ ∀ x, ¬ R x e) ∧
    ∀ x, R x i → ∃ y, R y i ∧ ∀ z, R z y ↔ R z x ∨ z = x
  foundation : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ z, R z y → ¬ R z a
  choice : ∀ a, (∀ b, R b a → ∃ x, R x b) →
    (∀ b c, R b a → R c a → ∀ x, R x b → R x c → b = c) →
    ∃ t, ∀ b, R b a → ∃! x, R x b ∧ R x t

theorem fixed_eval : (∀ f ∈ fixed, f.eval R s) ↔ Fixed R := by
  simp only [fixed,List.forall_mem_cons,
    extensionality_eval,empty_eval,pairing_eval,union_eval,power_eval,infinity_eval,
    foundation_eval,choice_eval]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,_⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  intro h
  exact ⟨h.ext,h.empty,h.pairing,h.union,h.power,h.infinity,h.foundation,h.choice,by simp⟩

theorem models_fixed [Nonempty D] :
    Models R (fun f => f ∈ fixed) ↔ Fixed R := by
  constructor
  · intro h
    let s : ℕ → D := fun _ => Classical.arbitrary D
    exact (fixed_eval R s).mp fun f hf => h f hf s
  intro h f hf s
  exact (fixed_eval R s).mpr h f hf

/-- The structural arithmetic checker accepts precisely the fixed
axioms. It never builds a numeral for a complete formula code. -/
theorem fixed_recognizes : Recognizes (catalog fixed) (fun f => f ∈ fixed) :=
  catalog_recognizes fixed

/-- A countable model gives a standard witness for these eight axioms. -/
theorem fixed_witness [Nonempty D] [Countable D] (h : Fixed R)
    (ns : List ℕ) (ss : List (ℕ → Bool)) :
    Host.standard.ambient.eval (witness (catalog fixed)) ns ss :=
  witness_of_model fixed_recognizes ((models_fixed R).mpr h) ns ss

end Replay.Refutation.Hilbert.Sets
