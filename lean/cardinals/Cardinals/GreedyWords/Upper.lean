module

public import Cardinals.GreedyWords.Stages
public import Cardinals.GreedyWords.Ambient

/-! Reduction to size and initial-segment embedding hypotheses.
The hypotheses do not refer to dictionaries, multiplication, or stages. -/

@[expose] public section

namespace Cardinals.GreedyWords
open Finset
universe u
variable {α : Type u} {m d : ℕ}

def renameWord (f : α → α) (w : Word α d) : Word α d := toLex (f ∘ ofLex w)

def front (z : α) (w : Word α d) : Word α d :=
  toLex fun k => if k.val = 0 then z else ofLex w k

variable [LinearOrder α]

/-- Cofinal critical points in each interval, for an arbitrary ternary relation
and any finite family of predicates of one finite arity. Only restrictions
to the prefix through q are requested. -/
def Embeddings (B : Layout α m) : Prop :=
  ∀ (c : Fin m) (d : ℕ) (R : α → α → α → Prop) (U : Finset (Word α d → Prop))
    (l : α), B.color l = c →
    ∃ p, B.color p = c ∧ l < p ∧
    ∀ q, B.color q = c → p < q →
    ∃ f : α → α, Increasing q f ∧ B.color (f q) ≤ c ∧ (∀ x < p, f x = x) ∧ q < f p ∧
      (∀ x ≤ q, ∀ y ≤ q, ∀ z ≤ q, R x y z ↔ R (f x) (f y) (f z)) ∧
      ∀ K ∈ U, ∀ w : Word α d, (∀ i, ofLex w i ≤ q) → (K w ↔ K (renameWord f w))

theorem Layout.ceiling (B : Layout α m) (c : Fin m) (F : Finset α) :
    ∃ l, B.color l = c ∧ ∀ x ∈ F, B.color x = c → x ≤ l := by
  induction F using Finset.induction_on with
  | empty => exact ⟨B.base c, B.tag c, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨l, col, high⟩ := ih
    by_cases h : B.color a = c ∧ l < a
    · refine ⟨a, h.1, ?_⟩
      intro x hx e
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (high x hx e).trans h.2.le
    · refine ⟨l, col, ?_⟩
      intro x hx e
      rcases mem_insert.mp hx with rfl | hx
      · exact le_of_not_gt fun z => h ⟨e, z⟩
      · exact high x hx e

/-- Specialize the first coordinate externally, then pad that slot in the
tuple passed to the embedding. Even an arbitrarily high z stays unchanged. -/
theorem fixed_front {T : Table α} {a q : α} {f : α → α} {Z : Finset α}
    {w v : Word α d} (K : Word α d → Prop)
    (row : ∀ x ≤ q, T a x = some (f x))
    (plain : ∀ u : Word α d, (∀ i, ofLex u i ≤ q) → (K u ↔ K (renameWord f u)))
    (sections : ∀ z ∈ Z, ∀ u : Word α d, (∀ i, ofLex u i ≤ q) →
      (K (front z u) ↔ K (front z (renameWord f u))))
    (move : Moves T a (· ≤ q) Z w v) : K w ↔ K v := by
  have normal (k : Fin d) (e : ofLex w k ≤ q ∧ T a (ofLex w k) = some (ofLex v k)) :
      f (ofLex w k) = ofLex v k :=
    Option.some.inj ((row _ e.1).symm.trans e.2)
  by_cases h : ∀ k, ofLex w k ≤ q ∧ T a (ofLex w k) = some (ofLex v k)
  · have eq : renameWord f w = v := congrArg toLex (funext fun k => normal k (h k))
    rw [← eq]
    exact plain w (fun i => (h i).1)
  obtain ⟨k, bad⟩ := Classical.not_forall.mp h
  obtain ⟨hk, hz, e⟩ := (move k).resolve_left bad
  have tail (j : Fin d) (hj : j.val ≠ 0) :=
    (move j).resolve_right (fun u => hj u.1)
  let u := front q w
  have low : ∀ j, ofLex u j ≤ q := by
    intro j
    by_cases hj : j.val = 0
    · simp [u, front, hj]
    · simpa [u, front, hj] using (tail j hj).1
  have src : front (ofLex w k) u = w := by
    apply ofLex.injective
    funext j
    by_cases hj : j.val = 0
    · have jk : j = k := Fin.ext (hj.trans hk.symm)
      subst j
      simp [front, hk]
    · simp [u, front, hj]
  have dst : front (ofLex w k) (renameWord f u) = v := by
    apply ofLex.injective
    funext j
    by_cases hj : j.val = 0
    · have jk : j = k := Fin.ext (hj.trans hk.symm)
      subst j
      simp [front, hk, e]
    · simpa [u, front, renameWord, hj] using normal j (tail j hj)
  have ans := sections _ hz u low
  rwa [src, dst] at ans

variable [WellFoundedLT α] {B : Layout α m}

theorem Embeddings.supply (h : Embeddings B) {T : Table α} (rich : Rich T)
    (s : Scan (Word α d)) : Supply B T s := by
  classical
  intro Z F c
  obtain ⟨l, col, high⟩ := B.ceiling c F
  let U := insert s.kept (Z.image fun z => fun w => s.kept (front z w))
  obtain ⟨p, cp, lp, jump⟩ := h c d (fun x y z => T x y = some z) U l col
  refine ⟨p, cp, fun x hx e => (high x hx e).trans_lt lp, ?_⟩
  intro q cq pq
  obtain ⟨f, inc, below, fix, past, copy, pres⟩ := jump q cq pq
  obtain ⟨a, row⟩ := rich q f inc copy
  have lt := inc p q pq le_rfl
  have tag : B.color (f q) = c := le_antisymm below (cq ▸ B.mono (past.trans lt).le)
  refine ⟨a, fun x hx => ⟨_, row x hx⟩, ?_,
    ⟨_, _, row p pq.le, row q le_rfl, past, lt.le, tag⟩, ?_⟩
  · intro x hx
    exact (row x (hx.trans pq).le).trans (congrArg some (fix x hx))
  · intro w v move
    refine fixed_front s.kept row (pres _ (mem_insert_self _ _)) ?_ move
    intro z hz
    exact pres _ (mem_insert_of_mem (mem_image_of_mem _ hz))

theorem Embeddings.bounded (h : Embeddings B) (r : Room α) (P : Test d) (n : ℕ) :
    Solves.{u} m n P (· ≤ bound m d n) :=
  from_prefixes P r.laws (h.supply r.rich _) n

theorem upper (r : Room α) (h : Embeddings B) : GW.{u} m := by
  intro d P n _
  exact thinning.mpr (h.bounded r P n)

theorem upper_two {B : Layout α 2} (r : Room α) (h : Embeddings B) : GW₂.{u} :=
  upper r h

end Cardinals.GreedyWords
