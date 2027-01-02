module

public import Cardinals.GreedyWords.Predicate

/-! Size assumptions stated without a listing of prefix maps. -/

@[expose] public section

namespace Cardinals.GreedyWords
universe u
variable {α : Type u} [LinearOrder α] {m d : ℕ}

/-- Pairing, room for subsets of each bounded square, and boundedness
of every function on a proper closed prefix. -/
structure Sizes (α : Type u) [LinearOrder α] : Prop where
  pairing : Nonempty ((α × α) ↪ α)
  subsets : ∀ a : α, Nonempty (Set ({x : α // x ≤ a} × {x : α // x ≤ a}) ↪ α)
  bounded : ∀ i (g : α → α), ∃ a, ∀ j ≤ i, g j < a

theorem Sizes.room (h : Sizes α) [Nonempty α] : Nonempty (Room α) := by
  classical
  obtain ⟨pair⟩ := h.pairing
  let split := Function.invFun pair
  have unpair (x y : α) : split (pair (x,y)) = (x,y) :=
    Function.leftInverse_invFun pair.injective _
  let enc := fun a => (h.subsets a).some
  let dec := fun a => Function.invFun (enc a)
  let boundOf := fun i => (split (split i).2).1
  let rel (i : α) := dec (boundOf i) (split (split i).2).2
  let graph (i x y : α) := ∃ (hx : x ≤ boundOf i) (hy : y ≤ boundOf i),
    (⟨x,hx⟩,⟨y,hy⟩) ∈ rel i
  let read (i x : α) := if e : ∃ y, graph i x y then e.choose else x
  refine ⟨⟨fun i => (split i).1, read, ?_, h.bounded⟩⟩
  intro q f _
  obtain ⟨a,ha⟩ := h.bounded q f
  let t := max q a
  let G : Set ({x : α // x ≤ t} × {x : α // x ≤ t}) :=
    {z | z.1.val ≤ q ∧ f z.1.val = z.2.val}
  let i := pair (q,pair (t,enc t G))
  have bt : boundOf i = t := by simp only [boundOf, i, unpair]
  have data : dec t (split (split i).2).2 = G := by
    simp only [i, unpair]
    exact Function.leftInverse_invFun (enc t).injective _
  have spec (x y : α) : graph i x y ↔
      ∃ (_ : x ≤ t) (_ : y ≤ t), x ≤ q ∧ f x = y := by
    unfold graph rel
    rw [bt, data]
    rfl
  refine ⟨i, by simp only [i, unpair], ?_⟩
  intro x hx
  have yes : ∃ y, graph i x y := ⟨f x, (spec _ _).mpr
    ⟨hx.trans (le_max_left _ _), (ha x hx).le.trans (le_max_right _ _), hx, rfl⟩⟩
  unfold read
  rw [dite_eq_left yes]
  obtain ⟨_, _, _, eq⟩ := (spec _ _).mp yes.choose_spec
  exact eq.symm

variable [WellFoundedLT α] {B : Layout α m}

theorem SequenceEmbeddings.numbered (h : SequenceEmbeddings B) (size : Sizes α)
    (hm : 0 < m) (P : Test d) (n : ℕ) :
    ∃ k ≤ bound m d n, Numbered m n P k := by
  have : Nonempty α := ⟨B.base ⟨0,hm⟩⟩
  obtain ⟨r⟩ := size.room
  exact h.expand.numbered r hm P n

theorem gw_of_sequences (h : SequenceEmbeddings B) (size : Sizes α) (hm : 0 < m) :
    GW.{0} m :=
  fun _ P n _ => (numbered_iff hm).mpr (h.numbered size hm P n)

theorem gw_two_of_sequences {B : Layout α 2} (h : SequenceEmbeddings B) (size : Sizes α) :
    GW₂.{0} := gw_of_sequences h size (by decide)

theorem gw_all_of_sequences
    (supply : ∀ m, 0 < m → ∃ (α : Type u) (_ : LinearOrder α) (_ : WellFoundedLT α)
      (B : Layout α m), SequenceEmbeddings B ∧ Sizes α) : GWAll.{0} := by
  intro m hm
  obtain ⟨_, _, _, _, h, size⟩ := supply m hm
  exact gw_of_sequences h size hm

end Cardinals.GreedyWords
