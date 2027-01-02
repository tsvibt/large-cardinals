module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! A countable expansion of every uncountable successor cardinal with
no nonidentity increasing self-embedding. Use the Ulam matrix on points
of countable cofinality and name one ladder at each such point. -/

@[expose] public section
namespace Cardinals.GreedyWords.Rigidity
noncomputable section
open Set Cardinal Order
universe u

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α]
  [Nonempty α] [NoMaxOrder α]

def Ladder (x : α) (f : ℕ → α) : Prop :=
  IsLUB (range f) x ∧ ∀ n, f n < x

def good (α : Type*) [LinearOrder α] : Set α := {x | ∃ f, Ladder x f}

attribute [local instance] WellFoundedLT.toOrderBot WellFoundedLT.conditionallyCompleteLinearOrderBot

omit [IsRegularCardinalOrder α] in
theorem stationary (h : ℵ₀ < cof α) : IsStationary (good α) := by
  intro C hc
  have step (x : α) : ∃ y ∈ C, x < y := by
    obtain ⟨z,hz⟩ := exists_gt x
    obtain ⟨y,hy,zy⟩ := hc.isCofinal z
    exact ⟨y,hy,hz.trans_le zy⟩
  choose g hg gt using step
  obtain ⟨a,ha⟩ := hc.nonempty
  let f (n : ℕ) := g^[n] a
  have next (n : ℕ) : f (n+1) = g (f n) := Function.iterate_succ_apply' _ _ _
  have sub : range f ⊆ C := by
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact ha
    | succ n => rw [next]; exact hg _
  have lub : IsLUB (range f) (⨆ n, f n) := by
    refine isLUB_ciSup (.of_not_isCofinal fun e => (Order.cof_le e).not_gt (h.trans_le' ?_))
    simpa using mk_range_le_lift (f := f)
  refine ⟨_, ⟨f,lub,fun n => ?_⟩,hc.isLUB_mem sub (range_nonempty _) lub⟩
  exact (gt (f n)).trans_le (lub.1 ⟨n+1,next n⟩)

/-- A stationary fiber for every color. Each row injects the earlier
indices into the predecessor cardinal. -/
theorem coloring {β : Type u} (h : ℵ₀ < cof α) (small : #β < cof α)
    (e : ∀ y : α, Iio y ↪ β) :
    ∃ col : α → α, ∀ i, IsStationary {y | y ∈ good α ∧ col y = i} := by
  let cell (a : α) (b : β) := {y | y ∈ good α ∧ ∃ ha : a < y, e y ⟨a,ha⟩ = b}
  have union {ι : Type u} {s : ι → Set α} (hi : #ι < cof α) (hs : IsStationary (⋃ i, s i)) :
      ∃ i, IsStationary (s i) :=
    (isStationary_iUnion_iff h.ne' (by rwa [Cardinal.lift_id, Cardinal.lift_id])).mp hs
  have row (a : α) : ∃ b, IsStationary (cell a b) := by
    apply union small
    intro t ht
    obtain ⟨y,hy,yt,ay⟩ := stationary h (ht.inter_Ioi a)
    exact ⟨y,mem_iUnion.mpr ⟨_,hy,ay,rfl⟩,yt⟩
  choose b hb using row
  obtain ⟨k,hk⟩ := union (s := fun j => {a | b a = j}) small
    (IsStationary.univ.mono fun a _ => mem_iUnion.mpr ⟨b a,rfl⟩)
  have size := Order.cof_le hk.isCofinal
  rw [cof_eq_cardinalMk] at size
  obtain ⟨d⟩ := (Cardinal.le_def _ _).mp size
  let S (i : α) := cell (d i).val k
  have disjoint {i j y} (hi : y ∈ S i) (hj : y ∈ S j) : i = j := by
    obtain ⟨_,p,hp⟩ := hi
    obtain ⟨_,q,hq⟩ := hj
    exact d.injective (Subtype.ext (congrArg (fun x : Iio y => x.val) ((e y).injective (hp.trans hq.symm))))
  classical
  let col (y : α) := if ex : ∃ i, y ∈ S i then ex.choose else y
  refine ⟨col,fun i => ?_⟩
  have hs : IsStationary (S i) := by
    have eq : b (d i).val = k := (d i).property
    simpa only [eq] using hb (d i).val
  apply hs.mono
  intro y hy
  have ex : ∃ j, y ∈ S j := ⟨i,hy⟩
  refine ⟨hy.1,?_⟩
  unfold col
  rw [dite_eq_left ex]
  exact disjoint ex.choose_spec hy

def Rigid {α : Type*} [LinearOrder α] (r : ℕ → α → α) : Prop :=
  ∀ f : α → α, StrictMono f → (∀ n x, f (r n x) = r n (f x)) → ∀ x, f x = x

theorem rigid_of_coloring (h : ℵ₀ < cof α) (col : α → α)
    (hc : ∀ i, IsStationary {y | y ∈ good α ∧ col y = i}) :
    ∃ r : ℕ → α → α, Rigid r := by
  have ladders (x : α) : ∃ l : ℕ → α, IsLUB (range l) x ∧ (x ∈ good α → ∀ n, l n < x) := by
    by_cases hx : x ∈ good α
    · obtain ⟨l,hl,lt⟩ := hx
      exact ⟨l,hl,fun _ => lt⟩
    · exact ⟨fun _ => x, by simp, fun a => (hx a).elim⟩
  choose l lub below using ladders
  let r : ℕ → α → α
    | 0 => col
    | n+1 => fun x => l x n
  refine ⟨r,fun f mono comm i => ?_⟩
  have club : IsClub {x | ∀ y < x, f y < x} :=
    IsClub.diag (f := fun y => Ioi (f y)) h.ne' fun _ => isClub_Ioi _
  obtain ⟨x,⟨hx,eq⟩,closed⟩ := hc i club
  have fix : f x = x := by
    refine le_antisymm ((lub _).2 ?_) mono.le_apply
    rintro _ ⟨n,rfl⟩
    rw [← show f (l x n) = l (f x) n from comm (n+1) x]
    exact (closed _ (below _ hx n)).le
  rw [← eq, show f (col x) = col (f x) from comm 0 x, fix]

theorem successor {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) :
    ∃ r : ℕ → Iio (succ κ).ord → Iio (succ κ).ord, Rigid r := by
  let := (isRegular_succ hk).isRegularCardinalOrder_Iio
  have size : cof (Iio (succ κ).ord) = succ (Cardinal.lift.{u+1} κ) := by
    rw [cof_eq_cardinalMk, Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_succ]
  have h : ℵ₀ < cof (Iio (succ κ).ord) := by
    rw [size, Order.lt_succ_iff]
    simpa using Cardinal.lift_le.{u+1}.mpr hk
  have : Nonempty (Iio (succ κ).ord) := ⟨⟨0,(isRegular_succ hk).ord_pos⟩⟩
  have := (noTopOrder_iff_noMaxOrder _).mp (one_lt_cof_iff.mp (one_lt_aleph0.trans h))
  have small : #(Iio κ.ord) < cof (Iio (succ κ).ord) := by
    rw [size, Ordinal.cardinalMk_Iio, Cardinal.card_ord]
    exact lt_succ _
  have row (x : Iio (succ κ).ord) : Nonempty (Iio x ↪ Iio κ.ord) := by
    apply (Cardinal.le_def _ _).mp
    have lt := mk_Iio_lt x ord_cardinalMk
    rw [← cof_eq_cardinalMk (α := Iio (succ κ).ord), size, Order.lt_succ_iff] at lt
    rwa [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  obtain ⟨c,hc⟩ := coloring h small (fun x => (row x).some)
  exact rigid_of_coloring h c hc

end
end Cardinals.GreedyWords.Rigidity
