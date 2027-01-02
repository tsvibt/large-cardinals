module

public import Cardinals.FourthMark.Partition

/-!
A certified decision tree. The table f is scratch space off K, the set of known coordinates.
Every edge writes its own answer. No future replies or consistency oracle are supplied.
-/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark

variable {X Y I : Type} {k : ℕ} [DecidableEq X]

inductive Tree (allowed : X → Prop) (done : Finset X → (X → Y) → Prop) :
    Finset X → (X → Y) → ℕ → Type where
  | leaf {K f b} (cert : done K f) : Tree allowed done K f b
  | ask {K f b c} (x : X) (legal : allowed x) (fresh : x ∉ K) (lt : c < b)
      (next : ∀ y : Y, Tree allowed done (insert x K) (Function.update f x y) c) :
      Tree allowed done K f b

/-- No early exit. The continuation is called only after the entire batch M. -/
theorem batch {allowed : X → Prop} {done : Finset X → (X → Y) → Prop}
    (M K : Finset X) (f : X → Y) (b c : ℕ)
    (legal : ∀ x ∈ M, allowed x) (fresh : ∀ x ∈ M, x ∉ K)
    (room : M.card + c ≤ b)
    (finish : ∀ L g, K ⊆ L → M ⊆ L → (∀ x ∈ K, g x = f x) →
      Nonempty (Tree allowed done L g c)) :
    Nonempty (Tree allowed done K f b) := by
  induction M using Finset.induction_on generalizing K f b with
  | empty =>
    obtain ⟨t⟩ := finish K f (by exact fun _ h => h) (Finset.empty_subset _) (by intros; rfl)
    cases t with
    | leaf h => exact ⟨.leaf h⟩
    | ask x a e l w => exact ⟨.ask x a e (by omega) w⟩
  | @insert x M hx ih =>
    rw [Finset.card_insert_of_notMem hx] at room
    have fx := fresh x (Finset.mem_insert_self x M)
    refine ⟨.ask (c := b-1) x (legal x (Finset.mem_insert_self x M)) fx (by omega)
      (fun y => Classical.choice ?_)⟩
    apply ih (insert x K) (Function.update f x y) (b-1)
    · exact fun z hz => legal z (Finset.mem_insert_of_mem hz)
    · intro z hz h
      rcases Finset.mem_insert.mp h with rfl | hK
      · exact hx hz
      · exact fresh z (Finset.mem_insert_of_mem hz) hK
    · omega
    · intro L g hK hM agree
      refine finish L g (fun _ h => hK (Finset.mem_insert_of_mem h))
        (Finset.insert_subset (hK (Finset.mem_insert_self x K)) hM) ?_
      intro z hz
      have ne : z ≠ x := by intro e; exact fx (e ▸ hz)
      exact (agree z (Finset.mem_insert_of_mem hz)).trans (Function.update_of_ne ne _ _)

def Part.Live (p : Part X Y k) (K : Finset X) (f : X → Y) : Prop :=
  ∀ x : ↥p.dom, x.val ∈ K → f x = p.val x

def Found (D : I → Part X Y k) (K : Finset X) (f : X → Y) : Prop :=
  ∃ i, (D i).dom ⊆ K ∧ (D i).Realized f

/-- Every other survivor loses at least one unknown coordinate, even if the
discrepancy with the chosen member was witnessed somewhere else. -/
theorem drops {p q : Part X Y k} {K L : Finset X} {f : X → Y}
    (clash : p.Conflict q) (hp : p.Live K f) (hq : q.Live K f)
    (grow : K ⊆ L) (complete : p.dom ⊆ L) :
    (q.dom \ L).card < (q.dom \ K).card := by
  obtain ⟨x,hx,hy,ne⟩ := clash
  have fresh : x ∉ K := fun h => ne ((hp ⟨x,hx⟩ h).symm.trans (hq ⟨x,hy⟩ h))
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨a, fun h => b (grow h)⟩
  · intro sub
    exact (Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨hy,fresh⟩))).2 (complete hx)

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I]
    (D : I → Part X Y k)
    (size : Fintype.card I = Fintype.card Y ^ k)
    (clash : ∀ i j, i ≠ j → (D i).Conflict (D j))
    (allowed : X → Prop) (legal : ∀ i, ∀ x ∈ (D i).dom, allowed x)

include size clash legal in
theorem rounds (r : ℕ) (K : Finset X) (f : X → Y)
    (bound : ∀ i, (D i).Live K f → ((D i).dom \ K).card ≤ r) :
    Nonempty (Tree allowed (Found D) K f (r*k)) := by
  induction r generalizing K f with
  | zero =>
    obtain ⟨i,hi,_⟩ := partition D size clash f
    have small := bound i (fun x _ => hi x)
    exact ⟨.leaf ⟨i, Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)), hi⟩⟩
  | succ r ih =>
    obtain ⟨i,hi,_⟩ := partition D size clash f
    have live : (D i).Live K f := fun x _ => hi x
    apply batch ((D i).dom \ K) K f _ (r*k)
    · exact fun x hx => legal i x (Finset.mem_sdiff.mp hx).1
    · exact fun _ hx => (Finset.mem_sdiff.mp hx).2
    · have h := Finset.card_le_card (Finset.sdiff_subset (s := (D i).dom) (t := K))
      rw [Nat.succ_mul]
      have w := (D i).width
      omega
    intro L g grow queried agree
    have full : (D i).dom ⊆ L := by
      intro x hx
      by_cases h : x ∈ K
      · exact grow h
      exact queried (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    by_cases ok : (D i).Live L g
    · exact ⟨.leaf ⟨i, full, fun x => ok x (full x.property)⟩⟩
    apply ih
    intro j hj
    have ne : i ≠ j := by intro e; exact ok (e.symm ▸ hj)
    have old : (D j).Live K f := fun x hx => (agree x hx).symm.trans (hj x (grow hx))
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (drops (clash i j ne) live old grow full)
      (bound j old))

include size clash legal in
theorem adaptive (f : X → Y) : Nonempty (Tree allowed (Found D) ∅ f (k^2)) := by
  rw [pow_two]
  apply rounds D size clash allowed legal
  intro i _
  simp [Part.width]

end Cardinals.FourthMark
