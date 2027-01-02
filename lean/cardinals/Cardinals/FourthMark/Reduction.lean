module

public import Cardinals.FourthMark.Search
public import Cardinals.FourthMark.Strategy

/-! Finite reduction of §2. Only advancing replies need a representative.
It can lie on another row and in another diagram. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark

theorem Tree.weaken {X Y : Type} [DecidableEq X] {P : X → Prop}
    {Q R : Finset X → (X → Y) → Prop} {K f b}
    (t : Tree P Q K f b) (imp : ∀ L g, Q L g → R L g) : Nonempty (Tree P R K f b) := by
  induction t with
  | leaf h => exact ⟨.leaf (imp _ _ h)⟩
  | ask x a e l _ ih => exact ⟨.ask x a e l (fun y => Classical.choice (ih y))⟩

variable {k n a h : ℕ} {s : Bool} {F : Family k n} {σ : Strategy s n}

def Legal (F : Family k n) (σ : Strategy s n) (p : Start k n) :=
  Source F p ∧ p.1 ∈ σ.rows

def Hit (F : Family k n) (K : Finset (Start k n)) (f : Start k n → Col k n) :=
  ∃ D ∈ F, D.dom ⊆ K ∧ D.Realized f

theorem col_nonempty (hk : 4 ≤ k) (hn : k < n) : Nonempty (Col k n) := by
  refine ⟨⟨{1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩⟩
  · exact Finset.singleton_subset_iff.mpr
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, by omega⟩⟩

/-- The same supported subfamily partitions all assignments and admits
bounded search, for an arbitrary prescribed set of the required size. -/
theorem Rich.on_rows (rich : Rich F) (hk : 4 ≤ k) (hn : k < n)
    (R : Finset (Row n)) (card : R.card = 2^n) :
    ∃ D : Fin (Fintype.card (Col k n) ^ k) → Diagram k n,
      (∀ i, D i ∈ F) ∧ (∀ i, ∀ p ∈ (D i).dom, p.1 ∈ R) ∧
      (∀ i j, i ≠ j → (D i).Conflict (D j)) ∧
      (∀ f, ∃! i, (D i).Realized f) ∧
      ∀ f, Nonempty (Tree (fun p => Source F p ∧ p.1 ∈ R) (Found D) ∅ f (k^2)) := by
  have := col_nonempty hk hn
  obtain ⟨D,mem,supp,clash⟩ := rich R card
  refine ⟨D,mem,supp,clash,partition D (Fintype.card_fin _) clash,?_⟩
  exact adaptive D (Fintype.card_fin _) clash _
    (fun i x hx => ⟨⟨D i,mem i,hx⟩,supp i x hx⟩)

theorem Rich.tree (rich : Rich F) (hk : 4 ≤ k) (hn : k < n) (σ : Strategy s n)
    (f : Start k n → Col k n) : Nonempty (Tree (Legal F σ) (Hit F) ∅ f (k^2)) := by
  obtain ⟨D,mem,_,_,_,search⟩ := rich.on_rows hk hn σ.rows σ.count
  obtain ⟨t⟩ := search f
  exact t.weaken fun _ _ ⟨i,sub,real⟩ => ⟨D i,mem i,sub,real⟩

theorem through_twice (T : Finset ℕ) {i j : ℕ} (ij : i ≤ j) :
    through (through T j) i = through T i := by
  ext x
  simp only [through, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans ij⟩,h.2⟩⟩

theorem Stop.incident {p : Start k n} {S : Col k n} (stop : Stop a h p S)
    (src : Source F p) : Incident F h p S :=
  ⟨p,src,fun _ _ _ => rfl,by rw [stop.1, through_twice _ le_rfl]⟩

theorem Stop.not_advance {p : Start k n} {S : Col k n} (stop : Stop a h p S) :
    ¬Advance a h p S := by
  have small : S.val ⊆ (Finset.range a).image Nat.succ := by
    intro j hj
    have le := (Finset.mem_filter.mp (show j ∈ through S.val a by rwa [stop.2])).2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp S.property).1 hj)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),rfl⟩
  have bound := (Finset.card_le_card small).trans Finset.card_image_le
  rw [Finset.card_range] at bound
  exact fun adv => Nat.not_lt_of_le ((Finset.card_filter_le _ _).trans bound) adv.2

def Moving (F : Family k n) (s : Bool) (a h : ℕ) (p : Start k n) (S : Col k n) :=
  Advance a h p S ∧ (∃ y, Source F (y,S) ∧ Agree p.1 y (2*h)) ∧
  ∃ j, Mark 4 S.val j ∧ j % 2 = winning s

def Ready (F : Family k n) (σ : Strategy s n) (a h : ℕ)
    (K : Finset (Start k n)) (f : Start k n → Col k n) : Prop :=
  (∀ p ∈ K, Legal F σ p ∧ (Stop a h p (f p) ∨ Moving F s a h p (f p))) ∧
  ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → Advance a h p (f p) → Advance a h q (f q) → f p = f q

theorem Hit.pass {K f} (hit : Hit F K f)
    (ready : Ready F σ a h K f) : ∃ D ∈ F, Pass 4 F D a h := by
  obtain ⟨D,mem,sub,real⟩ := hit
  have ok (p : ↥D.dom) := ready.1 p (sub p.property)
  have move (p : ↥D.dom) (adv : Advance a h p (f p)) : Moving F s a h p (f p) :=
    (ok p).2.resolve_left (fun stop => stop.not_advance adv)
  refine ⟨D,mem,?_,?_⟩
  · intro p
    rw [← real p]
    rcases (ok p).2 with stop | ⟨adv,⟨y,src,eq⟩,_⟩
    · exact ⟨stop.incident (ok p).1.1,.inl stop⟩
    · exact ⟨⟨(y,f p),src,eq,rfl⟩,.inr adv⟩
  · intro p q
    rw [← real p, ← real q]
    intro ap aq
    by_cases e : p.val.1 = q.val.1
    · exact .inl ⟨e,ready.2 p (sub p.property) q (sub q.property) e ap aq⟩
    obtain ⟨j,first⟩ := first_exists e
    have parity := σ.parity (ok p).1.2 (ok q).1.2 first
    obtain ⟨u,mu,pu⟩ := (move p ap).2.2
    obtain ⟨v,mv,pv⟩ := (move q aq).2.2
    exact .inr ⟨e,j,u,v,first,mu,mv,pu.trans parity.symm,pv.trans parity.symm⟩

theorem Hit.success {K f} (hit : Hit F K f) (ha : k ≤ a) (ah : a < h) (hn : h ≤ n)
    (ready : Ready F σ a h K f) : Success F := by
  obtain ⟨D,mem,pass⟩ := hit.pass ready
  exact ⟨D,mem,a,h,ha,ah,hn,pass⟩

def Endgame (F : Family k n) (σ : Strategy s n) (K : Finset (Start k n))
    (f : Start k n → Col k n) : Prop :=
  Hit F K f ∧ ∀ a h, k ≤ a → a < h → h ≤ n → Ready F σ a h K f → Success F

theorem finite_reduction (rich : Rich F) (hk : 4 ≤ k) (hn : k < n) (σ : Strategy s n)
    (f : Start k n → Col k n) :
    Nonempty (Tree (Legal F σ) (Endgame F σ) ∅ f (k^2)) := by
  obtain ⟨t⟩ := rich.tree hk hn σ f
  exact t.weaken fun _ _ hit => ⟨hit,fun _ _ ha ah hl ready => hit.success ha ah hl ready⟩

end Cardinals.FourthMark
