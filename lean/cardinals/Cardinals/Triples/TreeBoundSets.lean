module

public import Cardinals.Triples.UltraChoice

/-! Bounding sets by membership diagrams. The index set X is a set in the
given model. A small object is a point in the transitive image of some
map on X. The map need not be injective. Its entire membership diagram
fits in the powerset of X × X, and each pointed diagram determines at
most one object by membership induction in the source. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {X T x y f g E i j : V}

/-- Evaluating the set code f on X yields a transitive family. -/
def Down (X f : V) : Prop :=
  ∀ i ∈ X, ∀ z ∈ f ‘ i, ∃ j ∈ X, f ‘ j = z

def Down.dfn : SetTheorySemisentence 2 :=
  f“X f. ∀ i ∈ X, ∀ z ∈ !value.dfn f i, ∃ j ∈ X, !value.dfn f j = z”

instance Down.defined : ℒₛₑₜ-relation[V] Down via Down.dfn :=
  ⟨fun _ => by simp [dfn,Down]⟩

instance Down.definable : ℒₛₑₜ-relation[V] Down := Down.defined.to_definable

def Small (X x : V) : Prop :=
  ∃ f, Down X f ∧ ∃ i ∈ X, f ‘ i = x

def Small.dfn : SetTheorySemisentence 2 :=
  f“X x. ∃ f, !Down.dfn X f ∧ ∃ i ∈ X, !value.dfn f i = x”

instance Small.defined : ℒₛₑₜ-relation[V] Small via Small.dfn :=
  ⟨fun _ => by simp [dfn,Small]⟩

instance Small.definable : ℒₛₑₜ-relation[V] Small := Small.defined.to_definable

def Diagram (X E f : V) : Prop :=
  Down X f ∧ ∀ i ∈ X, ∀ j ∈ X, (⟨i,j⟩ₖ ∈ E ↔ f ‘ i ∈ f ‘ j)

def Diagram.dfn : SetTheorySemisentence 3 :=
  f“X E f. !Down.dfn X f ∧ ∀ i ∈ X, ∀ j ∈ X,
    (!kpair.dfn i j ∈ E ↔ !value.dfn f i ∈ !value.dfn f j)”

instance Diagram.defined : ℒₛₑₜ-relation₃[V] Diagram via Diagram.dfn :=
  ⟨fun _ => by simp [dfn,Diagram]⟩

instance Diagram.definable : ℒₛₑₜ-relation₃[V] Diagram := Diagram.defined.to_definable

theorem Down.diagram (d : Down X f) : ∃ E ∈ ℘ (X ×ˢ X), Diagram X E f := by
  obtain ⟨E,hE⟩ := separation_exists (X ×ˢ X)
    (fun p => ∃ i j, p = ⟨i,j⟩ₖ ∧ f ‘ i ∈ f ‘ j) (by definability)
  refine ⟨E,mem_power_iff.mpr (fun _ h => ((hE _).mp h).1),d,?_⟩
  intro i hi j hj
  rw [hE]
  simp [hi,hj]

theorem Diagram.agree (a : Diagram X E f) (b : Diagram X E g) (hi : i ∈ X) :
    f ‘ i = g ‘ i := by
  let P (z : V) := ∀ i ∈ X, f ‘ i = z → z = g ‘ i
  suffices ∀ z, P z from this _ i hi rfl
  refine Huge.set_induction P (by unfold P; definability) ?_
  intro z ih i hi eq
  subst z
  apply mem_ext_iff.mpr
  intro w
  constructor
  · intro hw
    obtain ⟨j,hj,rfl⟩ := a.1 _ hi _ hw
    rw [ih _ hw _ hj rfl]
    exact (b.2 _ hj _ hi).mp ((a.2 _ hj _ hi).mpr hw)
  · intro hw
    obtain ⟨j,hj,rfl⟩ := b.1 _ hi _ hw
    have mem := (a.2 _ hj _ hi).mp ((b.2 _ hj _ hi).mpr hw)
    rwa [ih _ mem _ hj rfl] at mem

/-- Decode only diagrams that have a realization. The membership induction
above gives uniqueness without any assumption on external well-foundedness. -/
theorem small_set (X : V) : ∃ B : V, ∀ x, x ∈ B ↔ Small X x := by
  let R (p x : V) := ∃ i ∈ X, ∃ E : V, p = ⟨i,E⟩ₖ ∧ ∃ f, Diagram X E f ∧ f ‘ i = x
  have d : ℒₛₑₜ-relation R := by unfold R; definability
  obtain ⟨A,hA⟩ := separation_exists (X ×ˢ ℘ (X ×ˢ X)) (fun p => ∃ x, R p x)
    (by definability)
  have uq (p : V) (hp : p ∈ A) : ∃! x, R p x := by
    obtain ⟨x,hx⟩ := ((hA _).mp hp).2
    refine ⟨x,hx,?_⟩
    rintro y ⟨i,hi,E,rfl,f,a,rfl⟩
    obtain ⟨j,_,F,eq,g,b,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
    exact a.agree b hi
  obtain ⟨B,hB⟩ := replacement_rel_exists_of_mem_existsUnique A R uq d
  refine ⟨B,fun x => (hB _).trans ?_⟩
  constructor
  · rintro ⟨_,_,i,hi,_,_,f,a,rfl⟩
    exact ⟨f,a.1,i,hi,rfl⟩
  · rintro ⟨f,a,i,hi,rfl⟩
    obtain ⟨E,hE,g⟩ := a.diagram
    have r : R ⟨i,E⟩ₖ (f ‘ i) := ⟨i,hi,E,rfl,f,g,rfl⟩
    exact ⟨_,(hA _).mpr ⟨kpair_mem_iff.mpr ⟨hi,hE⟩,_,r⟩,r⟩


/-- Realize a partial functional relation on X, with empty value at all
unassigned positions. -/
theorem partial_map (X : V) (R : V → V → Prop) (d : ℒₛₑₜ-relation R)
    (uniq : ∀ i ∈ X, ∀ x y, R i x → R i y → x = y) :
    ∃ f : V, (∀ i ∈ X, ∀ x, R i x → f ‘ i = x) ∧
      ∀ i ∈ X, f ‘ i = ∅ ∨ R i (f ‘ i) := by
  let S (i y : V) := R i y ∨ (¬∃ z, R i z) ∧ y = ∅
  have dS : ℒₛₑₜ-relation S := by unfold S; definability
  obtain ⟨_,f,_,sel⟩ := Huge.internal_choice X S dS
  have ok (i : V) (hi : i ∈ X) : S i (f ‘ i) := by
    apply sel _ hi
    by_cases h : ∃ y, R i y
    · obtain ⟨y,r⟩ := h
      exact ⟨y,.inl r⟩
    · exact ⟨∅,.inr ⟨h,rfl⟩⟩
  refine ⟨f,?_,fun i hi => (ok i hi).symm.imp_left And.right⟩
  intro i hi x hx
  rcases ok i hi with a|a
  · exact uniq _ hi _ _ a hx
  · exact (a.1 ⟨x,hx⟩).elim

/-- The only properties of the set of addresses used for combining maps.
The empty set names the root. An ordered pair names a point in a component. -/
structure Addresses (X : V) : Prop where
  root : ∅ ∈ X
  pair : ∀ a ∈ X, ∀ b ∈ X, ⟨a,b⟩ₖ ∈ X

theorem pair_ne_root (a b : V) : ⟨a,b⟩ₖ ≠ (∅ : V) := by
  intro eq
  have h : ({a} : V) ∈ ⟨a,b⟩ₖ := by simp [kpair]
  rw [eq] at h
  exact not_mem_empty h

/-- A set of small objects is small if its members are indexed by a
partial map on X. Combine the small diagrams by prefixing their indices. -/
theorem Addresses.combine (h : Addresses X) (x : V)
    (L : V → V → Prop) (dL : ℒₛₑₜ-relation L)
    (uniq : ∀ i a b, L i a → L i b → a = b)
    (cover : ∀ y ∈ x, ∃ i ∈ X, L i y)
    (sm : ∀ y ∈ x, Small X y) : Small X x := by
  let R (y f : V) := Down X f ∧ ∃ j ∈ X, f ‘ j = y
  have dR : ℒₛₑₜ-relation R := by unfold R; definability
  obtain ⟨_,F,_,sel⟩ := Huge.internal_choice x R dR
  have rep (y : V) (hy : y ∈ x) : R y (F ‘ y) := sel y hy (sm y hy)
  let P (a v : V) := (a = ∅ ∧ v = x) ∨
    ∃ i ∈ X, ∃ j ∈ X, ∃ y ∈ x, L i y ∧ a = ⟨i,j⟩ₖ ∧ v = (F ‘ y) ‘ j
  have dP : ℒₛₑₜ-relation P := by unfold P; definability
  have det (a : V) (_ : a ∈ X) (u v : V) (hu : P a u) (hv : P a v) : u = v := by
    rcases hu with ⟨rfl,rfl⟩|⟨i,_,j,_,y,_,liy,rfl,rfl⟩
    · rcases hv with ⟨_,rfl⟩|⟨i,_,j,_,_,_,_,eq,_⟩
      · rfl
      · exact (pair_ne_root _ _ eq.symm).elim
    · rcases hv with ⟨eq,_⟩|⟨p,_,q,_,z,_,lpz,eq,rfl⟩
      · exact (pair_ne_root _ _ eq).elim
      · obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
        rw [uniq i y z liy lpz]
  obtain ⟨f,look,vals⟩ := partial_map X P dP det
  have entry (i : V) (hi : i ∈ X) (j : V) (hj : j ∈ X) (y : V) (hy : y ∈ x)
      (a : L i y) : f ‘ ⟨i,j⟩ₖ = (F ‘ y) ‘ j :=
    look _ (h.pair i hi j hj) _ (.inr ⟨i,hi,j,hj,y,hy,a,rfl,rfl⟩)
  refine ⟨f,?_,_,h.root,look _ h.root _ (.inl ⟨rfl,rfl⟩)⟩
  intro a ha z hz
  rcases vals a ha with e|⟨_,e⟩|⟨i,hi,j,hj,y,hy,liy,_,e⟩
  · rw [e] at hz
    exact (not_mem_empty hz).elim
  · rw [e] at hz
    obtain ⟨i,hi,liz⟩ := cover z hz
    obtain ⟨j,hj,eq⟩ := (rep z hz).2
    exact ⟨_,h.pair _ hi _ hj,(entry i hi j hj z hz liz).trans eq⟩
  · rw [e] at hz
    obtain ⟨k,hk,eq⟩ := (rep y hy).1 j hj z hz
    exact ⟨_,h.pair _ hi _ hk,(entry i hi k hk y hy liy).trans eq⟩


end Cardinals.Triples.Trees
end
