module

public import Cardinals.Triples.UltraSeed

/-!
# Order types of prefixes of a mask

The enumeration of a mask is a set function in an arbitrary model of ZFC.
The length at t is the internal initial segment of indices whose images
are in t. No external well-order of the model's ordinals is used.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {A B a b r q s t u i : V}

/-- An explicit witness for the order type of A. -/
structure MaskEnum (a r A : V) : Prop where
  bij : Bij a r A
  order : ∀ i ∈ r, ∀ j ∈ r, i ∈ j ↔ a ‘ i ∈ a ‘ j

theorem MaskEnum.orderType (e : MaskEnum a r A) : OrderType A r :=
  ⟨a,e.bij,e.order⟩

theorem orderType_iff : OrderType A r ↔ ∃ a, MaskEnum a r A :=
  ⟨fun ⟨a,f,o⟩ => ⟨a,f,o⟩,fun ⟨_,e⟩ => e.orderType⟩

theorem identity_at (hi : i ∈ r) : (identity r) ‘ i = i :=
  value_eq (identity_mem_function r) (kpair_mem_identity_iff.mpr ⟨hi,rfl⟩)

theorem MaskEnum.initial (r : V) : MaskEnum (identity r) r r := by
  refine ⟨⟨identity_mem_function r,identity_injective r,?_⟩,?_⟩
  · apply subset_antisymm (range_subset_of_mem_function (identity_mem_function r))
    exact fun i hi => mem_range_iff.mpr ⟨i,kpair_mem_identity_iff.mpr ⟨hi,rfl⟩⟩
  intro i hi j hj
  rw [identity_at hi,identity_at hj]

/-- Two increasing enumerations of the same set assign the same index
to a common value. -/
theorem MaskEnum.index_unique [or' : IsOrdinal r] [oq : IsOrdinal q]
    (e : MaskEnum a r A) (f : MaskEnum b q A)
    {i j : V} (hi : i ∈ r) (hj : j ∈ q) (eq : a ‘ i = b ‘ j) : i = j := by
  suffices ∀ x ∈ r, ∀ y ∈ q, a ‘ x = b ‘ y → x = y from this _ hi _ hj eq
  refine set_induction (fun x => x ∈ r → ∀ y ∈ q, a ‘ x = b ‘ y → x = y)
    (by definability) ?_
  intro x ih hx y hy same
  ext z
  constructor
  · intro zx
    have zr := or'.transitive _ hx _ zx
    obtain ⟨w,wq,h⟩ := f.bij.onto (e.bij.into zr)
    have wy := (f.order _ wq _ hy).mpr (by rw [h,← same]; exact (e.order _ zr _ hx).mp zx)
    exact (ih z zx zr w wq h.symm).symm ▸ wy
  · intro zy
    have zq := oq.transitive _ hy _ zy
    obtain ⟨w,wr,h⟩ := e.bij.onto (f.bij.into zq)
    have wx := (e.order _ wr _ hx).mpr (by rw [h,same]; exact (f.order _ zq _ hy).mp zy)
    exact ih w wx wr z zq h ▸ wx

theorem MaskEnum.domain_le [IsOrdinal r] [IsOrdinal q]
    (e : MaskEnum a r A) (f : MaskEnum b q A) : r ⊆ q := by
  intro i hi
  obtain ⟨j,hj,eq⟩ := f.bij.onto (e.bij.into hi)
  exact (e.index_unique f hi hj eq.symm).symm ▸ hj

theorem orderType_unique [IsOrdinal r] [IsOrdinal q] (e : OrderType A r)
    (f : OrderType A q) : r = q := by
  obtain ⟨_,a⟩ := orderType_iff.mp e
  obtain ⟨_,b⟩ := orderType_iff.mp f
  exact subset_antisymm (a.domain_le b) (b.domain_le a)

/-- An increasing enumeration never moves an ordinal to a smaller one. -/
theorem MaskEnum.extensive [or' : IsOrdinal r] [IsOrdinal s]
    (e : MaskEnum a r A) (sub : A ⊆ s) : ∀ i ∈ r, i ⊆ a ‘ i := by
  refine set_induction (fun x => x ∈ r → x ⊆ a ‘ x) (by definability) ?_
  intro x ih hx y hy
  have yr := or'.transitive _ hx _ hy
  have oy := IsOrdinal.of_mem yr
  have ov := IsOrdinal.of_mem (sub _ (e.bij.into yr))
  have ow := IsOrdinal.of_mem (sub _ (e.bij.into hx))
  have lt := (e.order _ yr _ hx).mp hy
  rcases IsOrdinal.subset_iff.mp (ih _ hy yr) with h | h
  · exact h.symm ▸ lt
  · exact ow.transitive _ lt _ h

theorem orderType_le [IsOrdinal r] [os : IsOrdinal s]
    (e : OrderType A r) (sub : A ⊆ s) : r ⊆ s := by
  obtain ⟨a,ea⟩ := orderType_iff.mp e
  intro x hx
  have ax := sub _ (ea.bij.into hx)
  have ox := IsOrdinal.of_mem hx
  have oy := IsOrdinal.of_mem ax
  rcases IsOrdinal.subset_iff.mp (ea.extensive sub x hx) with h | h
  · exact h.symm ▸ ax
  · exact os.transitive _ ax _ h

/-- The length q of the restriction at t. No width parameter is needed. -/
def MaskPrefix (A t q : V) : Prop := IsOrdinal q ∧ OrderType (A ∩ t) q

def MaskPrefix.dfn : SetTheorySemisentence 3 :=
  f“A t q. !IsOrdinal.dfn q ∧ !OrderType.dfn (!inter.dfn A t) q”

instance MaskPrefix.defined : ℒₛₑₜ-relation₃[V] MaskPrefix via MaskPrefix.dfn :=
  ⟨fun _ => by simp [dfn, MaskPrefix]⟩

instance MaskPrefix.definable : ℒₛₑₜ-relation₃[V] MaskPrefix :=
  MaskPrefix.defined.to_definable

/-- Keep all indices with image strictly below the cut. -/
def prefixLength (a r t : V) := sep r (fun i => a ‘ i ∈ t) (by definability)

theorem mem_prefixLength : i ∈ prefixLength a r t ↔ i ∈ r ∧ a ‘ i ∈ t :=
  mem_sep_iff

theorem MaskEnum.prefix_ordinal [or' : IsOrdinal r] [ot : IsOrdinal t]
    (e : MaskEnum a r A) : IsOrdinal (prefixLength a r t) := by
  refine IsOrdinal.of_transitive_of_isOrdinal ⟨?_⟩
    (fun x hx => IsOrdinal.of_mem (mem_prefixLength.mp hx).1)
  intro i hi j ji
  obtain ⟨ir,it⟩ := mem_prefixLength.mp hi
  have jr := or'.transitive _ ir _ ji
  exact mem_prefixLength.mpr ⟨jr,ot.transitive _ it _ ((e.order _ jr _ ir).mp ji)⟩

/-- Restricting the original graph enumerates precisely the prefix. -/
theorem MaskEnum.clip (e : MaskEnum a r A) (t : V) :
    MaskEnum (a ↾ (prefixLength a r t)) (prefixLength a r t) (A ∩ t) ∧
      ∀ i ∈ prefixLength a r t, (a ↾ (prefixLength a r t)) ‘ i = a ‘ i := by
  let q := prefixLength a r t
  have sub : q ⊆ r := fun _ hi => (mem_prefixLength.mp hi).1
  have fi := IsFunction.of_mem e.bij.1
  have dom : domain (a ↾ q) = q := by
    rw [domain_restrict_eq,domain_eq_of_mem_function e.bij.1,inter_eq_right_of_subset sub]
  have ran : range (a ↾ q) = A ∩ t := by
    ext y
    rw [mem_range_iff,mem_inter_iff]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨pair,iq⟩ := kpair_mem_restrict_iff.mp hi
      obtain ⟨ir,it⟩ := mem_prefixLength.mp iq
      rw [← value_eq e.bij.1 pair]
      exact ⟨e.bij.into ir,it⟩
    · rintro ⟨ya,yt⟩
      rw [← e.bij.2.2] at ya
      obtain ⟨i,pair⟩ := mem_range_iff.mp ya
      have ir := (mem_of_mem_functions e.bij.1 pair).1
      exact ⟨i,kpair_mem_restrict_iff.mpr ⟨pair,mem_prefixLength.mpr
        ⟨ir,by rwa [value_eq e.bij.1 pair]⟩⟩⟩
  have g : a ↾ q ∈ (A ∩ t) ^ q := by
    simpa only [dom,ran] using IsFunction.mem_function (a ↾ q)
  have read (i : V) (hi : i ∈ q) : (a ↾ q) ‘ i = a ‘ i := by
    obtain ⟨x,_,v⟩ := exists_of_mem_function g i hi
    exact (value_eq g v).trans (value_eq e.bij.1 ((kpair_mem_restrict_iff.mp v).1)).symm
  refine ⟨⟨⟨g,?_,ran⟩,?_⟩,read⟩
  · exact fun i j y h k => e.bij.2.1 i j y (kpair_mem_restrict_iff.mp h).1
      (kpair_mem_restrict_iff.mp k).1
  · intro i hi j hj
    rw [read i hi,read j hj]
    exact e.order _ (sub _ hi) _ (sub _ hj)

theorem MaskEnum.unique [IsOrdinal r] (e : MaskEnum a r A) (f : MaskEnum b r A) :
    a = b := by
  apply function_ext e.bij.1 f.bij.1
  intro i hi x hx p
  rw [← f.bij.2.2] at hx
  obtain ⟨j,hj⟩ := mem_range_iff.mp hx
  have eq := e.index_unique f hi (mem_of_mem_functions f.bij.1 hj).1
    ((value_eq e.bij.1 p).trans (value_eq f.bij.1 hj).symm)
  exact eq.symm ▸ hj

theorem MaskEnum.prefix [IsOrdinal r] (e : MaskEnum a r A) (t : V) [IsOrdinal t] :
    MaskPrefix A t (prefixLength a r t) :=
  ⟨e.prefix_ordinal,(e.clip t).1.orderType⟩

theorem MaskPrefix.unique (p : MaskPrefix A t q) (p' : MaskPrefix A t r) : q = r := by
  have oq := p.1
  have or' := p'.1
  exact orderType_unique p.2 p'.2

theorem mask_prefix [IsOrdinal r] (h : OrderType A r) (t : V) [IsOrdinal t] :
    ∃! q, MaskPrefix A t q := by
  obtain ⟨a,e⟩ := orderType_iff.mp h
  exact ⟨_,e.prefix t,fun _ p => p.unique (e.prefix t)⟩

namespace MaskPrefix

theorem le [IsOrdinal t] (p : MaskPrefix A t q) : q ⊆ t := by
  have oq := p.1
  exact orderType_le p.2 (fun _ h => (mem_inter_iff.mp h).2)

theorem mem_iff [IsOrdinal r] [IsOrdinal t] (p : MaskPrefix A t q) (e : MaskEnum a r A)
    (i : V) : i ∈ q ↔ i ∈ r ∧ a ‘ i ∈ t := by
  rw [p.unique (e.prefix t)]
  exact mem_prefixLength

theorem le_length [IsOrdinal r] [IsOrdinal t] (p : MaskPrefix A t q)
    (h : OrderType A r) : q ⊆ r := by
  obtain ⟨a,e⟩ := orderType_iff.mp h
  exact fun i hi => ((p.mem_iff e i).mp hi).1

theorem full [IsOrdinal t] (p : MaskPrefix A t q) (eq : A ∩ t = t) : q = t := by
  have oq := p.1
  have h := p.2
  rw [eq] at h
  exact orderType_unique h (MaskEnum.initial t).orderType

theorem nested (p : MaskPrefix A u q) (sub : u ⊆ t) : MaskPrefix (A ∩ t) u q := by
  unfold MaskPrefix
  rw [inter_assoc,inter_eq_right_of_subset sub]
  exact p

theorem mono [IsOrdinal u] (p : MaskPrefix A u q) (p' : MaskPrefix A t r)
    (sub : u ⊆ t) : q ⊆ r := by
  have or' := p'.1
  exact (p.nested sub).le_length p'.2

theorem whole [IsOrdinal r] (h : OrderType A r) (sub : A ⊆ t) : MaskPrefix A t r :=
  ⟨inferInstance,by rwa [inter_eq_left_of_subset sub]⟩

theorem clip [IsOrdinal r] [IsOrdinal t] (p : MaskPrefix A t q) (e : MaskEnum a r A) :
    MaskEnum (a ↾ q) q (A ∩ t) ∧ ∀ i ∈ q, (a ↾ q) ‘ i = a ‘ i := by
  rw [p.unique (e.prefix t)]
  exact e.clip t

end MaskPrefix

end Cardinals.Triples.Trees
end
