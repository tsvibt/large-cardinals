module

public import Cardinals.Triples.TreeForest
public import Cardinals.Triples.UltraInaccessible

/-!
# Internal cardinal bounds below an inaccessible ordinal

All injections, choices and ordinal bounds are sets in the membership model.
In particular, the short union argument uses the model's regularity clause.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Iteration
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {μ X Y Z D S I E T x y a b s : V}

local macro "card_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

open Cardinals.Triples.Positive (at_argument)

/-- Cardinality strictly below μ, expressed using ordinal bounds in μ. -/
def Short (μ X : V) : Prop := ∃ b ∈ μ, CardLE X b

instance short_def : ℒₛₑₜ-relation[V] Short := by unfold Short; card_def

/-- Codes may be nonunique. A definable relation suffices, provided no
code is shared by two distinct elements. -/
theorem card_of_codes (R : V → V → Prop) (dR : ℒₛₑₜ-relation R)
    (tot : ∀ x ∈ X, ∃ y ∈ Y, R x y)
    (uniq : ∀ x ∈ X, ∀ z ∈ X, ∀ y, R x y → R z y → x = z) : CardLE X Y := by
  obtain ⟨f,hf,v⟩ := Huge.bounded_choice X Y R dR tot
  refine ⟨f,hf,?_⟩
  intro x z y a b
  have hx := (mem_of_mem_functions hf a).1
  have hz := (mem_of_mem_functions hf b).1
  exact uniq x hx z hz y (Huge.value_eq hf a ▸ v x hx) (Huge.value_eq hf b ▸ v z hz)

theorem card_power (h : CardLE X Y) : CardLE (℘ X) (℘ Y) := by
  obtain ⟨f,hf,inj⟩ := h
  let R (s t : V) := ∀ y, y ∈ t ↔ ∃ x ∈ s, f ‘ x = y
  apply card_of_codes R (by unfold R; card_def)
  · intro s hs
    obtain ⟨t,ht⟩ := replacement_exists s (fun x => f ‘ x) (by definability)
    refine ⟨t,mem_power_iff.mpr ?_,fun y => by simpa [eq_comm] using ht y⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (ht y).mp hy
    exact (at_argument hf (mem_power_iff.mp hs _ hx)).2
  · intro s hs t ht z rs rt
    have test (u : V) (hu : u ∈ ℘ X) (r : R u z) (x : V) (hx : x ∈ X) :
        x ∈ u ↔ f ‘ x ∈ z := by
      rw [r]
      refine ⟨fun m => ⟨x,m,rfl⟩,?_⟩
      rintro ⟨y,hy,eq⟩
      exact Huge.inj_eval hf inj (mem_power_iff.mp hu _ hy) hx eq ▸ hy
    ext x
    exact ⟨fun m => (test t ht rt x (mem_power_iff.mp hs _ m)).mpr
        ((test s hs rs x (mem_power_iff.mp hs _ m)).mp m),
      fun m => (test s hs rs x (mem_power_iff.mp ht _ m)).mpr
        ((test t ht rt x (mem_power_iff.mp ht _ m)).mp m)⟩

theorem card_product {B C : V} (h : CardLE X B) (k : CardLE Y C) :
    CardLE (X ×ˢ Y) (B ×ˢ C) := by
  obtain ⟨f,hf,fi⟩ := h
  obtain ⟨g,hg,gi⟩ := k
  let R (p q : V) := ∃ x ∈ X, ∃ y ∈ Y, p = ⟨x,y⟩ₖ ∧ q = ⟨f ‘ x,g ‘ y⟩ₖ
  apply card_of_codes R (by unfold R; card_def)
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
    exact ⟨_,kpair_mem_iff.mpr ⟨(at_argument hf hx).2,(at_argument hg hy).2⟩,x,hx,y,hy,rfl,rfl⟩
  · rintro _ _ _ _ _ ⟨x,hx,y,hy,rfl,rfl⟩ ⟨u,hu,v,hv,rfl,eq⟩
    obtain ⟨a,b⟩ := kpair_iff.mp eq
    rw [Huge.inj_eval hf fi hx hu a,Huge.inj_eval hg gi hy hv b]

namespace Short

theorem ordinal (h : a ∈ μ) : Short μ a := ⟨a,h,CardLE.refl _⟩

theorem mono (h : Short μ Y) (le : CardLE X Y) : Short μ X := by
  obtain ⟨b,hb,f⟩ := h
  exact ⟨b,hb,le.trans f⟩

theorem sub (h : Short μ Y) (s : X ⊆ Y) : Short μ X := h.mono (cardLE_of_subset s)

theorem power (h : Short μ X) (m : Inaccessible μ) : Short μ (℘ X) := by
  obtain ⟨b,hb,f⟩ := h
  exact mono (m.2.2.2 b hb) (card_power f)

theorem prod (h : Short μ X) (k : Short μ Y) (m : Inaccessible μ) : Short μ (X ×ˢ Y) := by
  obtain ⟨b,hb,f⟩ := h
  obtain ⟨c,hc,g⟩ := k
  have om := m.1
  have ob := IsOrdinal.of_mem hb
  have oc := IsOrdinal.of_mem hc
  obtain ⟨d,hd,bd,cd⟩ : ∃ d ∈ μ, b ⊆ d ∧ c ⊆ d := by
    rcases IsOrdinal.subset_or_supset b c with s|s
    · exact ⟨_,hc,s,subset_refl _⟩
    exact ⟨_,hb,subset_refl _,s⟩
  apply mono _ (card_product f g)
  apply ((ordinal hd).power m |>.power m).sub
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
  have a := bd _ hx
  have b := cd _ hy
  simp [kpair,subset_def,a,b]

/-- A short union of short fibers is short. The sets covering the fibers
may contain extra elements. No definable choice of these sets is needed. -/
theorem cover (m : Inaccessible μ) (ha : a ∈ μ) (R : V → V → Prop)
    (dR : ℒₛₑₜ-relation R) (cov : ∀ x ∈ X, ∃ i ∈ a, R i x)
    (each : ∀ i ∈ a, ∃ Y, Short μ Y ∧ ∀ x ∈ X, R i x → x ∈ Y) : Short μ X := by
  let P (i b : V) := ∃ Y, CardLE Y b ∧ ∀ x ∈ X, R i x → x ∈ Y
  have dP : ℒₛₑₜ-relation P := by unfold P; card_def
  obtain ⟨g,hg,sel⟩ := Huge.bounded_choice a μ P dP (by
    intro i hi
    obtain ⟨Y,⟨b,hb,f⟩,s⟩ := each i hi
    exact ⟨b,hb,Y,f,s⟩)
  obtain ⟨d,hd,bd⟩ := m.2.2.1 a ha g hg
  have om := m.1
  have od := IsOrdinal.of_mem hd
  let Q (i f : V) := ∃ Y : V, f ∈ d ^ Y ∧ Injective f ∧ ∀ x ∈ X, R i x → x ∈ Y
  obtain ⟨_,F,_,pick⟩ := Huge.internal_choice a Q (by unfold Q; card_def)
  have at_i (i : V) (hi : i ∈ a) : Q i (F ‘ i) := by
    apply pick i hi
    obtain ⟨Y,le,c⟩ := sel i hi
    obtain ⟨f,hf,inj⟩ := le.trans (cardLE_of_subset (od.transitive _ (bd _ hi)))
    exact ⟨f,Y,hf,inj,c⟩
  let C (x p : V) := ∃ i ∈ a, R i x ∧ p = ⟨i,(F ‘ i) ‘ x⟩ₖ
  apply ((ordinal ha).prod (ordinal hd) m).mono
  apply card_of_codes C (by unfold C; card_def)
  · intro x hx
    obtain ⟨i,hi,t⟩ := cov _ hx
    obtain ⟨_,hf,_,sub⟩ := at_i _ hi
    exact ⟨_,kpair_mem_iff.mpr ⟨hi,(at_argument hf (sub _ hx t)).2⟩,i,hi,t,rfl⟩
  · rintro x hx y hy _ ⟨i,hi,r,rfl⟩ ⟨j,_,q,e⟩
    obtain ⟨rfl,eq⟩ := kpair_iff.mp e
    obtain ⟨_,hf,inj,sub⟩ := at_i _ hi
    exact Huge.inj_eval hf inj (sub _ hx r) (sub _ hy q) eq

theorem union (h : Short μ X) (k : Short μ Y) (m : Inaccessible μ) :
    Short μ (X ∪ Y) := by
  let R (i x : V) := (i = 0 ∧ x ∈ X) ∨ (i ≠ 0 ∧ x ∈ Y)
  apply cover m m.2.1 R (by unfold R; card_def)
  · intro x hx
    rcases mem_union_iff.mp hx with p|p
    · exact ⟨_,zero_mem_ω,.inl ⟨rfl,p⟩⟩
    exact ⟨_,ω_succ_closed zero_mem_ω,.inr ⟨(ne_of_mem (mem_succ_self _)).symm,p⟩⟩
  · intro i _
    by_cases e : i = 0
    · exact ⟨X,h,fun _ _ p => (p.resolve_right (fun q => q.1 e)).2⟩
    exact ⟨Y,k,fun _ _ p => (p.resolve_left (fun q => e q.1)).2⟩

theorem singleton (m : Inaccessible μ) (x : V) : Short μ ({x} : V) := by
  apply (ordinal m.2.1).mono
  apply card_of_codes (fun _ y => y = 0) (by card_def)
  · exact fun _ _ => ⟨0,zero_mem_ω,rfl⟩
  exact fun _ a _ b _ _ _ => (mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm

theorem add_point (h : Short μ X) (m : Inaccessible μ) (x : V) :
    Short μ (insert x X) := by
  apply ((singleton m x).union h m).sub
  intro z hz
  simpa only [mem_union_iff,mem_singleton_iff] using (mem_insert.mp hz)

/-- The address alphabet only needs the empty word and prefixing by D.
Every construction is bounded by the model's own ω. -/
theorem words (h : Short μ D) (m : Inaccessible μ) : ∃ X, Short μ X ∧ ∅ ∈ X ∧
    ∀ i ∈ D, ∀ a ∈ X, ⟨i,a⟩ₖ ∈ X := by
  let S := insert (∅ : V) D
  let g := Addresses.growth.result ![S]
  have dg : ℒₛₑₜ-function₁ g := Addresses.growth_def S
  have start : g 0 = S := Addresses.growth.result_zero ![S]
  have step (i : V) (hi : i ∈ (ω : V)) :
      g (succ i) = g i ∪ (g i ×ˢ g i) := Addresses.growth.result_succ ![S] hi
  have bound : ∀ i ∈ (ω : V), Short μ (g i) ∧ D ⊆ g i := by
    refine naturalNumber_induction _ (by card_def) ?_ ?_
    · rw [start]
      exact ⟨h.add_point m _,fun _ hi => mem_insert.mpr (.inr hi)⟩
    intro i hi ih
    rw [step _ hi]
    exact ⟨ih.1.union (ih.1.prod ih.1 m) m,fun _ a => mem_union_iff.mpr (.inl (ih.2 _ a))⟩
  obtain ⟨T,hT⟩ := replacement_exists ω g dg
  let X := ⋃ˢ T
  have spec (x : V) : x ∈ X ↔ ∃ i ∈ (ω : V), x ∈ g i := by
    simp [X,mem_sUnion_iff,hT]
  refine ⟨X,cover m m.2.1 (fun i x => x ∈ g i) (by card_def)
    (fun _ => (spec _).mp) (fun i hi => ⟨_,(bound i hi).1,fun _ _ p => p⟩),
    (spec _).mpr ⟨_,zero_mem_ω,by rw [start]; simp [S]⟩,?_⟩
  intro i hi a ha
  obtain ⟨j,hj,v⟩ := (spec _).mp ha
  refine (spec _).mpr ⟨_,ω_succ_closed hj,?_⟩
  rw [step _ hj]
  exact mem_union_iff.mpr (.inr (kpair_mem_iff.mpr ⟨(bound j hj).2 _ hi,v⟩))

end Short
end Cardinals.Triples.Trees
end
