module

public import Cardinals.Triples.Iteration
public import Foundation.FirstOrder.SetTheory.Recursion

/-!
# One list step forces inaccessibility at the cut

All objects, including the cofinal homogeneous sets, are sets of an arbitrary
membership model. The first part uses Zermelo theory. Regularity follows by
coding the cuts of a proposed cofinal sequence. Equal rows above a fixed
ordinal b rule out any injection of the cut into the powerset of b.
The second part uses choice and transfinite recursion inside ZFC to compare
those sizes, then proves the scheme equivalence at every positive block count.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Positive
open Iteration

variable {V : Type*} [SetStructure V] [Nonempty V]

section Zermelo

variable [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Every point of k has a larger point below k. -/
def Limit (k : V) : Prop := ∀ x ∈ k, ∃ y ∈ k, x ∈ y

def limitDef : SetTheorySemisentence 1 := “k. ∀ x ∈ k, ∃ y ∈ k, x ∈ y”

instance limit_defined : ℒₛₑₜ-predicate[V] Limit via limitDef :=
  ⟨fun _ => by simp [Limit,limitDef]⟩

/-- The first ordinary successor in the internal hierarchy. -/
def OneStep (k : V) : Prop := k ∈ rounds 1 k (blocks 0 k)

/-- The value of a relation on a fiber with a unique member. -/
theorem value_at {f a x : V} (hx : ⟨a,x⟩ₖ ∈ f)
    (unique : ∀ y, ⟨a,y⟩ₖ ∈ f → y = x) : f ‘ a = x := by
  ext z
  simp only [value, mem_sep_iff, mem_sUnion_iff, mem_range_iff]
  constructor
  · rintro ⟨_, y, hy, h⟩
    exact unique y h ▸ hy
  · intro h
    exact ⟨⟨x,⟨a,hx⟩,h⟩, x,h,hx⟩

theorem at_argument {f k X : V} (hf : f ∈ X ^ k) {i : V} (hi : i ∈ k) :
    ⟨i, f ‘ i⟩ₖ ∈ f ∧ f ‘ i ∈ X := by
  obtain ⟨x,hx,un⟩ := exists_unique_of_mem_function hf i hi
  rw [value_at hx un]
  exact ⟨hx,(mem_of_mem_functions hf hx).2⟩

variable {k : V} [ord : IsOrdinal k]

theorem stationary_cofinal (lim : Limit k) {Y : V} (sub : Y ⊆ k)
    (st : Stationary k Y) : Cofinal k Y := by
  intro x hx
  obtain ⟨T,hT⟩ := separation_exists k (fun i => x ∈ i) (by definability)
  have club : Club k T := by
    refine ⟨fun i hi => ((hT i).mp hi).1, ?_, ?_⟩
    · intro i hi
      rcases ord.trichotomy i hi x hx with h | rfl | h
      · obtain ⟨y,hy,xy⟩ := lim x hx
        exact ⟨y,hy,(IsOrdinal.of_mem hy).transitive x xy i h,(hT y).mpr ⟨hy,xy⟩⟩
      · obtain ⟨y,hy,iy⟩ := lim i hi
        exact ⟨y,hy,iy,(hT y).mpr ⟨hy,iy⟩⟩
      · obtain ⟨y,hy,iy⟩ := lim i hi
        exact ⟨y,hy,iy,(hT y).mpr ⟨hy,(IsOrdinal.of_mem hy).transitive i iy x h⟩⟩
    · intro d hd ne cof
      obtain ⟨i,hi⟩ := ne.nonempty
      obtain ⟨j,hj,_,t⟩ := cof i hi
      exact (hT d).mpr ⟨hd,(IsOrdinal.of_mem hd).transitive j hj x ((hT j).mp t).2⟩
  obtain ⟨y,hy,t⟩ := st T club
  exact ⟨y,sub y hy,((hT y).mp t).2,hy⟩

/-- Code the relation by Separation. This works for every internally definable
relation with parameters, even if the ordinal ordering is externally ill-founded. -/
theorem stabilize (lim : Limit k) (pos : OneStep k)
    (R : V → V → Prop) (d : ℒₛₑₜ-relation R) :
    ∃ Y : V, Y ⊆ k ∧ Cofinal k Y ∧
      ∀ a ∈ Y, ∀ b ∈ Y, a ∈ b → ∀ i ∈ a, R a i ↔ R b i := by
  have t : Iteration.Thin (blocks 0 k) k := by
    have q := ((rounds_succ zero_mem_ω k (blocks 0 k) k).mp pos).2
    simpa using q
  obtain ⟨f,hf⟩ := separation_exists (k ×ˢ k)
    (fun p => ∃ a i, p = ⟨a,i⟩ₖ ∧ R a i) (by definability)
  obtain ⟨Y,sub,c,hy⟩ := t f
  have bits (a i : V) (ha : a ∈ Y) (hi : i ∈ k) :
      ⟨a,i⟩ₖ ∈ f ↔ R a i := by
    rw [hf, kpair_mem_iff]
    constructor
    · rintro ⟨_, b, j, eq, v⟩
      obtain ⟨rfl,rfl⟩ := kpair_inj eq
      exact v
    · exact fun h => ⟨⟨sub a ha,hi⟩,a,i,rfl,h⟩
  refine ⟨Y,sub,stationary_cofinal lim sub ((blocks_zero k Y).mp hy).2,?_⟩
  intro a ha b hb ab i hi
  have ik := ord.transitive a (sub a ha) i hi
  exact ((bits a i ha ik).symm.trans (c a ha b hb ab i hi)).trans (bits b i hb ik)

/-- Compare rows at d above the length and at y above both d and the value.
A single row d thus bounds every value of the short sequence. -/
theorem regular (lim : Limit k) (pos : OneStep k) :
    ∀ b ∈ k, ∀ f ∈ k ^ b, ∃ d ∈ k, ∀ i ∈ b, f ‘ i ∈ d := by
  intro b hb f hf
  obtain ⟨Y,_,cof,c⟩ := stabilize lim pos (fun a i => f ‘ i ∈ a) (by definability)
  obtain ⟨d,hd,bd,dy⟩ := cof b hb
  refine ⟨d,hd,?_⟩
  intro i hi
  have vi := (at_argument hf hi).2
  rcases ord.trichotomy (f ‘ i) vi d hd with h | h | h
  · exact h
  · obtain ⟨y,hy,e,yy⟩ := cof d hd
    exact (c d dy y yy e i ((IsOrdinal.of_mem hd).transitive b bd i hi)).mpr (h.symm ▸ e)
  · obtain ⟨y,hy,e,yy⟩ := cof (f ‘ i) vi
    have a := (IsOrdinal.of_mem hy).transitive _ e _ h
    exact (c d dy y yy a i ((IsOrdinal.of_mem hd).transitive b bd i hi)).mpr e

/-- Two members of the homogeneous set above b have identical images. -/
theorem no_injection (lim : Limit k) (pos : OneStep k) :
    ∀ b ∈ k, ¬CardLE k (℘ b) := by
  rintro b hb ⟨f,hf,inj⟩
  obtain ⟨Y,_,cof,c⟩ := stabilize lim pos (fun a i => i ∈ f ‘ a) (by definability)
  obtain ⟨x,hx,bx,xy⟩ := cof b hb
  obtain ⟨y,hy,e,yy⟩ := cof x hx
  obtain ⟨px,sx⟩ := at_argument hf hx
  obtain ⟨py,sy⟩ := at_argument hf hy
  have eq : f ‘ x = f ‘ y := by
    ext i
    have agree (hi : i ∈ b) := c x xy y yy e i ((IsOrdinal.of_mem hx).transitive b bx i hi)
    exact ⟨fun h => (agree (mem_power_iff.mp sx i h)).mp h,
      fun h => (agree (mem_power_iff.mp sy i h)).mpr h⟩
  rw [eq] at px
  exact ne_of_mem e (inj x y _ px py)

end Zermelo

/-! ## Comparing an arbitrary internal set with an ordinal -/

section Zermelo
variable [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A surjective enumeration by an ordinal admits an internal right inverse,
by taking the first occurrence of each element. -/
theorem cardLE_of_covered {X i f : V} [oi : IsOrdinal i] [IsFunction f]
    (cov : ∀ x ∈ X, ∃ j ∈ i, ⟨j,x⟩ₖ ∈ f) : CardLE X i := by
  obtain ⟨g,hg⟩ := separation_exists (X ×ˢ i)
    (fun p => ∃ x j, p = ⟨x,j⟩ₖ ∧ ⟨j,x⟩ₖ ∈ f ∧ ∀ l ∈ j, ⟨l,x⟩ₖ ∉ f) (by definability)
  have mem (x j : V) : ⟨x,j⟩ₖ ∈ g ↔
      (x ∈ X ∧ j ∈ i) ∧ ⟨j,x⟩ₖ ∈ f ∧ ∀ l ∈ j, ⟨l,x⟩ₖ ∉ f := by
    rw [hg, kpair_mem_iff]
    constructor
    · rintro ⟨s,x',j',eq,t⟩
      obtain ⟨rfl,rfl⟩ := kpair_inj eq
      exact ⟨s,t⟩
    · exact fun ⟨s,t⟩ => ⟨s,x,j,rfl,t⟩
  refine ⟨g,mem_function.intro (fun p hp => ((hg p).mp hp).1) ?_,?_⟩
  · intro x hx
    obtain ⟨D,hD⟩ := separation_exists i (fun j => ⟨j,x⟩ₖ ∈ f) (by definability)
    have ne : IsNonempty D := by
      obtain ⟨j,hj,v⟩ := cov x hx
      exact ⟨j,(hD j).mpr ⟨hj,v⟩⟩
    obtain ⟨j,jD,min⟩ := foundation D
    obtain ⟨ji,jx⟩ := (hD j).mp jD
    have first (l : V) (hl : l ∈ j) (v : ⟨l,x⟩ₖ ∈ f) : False :=
      min l ((hD l).mpr ⟨oi.transitive j ji l hl,v⟩) hl
    refine ⟨j,(mem x j).mpr ⟨⟨hx,ji⟩,jx,first⟩,?_⟩
    intro l hl
    obtain ⟨⟨_,li⟩,lx,u⟩ := (mem x l).mp hl
    rcases oi.trichotomy l li j ji with h | h | h
    · exact (first l h lx).elim
    · exact h
    · exact (u j h jx).elim
  · intro x y j h h'
    exact IsFunction.unique ((mem x j).mp h).2.1 ((mem y j).mp h').2.1

end Zermelo

section Choice
variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

/-- Use the actual disjoint-family choice axiom of Foundation. -/
theorem disjoint_choice (D : V) (ne : ∀ A ∈ D, IsNonempty A)
    (disj : ∀ A ∈ D, ∀ B ∈ D, (∃ z ∈ A, z ∈ B) → A = B) :
    ∃ C : V, ∀ A ∈ D, ∃! z, z ∈ C ∧ z ∈ A := by
  have c := Theory.models V 𝗔𝗖 (show Axiom.choice ∈ 𝗔𝗖 from rfl)
  simp [Axiom.choice] at c
  exact c D ne (fun A ha B hb z hz hz' => disj A ha B hb ⟨z,hz,hz'⟩)

/-- One internal relation simultaneously chooses from all nonempty subsets
of X. Tag each subset's elements by that subset before applying choice. -/
theorem selector (X : V) :
    ∃ s : V, ∀ Y : V, Y ⊆ X → IsNonempty Y → s ‘ Y ∈ Y := by
  obtain ⟨D,hD⟩ := replacement_exists ((℘ X) \ {∅}) (fun Y => {Y} ×ˢ Y) (by definability)
  have tags (Y z : V) : z ∈ ({Y} : V) ×ˢ Y ↔ ∃ x ∈ Y, z = ⟨Y,x⟩ₖ := by
    simp
  have ne (A : V) (ha : A ∈ D) : IsNonempty A := by
    obtain ⟨Y,hy,rfl⟩ := (hD A).mp ha
    have h : IsNonempty Y := by simpa using (mem_sdiff_iff.mp hy).2
    obtain ⟨x,hx⟩ := h.nonempty
    exact ⟨⟨Y,x⟩ₖ,(tags Y _).mpr ⟨x,hx,rfl⟩⟩
  have disj (A : V) (ha : A ∈ D) (B : V) (hb : B ∈ D)
      (h : ∃ z ∈ A, z ∈ B) : A = B := by
    obtain ⟨Y,_,rfl⟩ := (hD A).mp ha
    obtain ⟨Z,_,rfl⟩ := (hD B).mp hb
    obtain ⟨z,hy,hz⟩ := h
    obtain ⟨x,_,rfl⟩ := (tags Y z).mp hy
    obtain ⟨u,_,e⟩ := (tags Z _).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_inj e
    rfl
  obtain ⟨C,hC⟩ := disjoint_choice D ne disj
  obtain ⟨s,hs⟩ := separation_exists C (fun z => ∃ A, ∃ x ∈ A, z = ⟨A,x⟩ₖ) (by definability)
  refine ⟨s,?_⟩
  intro Y sub yn
  have hi : ({Y} : V) ×ˢ Y ∈ D := (hD _).mpr ⟨Y,by simp [sub,yn],rfl⟩
  obtain ⟨z,⟨cz,tz⟩,un⟩ := hC _ hi
  obtain ⟨x,hx,rfl⟩ := (tags Y z).mp tz
  have p : ⟨Y,x⟩ₖ ∈ s := (hs _).mpr ⟨cz,Y,x,hx,rfl⟩
  rw [value_at p]
  · exact hx
  · intro y hy
    obtain ⟨c,A,t,tA,eq⟩ := (hs _).mp hy
    obtain ⟨rfl,rfl⟩ := kpair_inj eq
    exact (kpair_inj (un _ ⟨c,(tags Y _).mpr ⟨y,tA,rfl⟩⟩)).2

end Choice

section ZFC
variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] {k : V} [ord : IsOrdinal k]

/-- If no shorter ordinal suffices, recursively pick an element of X outside
the range of the history. The recursion and its history are internal sets. -/
theorem ordinal_comparison (X : V) : CardLE k X ∨ ∃ i ∈ k, CardLE X i := by
  by_cases small : ∃ i ∈ k, CardLE X i
  · exact Or.inr small
  left
  obtain ⟨s,hs⟩ := selector X
  let next := fun p : V => s ‘ (X \ range p)
  have defNext : ℒₛₑₜ-function₁ next := by unfold next; definability
  obtain ⟨f,att,len⟩ := Replacement.attempt_function_exists next defNext (IsOrdinal.toOrdinal k)
  change lh f = k at len
  have funf : IsFunction f := att.1.IsFunction
  have dom : domain f = k := att.1.domain_eq.trans len
  have fresh (i : V) (hi : i ∈ k) : next (f ↾ i) ∈ X \ range (f ↾ i) := by
    apply hs _ (fun x h => (mem_sdiff_iff.mp h).1)
    by_contra ne
    have oi := IsOrdinal.of_mem hi
    apply small
    refine ⟨i,hi,cardLE_of_covered (f := f) ?_⟩
    intro x hx
    have hr : x ∈ range (f ↾ i) := by
      by_contra no
      exact ne ⟨x,mem_sdiff_iff.mpr ⟨hx,no⟩⟩
    obtain ⟨j,hj⟩ := mem_range_iff.mp hr
    obtain ⟨p,ji⟩ := kpair_mem_restrict_iff.mp hj
    exact ⟨j,ji,p⟩
  have hit {i x : V} (p : ⟨i,x⟩ₖ ∈ f) :
      i ∈ k ∧ x ∈ X ∧ x ∉ range (f ↾ i) := by
    have hi : i ∈ k := dom ▸ mem_domain_of_kpair_mem p
    have v := (att.2 i (len.symm ▸ hi) x).mp p
    exact ⟨hi,v.symm ▸ mem_sdiff_iff.mp (fresh i hi)⟩
  refine ⟨f,?_,?_⟩
  · have sub : range f ⊆ X := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_range_iff.mp hx
      exact (hit hi).2.1
    rw [← dom]
    exact mem_function_of_mem_function_of_subset (IsFunction.mem_function f) sub
  · intro i j x pi pj
    obtain ⟨hi,_,ni⟩ := hit pi
    obtain ⟨hj,_,nj⟩ := hit pj
    rcases ord.trichotomy i hi j hj with ij | ij | ij
    · exact (nj (mem_range_iff.mpr ⟨i,kpair_mem_restrict_iff.mpr ⟨pi,ij⟩⟩)).elim
    · exact ij
    · exact (ni (mem_range_iff.mpr ⟨j,kpair_mem_restrict_iff.mpr ⟨pj,ij⟩⟩)).elim

theorem strong_limit (lim : Limit k) (pos : OneStep k) :
    ∀ b ∈ k, ∃ d ∈ k, CardLE (℘ b) d :=
  fun b hb => (ordinal_comparison (k := k) (℘ b)).resolve_left (no_injection lim pos b hb)

theorem inaccessible (above : ω ∈ k) (lim : Limit k) (pos : OneStep k) :
    Inaccessible k := ⟨ord,above,regular lim pos,strong_limit lim pos⟩

end ZFC

/-! ## All positive internal block counts -/

section Blocks
variable [V↓[ℒₛₑₜ] ⊧* 𝗭]

private theorem successor_ne_zero (i : ℕ) : (ofNat (i+1) : V) ≠ 0 := by
  intro h
  have v : ofNat i ∈ (ofNat (i+1) : V) := mem_succ_self _
  rw [h,zero_def] at v
  simp at v

theorem oneStep_of_blocks {k b : V} (hb : b ∈ (ω : V)) (ne : b ≠ 0)
    (p : k ∈ blocks b k) : OneStep k := by
  have first : ∀ j ∈ (ω : V), j ≠ 0 → k ∈ blocks j k → k ∈ blocks 1 k := by
    apply naturalNumber_induction
    · definability
    · intro h
      exact (h rfl).elim
    · intro j hj ih _ h
      by_cases e : j = 0
      · subst j
        exact h
      · exact ih e (blocks_lower hj k h)
  exact ((blocks_succ zero_mem_ω k k).mp (first b hb ne p)).2 1 one_mem_ω

theorem limit_of_inaccessible {k : V} (ik : Inaccessible k) : Limit k := by
  intro x hx
  have h1 : (1 : V) ∈ k := ik.1.transitive _ ik.2.1 _ one_mem_ω
  have hf : ({⟨0,x⟩ₖ} : V) ∈ k ^ (1 : V) := by
    refine mem_function.intro ?_ ?_
    · intro p hp
      rw [mem_singleton_iff] at hp
      subst p
      exact kpair_mem_iff.mpr ⟨zero_mem_one,hx⟩
    · intro t ht
      have : t = 0 := by simpa [one_def] using ht
      subst t
      exact ⟨x,by simp,fun y h => (kpair_inj (mem_singleton_iff.mp h)).2⟩
  obtain ⟨d,hd,all⟩ := ik.2.2.1 _ h1 _ hf
  have eq := (kpair_inj (mem_singleton_iff.mp (at_argument hf zero_mem_one).1)).2
  exact ⟨d,hd,eq ▸ all 0 zero_mem_one⟩

end Blocks

section Characterization
variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

/-- The weaker ordinal hypothesis suffices at every positive internal index. -/
theorem good_iff {k b : V} (hb : b ∈ (ω : V)) (ne : b ≠ 0) :
    Good k b ↔ IsOrdinal k ∧ ω ∈ k ∧ Limit k ∧ k ∈ blocks b k := by
  constructor
  · rintro ⟨ik,_,p⟩
    exact ⟨ik.1,ik.2.1,limit_of_inaccessible ik,p⟩
  · rintro ⟨ok,above,lim,p⟩
    exact ⟨inaccessible above lim (oneStep_of_blocks hb ne p),hb,p⟩

theorem axiomAt_iff_limit (i : ℕ) :
    (V↓[ℒₛₑₜ] ⊧ axiomAt i) ↔
      ∀ a : V, IsOrdinal a → ∃ k : V, a ∈ k ∧ IsOrdinal k ∧ ω ∈ k ∧
        Limit k ∧ k ∈ blocks (ofNat (i+1)) k := by
  rw [axiomAt_iff]
  have hb : ofNat (i+1) ∈ (ω : V) := ofNat_mem_ω _
  have ne := successor_ne_zero (V := V) i
  simp only [← good_iff hb ne, Good, hb, true_and]

/-- An object-language derivation requiring just one successor of stationarity. -/
def oneStepSentence : SetTheorySentence :=
  f“∀ k z o, !IsOrdinal.dfn k → !isω ∈ k → !limitDef k → !isEmpty z → !isSucc o z →
     k ∈ !roundSpec.resultDef o k (!blockSpec.resultDef z k) → !Inaccessible.dfn k”

theorem oneStep_in_ZFC : 𝗭𝗙𝗖 ⊢ oneStepSentence := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  simp [oneStepSentence, isEmpty_iff_eq_empty]
  intro k ok above lim pos
  exact inaccessible above lim pos

def characterization : SetTheorySentence :=
  f“∀ b ∈ !isω, ¬ !isEmpty b → ∀ k, !good k b ↔
    !IsOrdinal.dfn k ∧ !isω ∈ k ∧ !limitDef k ∧ k ∈ !blockSpec.resultDef b k”

theorem characterization_in_ZFC : 𝗭𝗙𝗖 ⊢ characterization := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  simp [characterization]
  intro b hb nz k
  exact good_iff hb (fun eq => (not_isEmpty_iff_isNonempty.mpr nz)
    (isEmpty_iff_eq_empty.mpr eq))

end Characterization

/-! ## Applying the characterization at a cut -/

section Cut
variable [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {j : V → W} {k : W}

theorem cut_limit (hj : Elementary j) (ok : IsOrdinal k)
    (below : ∀ a : V, IsOrdinal a → j a ∈ k) (old : ∀ t ∈ k, t ∈ Set.range j) :
    ω ∈ k ∧ Limit k := by
  refine ⟨hj.omega_map ▸ below ω IsOrdinal.ω,?_⟩
  intro t ht
  obtain ⟨a,rfl⟩ := old t ht
  have oa := (hj.ordinal_iff a).mpr (IsOrdinal.of_mem ht)
  exact ⟨j (succ a),below _ IsOrdinal.succ,(hj.mem_iff _ _).mp (mem_succ_self a)⟩

/-- Inaccessibility is derived entirely at the upper cut. -/
theorem reflect_axiomAt (hj : Elementary j) (ok : IsOrdinal k)
    (below : ∀ a : V, IsOrdinal a → j a ∈ k) (old : ∀ t ∈ k, t ∈ Set.range j)
    (i : ℕ) (pos : k ∈ blocks (ofNat (i+1)) k) : V↓[ℒₛₑₜ] ⊧ axiomAt i := by
  obtain ⟨above,lim⟩ := cut_limit hj ok below old
  have ne := successor_ne_zero (V := W) i
  have p := oneStep_of_blocks (ofNat_mem_ω (i+1)) ne pos
  exact Iteration.reflect_axiomAt hj (inaccessible above lim p) below i pos

/-- A single bound in the smaller model may itself be nonstandard. The only
positivity used is at the upper cut for internal indices through that bound. -/
theorem reflect_bounded (hj : Elementary j) (ok : IsOrdinal k)
    (below : ∀ a : V, IsOrdinal a → j a ∈ k) (old : ∀ t ∈ k, t ∈ Set.range j)
    {B : V} (bn : B ∈ (ω : V))
    (pos : ∀ r : W, r ≠ 0 → (r ∈ j B ∨ r = j B) → k ∈ blocks r k) :
    V ⊧/![B] (Locality.boundedScheme good) := by
  obtain ⟨above,lim⟩ := cut_limit hj ok below old
  apply Locality.reflect_bounded hj ok below
  intro r ne le
  have jn : j B ∈ (ω : W) := hj.omega_map ▸ (hj.mem_iff _ _).mp bn
  have rn : r ∈ (ω : W) := le.elim (fun h => IsTransitive.ω.transitive _ jn _ h)
    (fun e => e.symm ▸ jn)
  have test := (good_iff rn ne).mpr ⟨ok,above,lim,pos r ne le⟩
  simpa using test

end Cut

end Cardinals.Triples.Positive
