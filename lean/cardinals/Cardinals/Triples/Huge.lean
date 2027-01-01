module

public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! The fixed order-two instance of the measure hypothesis in U2 of the
upper audit. The carrier is the *full* internal powerset of the last cardinal.
All functions, witnesses and subsets below are sets of the given membership
model. Neither external well-foundedness nor standard ω is required. -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
namespace Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The graph f is a bijection from X onto Y in the model. -/
def Bij (f X Y : V) : Prop := f ∈ Y ^ X ∧ Injective f ∧ range f = Y

def Bij.dfn : SetTheorySemisentence 3 :=
  f“f X Y. f ∈ !function.dfn Y X ∧ !Injective.dfn f ∧ !range.dfn f = Y”

instance Bij.defined : ℒₛₑₜ-relation₃[V] Bij via Bij.dfn :=
  ⟨fun v => by simp [Bij, dfn]⟩

/-- An initial ordinal strictly above ω. -/
def UncountableCardinal (k : V) : Prop :=
  IsOrdinal k ∧ ω ∈ k ∧ ∀ b ∈ k, ¬ ∃ f, Bij f b k

def UncountableCardinal.dfn : SetTheorySemisentence 1 :=
  f“k. !IsOrdinal.dfn k ∧ !isω ∈ k ∧ ∀ b ∈ k, ¬ ∃ f, !Bij.dfn f b k”

instance UncountableCardinal.defined :
    ℒₛₑₜ-predicate[V] UncountableCardinal via UncountableCardinal.dfn :=
  ⟨fun v => by simp [UncountableCardinal, dfn]⟩

/-- A membership-order isomorphism from k onto X, represented by a set in V. -/
def OrderType (X k : V) : Prop :=
  ∃ f, Bij f k X ∧ ∀ i ∈ k, ∀ j ∈ k, (i ∈ j ↔ f ‘ i ∈ f ‘ j)

def OrderType.dfn : SetTheorySemisentence 2 :=
  f“X k. ∃ f, !Bij.dfn f k X ∧ ∀ i ∈ k, ∀ j ∈ k, (i ∈ j ↔ !value.dfn f i ∈ !value.dfn f j)”

instance OrderType.defined : ℒₛₑₜ-relation[V] OrderType via OrderType.dfn :=
  ⟨fun v => by simp [OrderType, dfn]⟩

/-- A proper ultrafilter on I. The complement is relative to I. -/
def Ultra (I U : V) : Prop :=
  I ∈ U ∧ (∀ X ∈ U, X ⊆ I ∧ X ≠ ∅) ∧
  (∀ X ∈ U, ∀ Y, X ⊆ Y → Y ⊆ I → Y ∈ U) ∧
  (∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U) ∧
  (∀ X, X ⊆ I → (X ∈ U ↔ I \ X ∉ U))

def Ultra.dfn : SetTheorySemisentence 2 :=
  f“I U. I ∈ U ∧ (∀ X ∈ U, X ⊆ I ∧ ¬ !isEmpty X) ∧
    (∀ X ∈ U, ∀ Y, X ⊆ Y → Y ⊆ I → Y ∈ U) ∧
    (∀ X ∈ U, ∀ Y ∈ U, !inter.dfn X Y ∈ U) ∧
    (∀ X, X ⊆ I → (X ∈ U ↔ !sdiff.dfn I X ∉ U))”

instance Ultra.defined : ℒₛₑₜ-relation[V] Ultra via Ultra.dfn :=
  ⟨fun v => by simp [Ultra, dfn]⟩

/-- Sequences have length b strictly below k. The empty intersection is I. -/
def CompleteAt (I U k : V) : Prop :=
  ∀ b ∈ k, ∀ f ∈ U ^ b, ∃ D ∈ U, ∀ x, x ∈ D ↔ x ∈ I ∧ ∀ i ∈ b, x ∈ f ‘ i

def CompleteAt.dfn : SetTheorySemisentence 3 :=
  f“I U k. ∀ b ∈ k, ∀ f ∈ !function.dfn U b, ∃ D ∈ U, ∀ x,
    x ∈ D ↔ x ∈ I ∧ ∀ i ∈ b, x ∈ !value.dfn f i”

instance CompleteAt.defined : ℒₛₑₜ-relation₃[V] CompleteAt via CompleteAt.dfn :=
  ⟨fun v => by simp [CompleteAt, dfn]⟩

def Fine (I U n : V) : Prop :=
  ∀ a ∈ n, ∃ D ∈ U, ∀ x, x ∈ D ↔ x ∈ I ∧ a ∈ x

def Fine.dfn : SetTheorySemisentence 3 :=
  “I U n. ∀ a ∈ n, ∃ D ∈ U, ∀ x, x ∈ D ↔ x ∈ I ∧ a ∈ x”

instance Fine.defined : ℒₛₑₜ-relation₃[V] Fine via Fine.dfn :=
  ⟨fun v => by simp [Fine, dfn]⟩

/-- Diagonal intersections use sequences of length n, tested at indices in x. -/
def Normal (I U n : V) : Prop :=
  ∀ f ∈ U ^ n, ∃ D ∈ U, ∀ x, x ∈ D ↔ x ∈ I ∧ ∀ a ∈ x, x ∈ f ‘ a

def Normal.dfn : SetTheorySemisentence 3 :=
  f“I U n. ∀ f ∈ !function.dfn U n, ∃ D ∈ U, ∀ x,
    x ∈ D ↔ x ∈ I ∧ ∀ a ∈ x, x ∈ !value.dfn f a”

instance Normal.defined : ℒₛₑₜ-relation₃[V] Normal via Normal.dfn :=
  ⟨fun v => by simp [Normal, dfn]⟩

/-- Here every x in I is a subset of n, so the top trace is x itself. -/
def Concentrates (I U k l : V) : Prop :=
  ∃ D ∈ U, ∀ x, x ∈ D ↔ x ∈ I ∧ OrderType (x ∩ l) k ∧ OrderType x l

def Concentrates.dfn : SetTheorySemisentence 4 :=
  f“I U k l. ∃ D ∈ U, ∀ x, x ∈ D ↔
    x ∈ I ∧ !OrderType.dfn (!inter.dfn x l) k ∧ !OrderType.dfn x l”

instance Concentrates.defined : ℒₛₑₜ-relation₄[V] Concentrates via Concentrates.dfn :=
  ⟨fun v => by simp [Concentrates, dfn]⟩

/-- One triple k < l < n of uncountable cardinals and one ultrafilter U.
All clauses use the same carrier and the same measure. -/
structure Witness (k l n U : V) : Prop where
  first : UncountableCardinal k
  middle : UncountableCardinal l
  last : UncountableCardinal n
  step₁ : k ∈ l
  step₂ : l ∈ n
  ultra : Ultra (℘ n) U
  complete : CompleteAt (℘ n) U k
  fine : Fine (℘ n) U n
  normal : Normal (℘ n) U n
  support : Concentrates (℘ n) U k l

def Witness.dfn : SetTheorySemisentence 4 :=
  f“k l n U. !UncountableCardinal.dfn k ∧ !UncountableCardinal.dfn l ∧
    !UncountableCardinal.dfn n ∧ k ∈ l ∧ l ∈ n ∧
    ∃ I, I = !power.dfn n ∧ !Ultra.dfn I U ∧ !CompleteAt.dfn I U k ∧
      !Fine.dfn I U n ∧ !Normal.dfn I U n ∧ !Concentrates.dfn I U k l”

theorem witness_iff {k l n U : V} :
    Witness k l n U ↔ UncountableCardinal k ∧ UncountableCardinal l ∧
      UncountableCardinal n ∧ k ∈ l ∧ l ∈ n ∧ Ultra (℘ n) U ∧ CompleteAt (℘ n) U k ∧
      Fine (℘ n) U n ∧ Normal (℘ n) U n ∧ Concentrates (℘ n) U k l :=
  ⟨fun h => ⟨h.first,h.middle,h.last,h.step₁,h.step₂,h.ultra,h.complete,h.fine,h.normal,h.support⟩,
   fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

instance Witness.defined : ℒₛₑₜ-relation₄[V] Witness via Witness.dfn :=
  ⟨fun v => by simp [dfn, witness_iff]⟩

end Huge

/-- The single 2-huge measure axiom of the F upper bound. -/
def H2 : SetTheorySentence := “∃ k l n U, !Huge.Witness.dfn k l n U”

/-- Interpretation in arbitrary Zermelo models, hence also arbitrary ZFC models.
All quantified sequences range over graphs coded by sets in V. -/
theorem models_H2_iff (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] :
    (V↓[ℒₛₑₜ] ⊧ H2) ↔ ∃ k l n U : V, Huge.Witness k l n U := by
  simp [H2]

namespace Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {I U k l n f b D : V}

theorem Ultra.meet (h : Ultra I U) {X Y : V} (hx : X ∈ U) (hy : Y ∈ U) : X ∩ Y ∈ U :=
  h.2.2.2.1 X hx Y hy

theorem Ultra.pick (h : Ultra I U) (hd : D ∈ U) : ∃ x, x ∈ D :=
  (ne_empty_iff_isNonempty.mp (h.2.1 _ hd).2).nonempty

theorem Witness.traces (W : Witness k l n U) (hd : D ∈ U) {a : V} (ha : a ∈ n) :
    ∃ x ∈ D, x ⊆ n ∧ a ∈ x ∧ OrderType (x ∩ l) k ∧ OrderType x l := by
  obtain ⟨F, hF, fine⟩ := W.fine a ha
  obtain ⟨S, hS, support⟩ := W.support
  obtain ⟨x, hx⟩ := W.ultra.pick (W.ultra.meet (W.ultra.meet hd hF) hS)
  obtain ⟨hDF, hs⟩ := mem_inter_iff.mp hx
  obtain ⟨hxD, hf⟩ := mem_inter_iff.mp hDF
  obtain ⟨sub, hL, hN⟩ := (support x).mp hs
  exact ⟨x, hxD, mem_power_iff.mp sub, ((fine x).mp hf).2, hL, hN⟩

/-- Reading an internal function at an argument agrees with its graph there. -/
theorem value_eq {X Y i y : V} (hf : f ∈ Y ^ X) (h : ⟨i, y⟩ₖ ∈ f) :
    f ‘ i = y := by
  have funF : IsFunction f := IsFunction.of_mem hf
  ext z
  rw [value, mem_sep_iff]
  constructor
  · rintro ⟨_, w, hz, hw⟩
    exact IsFunction.unique hw h ▸ hz
  · intro hz
    exact ⟨mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem h, hz⟩, y, hz, h⟩

/-- Assemble the complements of the fibers as one set-coded sequence.
This step is needed before applying either completeness or normality. -/
theorem Ultra.avoid (h : Ultra I U) (f b : V)
    (failure : ¬∃ i ∈ b, ∃ E ∈ U, ∀ x ∈ E, f ‘ x = i) :
    ∃ g ∈ U ^ b, ∀ i ∈ b, ∀ x ∈ g ‘ i, f ‘ x ≠ i := by
  let outside (i Y : V) := ∀ x, x ∈ Y ↔ x ∈ I ∧ f ‘ x ≠ i
  obtain ⟨g, hg⟩ := separation_exists (b ×ˢ U)
    (fun p => ∃ i Y, p = ⟨i, Y⟩ₖ ∧ outside i Y) (by unfold outside; definability)
  have entry (i Y : V) : ⟨i, Y⟩ₖ ∈ g ↔ i ∈ b ∧ Y ∈ U ∧ outside i Y := by
    rw [hg]
    simp [and_assoc]
  have graph : g ∈ U ^ b := by
    refine mem_function.intro (fun p hp => ((hg p).mp hp).1) ?_
    intro i hi
    obtain ⟨E, hE⟩ := separation_exists I (fun x => f ‘ x = i) (by definability)
    have small : E ∉ U := fun he =>
      failure ⟨i, hi, E, he, fun x hx => ((hE x).mp hx).2⟩
    have sub : E ⊆ I := fun x hx => ((hE x).mp hx).1
    have large : I \ E ∈ U := by
      by_contra bad
      exact small ((h.2.2.2.2 E sub).mpr bad)
    have out : outside i (I \ E) := by
      intro x
      rw [mem_sdiff_iff, hE]
      exact and_congr_right fun hx => by simp [hx]
    refine ExistsUnique.intro (I \ E) ((entry i _).mpr ⟨hi, large, out⟩) ?_
    intro Y hY
    ext x
    exact (((entry i Y).mp hY).2.2 x).trans (out x).symm
  refine ⟨g,graph,?_⟩
  intro i hi
  obtain ⟨Y,_,hY⟩ := exists_of_mem_function graph i hi
  rw [value_eq graph hY]
  exact fun x hx => ((((entry i Y).mp hY).2.2 x).mp hx).2

/-- The small-range calculation used to fix every ordinal below k. -/
theorem Ultra.small_range (h : Ultra I U) (comp : CompleteAt I U k)
    (hb : b ∈ k) (hf : f ∈ b ^ I) :
    ∃ i ∈ b, ∃ E ∈ U, ∀ x ∈ E, f ‘ x = i := by
  by_contra bad
  obtain ⟨g, hg, avoid⟩ := h.avoid f b bad
  obtain ⟨C, hC, inter⟩ := comp b hb g hg
  obtain ⟨x, hx⟩ := h.pick hC
  obtain ⟨hI, hall⟩ := (inter x).mp hx
  have hi : f ‘ x ∈ b := range_subset_of_mem_function hf _ (value_mem_range hf hI)
  exact avoid _ hi x (hall _ hi) rfl

/-- Every regressive internal function on a large set is constant on
a large subset. In the ultrapower calculation this rules out extra
elements of the seed beyond the images of the individual indices. -/
theorem Ultra.regressive (h : Ultra (℘ n) U) (hn : Normal (℘ n) U n)
    (hd : D ∈ U) (reg : ∀ x ∈ D, f ‘ x ∈ x) :
    ∃ i ∈ n, ∃ E ∈ U, E ⊆ D ∧ ∀ x ∈ E, f ‘ x = i := by
  suffices ∃ i ∈ n, ∃ E ∈ U, ∀ x ∈ E, f ‘ x = i by
    obtain ⟨i,hi,E,hE,constant⟩ := this
    exact ⟨i,hi,E ∩ D,h.meet hE hd,fun _ hx => (mem_inter_iff.mp hx).2,
      fun x hx => constant x (mem_inter_iff.mp hx).1⟩
  by_contra bad
  obtain ⟨g, hg, avoid⟩ := h.avoid f n bad
  obtain ⟨C, hC, diag⟩ := hn g hg
  obtain ⟨x, hx⟩ := h.pick (h.meet hd hC)
  obtain ⟨hxD, hxC⟩ := mem_inter_iff.mp hx
  obtain ⟨hI, hall⟩ := (diag x).mp hxC
  have hi := reg x hxD
  exact avoid _ ((mem_power_iff.mp hI) _ hi) x (hall _ hi) rfl

end Huge
end Cardinals.Triples
