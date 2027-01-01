module

public import Cardinals.Triples.MaskOrder

/-!
# Crossing, clipping and padding of masks

Store the orbit only through the first input outside the domain r. The next
application then returns the width marker. This convention makes the witness
independent of the marker. A clipped orbit uses an initial part of the same
internal sequence, even when its length is nonstandard.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {A a r q s t d i n f : V}

/-- Positions beyond n are immaterial. -/
structure MaskFlight (a r d n f : V) : Prop where
  nat : n ∈ (ω : V)
  graph : IsFunction f
  positions : succ n ⊆ domain f
  start : f ‘ (0 : V) = d
  step : ∀ j ∈ n, f ‘ j ∈ r ∧ f ‘ (succ j) = a ‘ (f ‘ j)
  stop : f ‘ n ∉ r

/-- The least omitted point must be an ordinary point.
A flight starting there witnesses crossing in the membership model. -/
def MaskCross (A r s : V) : Prop :=
  IsOrdinal r ∧ A ⊆ s ∧ ∃ a d, MaskEnum a r A ∧ d ∈ s ∧ d ⊆ A ∧ d ∉ A ∧
    ∃ n f, MaskFlight a r d n f

theorem MaskFlight.bounded (h : MaskFlight a r d n f) (B : V) (start : d ∈ B)
    (closed : ∀ x ∈ r, x ∈ B → a ‘ x ∈ B) : f ‘ n ∈ B := by
  have on := IsOrdinal.nat h.nat
  have all : ∀ j ∈ (ω : V), j ∈ succ n → f ‘ j ∈ B := by
    apply naturalNumber_induction
    · definability
    · intro _
      rwa [h.start]
    · intro j _ ih js
      have jn : j ∈ n := by
        rcases mem_succ_iff.mp js with eq | lt
        · exact eq ▸ mem_succ_self j
        · exact on.transitive _ lt _ (mem_succ_self _)
      obtain ⟨v,e⟩ := h.step j jn
      rw [e]
      exact closed _ v (ih (mem_subset_refl n j jn))
  exact all _ h.nat (mem_succ_self n)

/-- Find the first position outside q inside the model. -/
theorem MaskFlight.clip (h : MaskFlight a r d n f) (sub : q ⊆ r)
    {b : V} (agree : ∀ j ∈ q, b ‘ j = a ‘ j) :
    ∃ m : V, MaskFlight b q d m f := by
  obtain ⟨S,hS⟩ := separation_exists (succ n) (fun j => f ‘ j ∉ q) (by definability)
  have ne : IsNonempty S :=
    ⟨n,(hS _).mpr ⟨mem_succ_self n,fun u => h.stop (sub _ u)⟩⟩
  obtain ⟨m,hm,least⟩ := foundation S
  obtain ⟨mn,stop⟩ := (hS m).mp hm
  have on := IsOrdinal.nat h.nat
  have os : IsOrdinal (succ n) := IsOrdinal.succ
  have small : m ⊆ n := by
    rcases mem_succ_iff.mp mn with rfl | lt
    · exact subset_refl _
    · exact on.transitive _ lt
  have pm : succ m ⊆ domain f := by
    intro x hx
    apply h.positions x
    rcases mem_succ_iff.mp hx with rfl | lt
    · exact mn
    · exact os.transitive _ mn _ lt
  have nat := IsTransitive.ω.transitive _ (ω_succ_closed h.nat) _ mn
  refine ⟨m,nat,h.graph,pm,h.start,?_,stop⟩
  intro j hj
  have inside : f ‘ j ∈ q := by
    by_contra bad
    exact least j ((hS _).mpr ⟨os.transitive _ mn _ hj,bad⟩) hj
  exact ⟨inside,(h.step j (small _ hj)).2.trans (agree _ inside).symm⟩

namespace MaskCross

theorem orderType (h : MaskCross A r s) : OrderType A r := by
  obtain ⟨_,_,_,_,e,_⟩ := h
  exact e.orderType

theorem proper (h : MaskCross A r s) : A ≠ s := by
  obtain ⟨_,_,_,d,_,ds,_,miss,_⟩ := h
  exact fun eq => miss (eq.symm ▸ ds)

theorem pad (h : MaskCross A r s) (st : s ⊆ t) : MaskCross A r t := by
  obtain ⟨o,sub,a,d,e,ds,rest⟩ := h
  exact ⟨o,subset_trans sub st,a,d,e,st _ ds,rest⟩

theorem lt [IsOrdinal s] (h : MaskCross A r s) : r ∈ s := by
  have or' := h.1
  have le := orderType_le h.orderType h.2.1
  rcases IsOrdinal.subset_iff.mp le with eq | lt
  · obtain ⟨_,sub,a,d,e,ds,_,_,n,f,v⟩ := h
    exact (v.stop (eq.symm ▸ v.bounded s ds (fun _ i _ => sub _ (e.bij.into i)))).elim
  · exact lt

/-- At a non-full prefix the omitted point stays below the new cut. -/
theorem clip [ot : IsOrdinal t] [os : IsOrdinal s] (h : MaskCross A r s)
    (p : MaskPrefix A t q) (ts : t ⊆ s) (proper : A ∩ t ≠ t) :
    MaskCross (A ∩ t) q t := by
  obtain ⟨o,_,a,d,e,ds,sub,miss,n,f,flight⟩ := h
  have dt : d ∈ t := by
    by_contra no
    have td : t ⊆ d := by
      intro x hx
      rcases os.trichotomy _ (ts _ hx) _ ds with lt | eq | gt
      · exact lt
      · exact (no (eq ▸ hx)).elim
      · exact (no (ot.transitive _ hx _ gt)).elim
    exact proper (inter_eq_right_of_subset (subset_trans td sub))
  obtain ⟨en,read⟩ := p.clip e
  obtain ⟨m,g⟩ := flight.clip (p.le_length e.orderType) read
  exact ⟨p.1,fun _ hx => (mem_inter_iff.mp hx).2,_,d,en,dt,
    fun x hx => mem_inter_iff.mpr ⟨sub x hx,ot.transitive _ dt _ hx⟩,
    fun hd => miss (mem_inter_iff.mp hd).1,m,f,g⟩

end MaskCross
def MaskEnum.dfn : SetTheorySemisentence 3 :=
  f“a r A. !Bij.dfn a r A ∧ ∀ i ∈ r, ∀ j ∈ r, i ∈ j ↔ !value.dfn a i ∈ !value.dfn a j”

instance MaskEnum.defined : ℒₛₑₜ-relation₃[V] MaskEnum via MaskEnum.dfn := by
  constructor
  intro v
  simp [dfn]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨h.bij,h.order⟩⟩

instance MaskEnum.definable : ℒₛₑₜ-relation₃[V] MaskEnum := MaskEnum.defined.to_definable

def MaskFlight.dfn : SetTheorySemisentence 5 :=
  f“a r d n f. n ∈ !isω ∧ !IsFunction.dfn f ∧ !succ.dfn n ⊆ !domain.dfn f ∧
    (∃ z, !isEmpty z ∧ !value.dfn f z = d) ∧
    (∀ j ∈ n, !value.dfn f j ∈ r ∧
      !value.dfn f (!succ.dfn j) = !value.dfn a (!value.dfn f j)) ∧ !value.dfn f n ∉ r”

instance MaskFlight.defined : Defined (fun v : Fin 5 → V =>
    MaskFlight (v 0) (v 1) (v 2) (v 3) (v 4)) MaskFlight.dfn := by
  constructor
  intro v
  simp [dfn,isEmpty_iff_eq_empty]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.nat,h.graph,h.positions,h.start,h.step,h.stop⟩⟩

def MaskCross.dfn : SetTheorySemisentence 3 :=
  “A r s. !IsOrdinal.dfn r ∧ A ⊆ s ∧ ∃ a d, !MaskEnum.dfn a r A ∧
    d ∈ s ∧ d ⊆ A ∧ d ∉ A ∧ ∃ n f, !MaskFlight.dfn a r d n f”

instance MaskCross.defined : ℒₛₑₜ-relation₃[V] MaskCross via MaskCross.dfn :=
  ⟨fun _ => by simp [dfn,MaskCross]⟩

instance MaskCross.definable : ℒₛₑₜ-relation₃[V] MaskCross := MaskCross.defined.to_definable

/-- An ordinary fixed point at or above the starting point bounds the whole
flight, contradicting its last position. -/
theorem MaskFlight.rise [or' : IsOrdinal r] [IsOrdinal s] [IsOrdinal d]
    (h : MaskFlight a r d n f) (e : MaskEnum a r A) (sub : A ⊆ s)
    (di : d ⊆ i) (hi : i ∈ r) : i ∈ a ‘ i := by
  have oi := IsOrdinal.of_mem hi
  have oai := IsOrdinal.of_mem (sub _ (e.bij.into hi))
  rcases IsOrdinal.subset_iff.mp (e.extensive sub i hi) with eq | lt
  · have bd := h.bounded (succ i) (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp di))
    have endIn : f ‘ n ∈ succ i := by
      apply bd
      intro x xr xi
      rcases mem_succ_iff.mp xi with rfl | lt
      · exact mem_succ_iff.mpr (.inl eq.symm)
      · exact mem_succ_iff.mpr (.inr (by rw [eq]; exact (e.order _ xr _ hi).mp lt))
    rcases mem_succ_iff.mp endIn with final | final
    · exact (h.stop (final.symm ▸ hi)).elim
    · exact (h.stop (or'.transitive _ hi _ final)).elim
  · exact lt

theorem MaskCross.rise [os : IsOrdinal s] (h : MaskCross A r s) (e : MaskEnum a r A)
    (ds : d ∈ s) (miss : d ∉ A) (di : d ⊆ i) (hi : i ∈ r) : i ∈ a ‘ i := by
  obtain ⟨o,sub,b,x,g,xs,xa,_,n,f,flight⟩ := h
  have ox := IsOrdinal.of_mem xs
  have xd : x ⊆ d := by
    rcases os.trichotomy _ xs _ ds with lt | eq | gt
    · exact (IsOrdinal.of_mem ds).transitive _ lt
    · exact eq ▸ subset_refl _
    · exact (miss (xa _ gt)).elim
  rw [e.unique g]
  exact flight.rise g sub (subset_trans xd di) hi

/-- Every ordinal initial mask is a cut. Its first missing point r is
already outside the enumeration domain, so the stored flight has length zero. -/
theorem MaskCross.initial [os : IsOrdinal s] (rs : r ∈ s) : MaskCross r r s := by
  let f : V := {⟨(0 : V),r⟩ₖ}
  have funf : IsFunction f := by unfold f; infer_instance
  have pair : ⟨0,r⟩ₖ ∈ f := by simp [f]
  have val : f ‘ (0 : V) = r := value_eq (IsFunction.mem_function f) pair
  refine ⟨IsOrdinal.of_mem rs,os.transitive _ rs,_,r,MaskEnum.initial r,rs,
    subset_refl _,mem_irrefl _,0,f,zero_mem_ω,funf,?_,val,?_,?_⟩
  · intro x hx
    rcases mem_succ_iff.mp hx with rfl | z
    · exact mem_domain_of_kpair_mem pair
    · simp [zero_def] at z
  · simp [zero_def]
  · rw [val]
    exact mem_irrefl _

/-- A full initial segment forces the enumeration to fix its points. -/
theorem MaskEnum.fix_below [IsOrdinal r] [IsOrdinal d]
    (e : MaskEnum a r A) (sub : d ⊆ A) (hi : i ∈ d) : a ‘ i = i := by
  have eq := inter_eq_right_of_subset sub
  have p : MaskPrefix A d d := ⟨inferInstance,by rw [eq]; exact (MaskEnum.initial d).orderType⟩
  obtain ⟨g,read⟩ := p.clip e
  rw [eq] at g
  rw [← read i hi,g.unique (MaskEnum.initial d),identity_at hi]

/-- The exceptional branching case at successor width. A mask of length r
at r+1 cannot include the last point when r is a limit. The prefix at r
must therefore be full by crossing. -/
theorem MaskCross.canonical [IsOrdinal r] (h : MaskCross A r (succ r))
    (lim : ∀ i ∈ r, ∃ j ∈ r, i ∈ j) : A = r := by
  obtain ⟨a,e⟩ := orderType_iff.mp h.orderType
  have sub : A ⊆ r := by
    intro x hx
    rcases mem_succ_iff.mp (h.2.1 _ hx) with rfl | lt
    · obtain ⟨i,hi,eq⟩ := e.bij.onto hx
      obtain ⟨j,hj,ij⟩ := lim i hi
      have m := (e.order i hi j hj).mp ij
      rw [eq] at m
      rcases mem_succ_iff.mp (h.2.1 _ (e.bij.into hj)) with same | lt
      · rw [same] at m
        exact (mem_irrefl _ m).elim
      · exact (mem_asymm lt m).elim
    · exact lt
  by_contra neq
  have proper : A ∩ r ≠ r := by rwa [inter_eq_left_of_subset sub]
  have c := h.clip (MaskPrefix.whole e.orderType sub) (mem_subset_refl _) proper
  exact mem_irrefl _ c.lt

end Cardinals.Triples.Trees

