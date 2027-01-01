module

public import Cardinals.Triples.TwinsOrder

/-!
# The class well-order by first occurrence in coherent sequence attempts
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

/-- A parameter-free definition of coherent partial enumerations. No
totality or closure under extension is needed. Repetitions are allowed. -/
structure SequenceOrder (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (P : SetTheorySemisentence 1) : Prop where
  seq : ∀ f : V, (V ⊧/![f] P) → Seq f
  agree : ∀ f g : V, (V ⊧/![f] P) → (V ⊧/![g] P) →
    ∀ i ∈ lh f, i ∈ lh g → f ‘ i = g ‘ i

namespace SequenceOrder

variable {P : SetTheorySemisentence 1} {g i x y z : V}

/-- An attempt shows that x occurs before the *first* occurrence of y. -/
def Before (P : SetTheorySemisentence 1) (x y : V) :=
  ∃ f : V, (V ⊧/![f] P) ∧ ∃ j ∈ lh f, f ‘ j = y ∧
    (∀ t ∈ j, f ‘ t ≠ y) ∧ ∃ i ∈ j, f ‘ i = x

def certDef (P : SetTheorySemisentence 1) : SetTheorySemisentence 1 :=
  f“x. ∃ f, !P f ∧ ∃ i ∈ !lh.dfn f, !value.dfn f i = x”

def beforeDef (P : SetTheorySemisentence 1) : SetTheorySemisentence 2 :=
  f“x y. ∃ f, !P f ∧ ∃ j ∈ !lh.dfn f, !value.dfn f j = y ∧
    (∀ t ∈ j, !value.dfn f t ≠ y) ∧ ∃ i ∈ j, !value.dfn f i = x”

@[simp] theorem cert_iff (P : SetTheorySemisentence 1) (x : V) :
    (V ⊧/![x] (certDef P)) ↔ ∃ f : V, (V ⊧/![f] P) ∧ ∃ i ∈ lh f, f ‘ i = x := by
  simp [certDef]

@[simp] theorem before_iff (P : SetTheorySemisentence 1) (x y : V) :
    (V ⊧/![x,y] (beforeDef P)) ↔ Before P x y := by
  simp [beforeDef,Before]


theorem first (hx : ∃ i ∈ lh f, f ‘ i = x) :
    ∃ i ∈ lh f, f ‘ i = x ∧ ∀ t ∈ i, f ‘ t ≠ x := by
  obtain ⟨S,mem⟩ := separation_exists (lh f) (fun i => f ‘ i = x) (by definability)
  obtain ⟨j,hj,val⟩ := hx
  have : IsNonempty S := ⟨j,(mem _).mpr ⟨hj,val⟩⟩
  obtain ⟨i,hi,minimal⟩ := foundation S
  obtain ⟨il,ix⟩ := (mem _).mp hi
  exact ⟨i,il,ix,fun t ti eq =>
    minimal t ((mem _).mpr ⟨(isOrdinal_lh f).transitive i il t ti,eq⟩) ti⟩

variable (h : SequenceOrder V P)
include h

theorem value_in_range (hf : V ⊧/![f] P) (hi : i ∈ lh f) :
    f ‘ i ∈ range f :=
  value_mem_range (isFunction_iff.mp (h.seq f hf).1) ((h.seq f hf).lt_lh_iff.mp hi)

theorem occurs_in (hf : V ⊧/![f] P) (hx : x ∈ range f) :
    ∃ i ∈ lh f, f ‘ i = x := by
  obtain ⟨i,hi⟩ := mem_range_iff.mp hx
  exact ⟨i,(h.seq f hf).lt_lh_of_mem hi,Positive.value_at hi (fun _ hit => (h.seq f hf).1.unique hit hi)⟩

theorem compare (hx : V ⊧/![x] (certDef P)) (hy : V ⊧/![y] (certDef P)) :
    Before P x y ∨ x = y ∨ Before P y x := by
  obtain ⟨f,hf,xs⟩ := (cert_iff _ _).mp hx
  obtain ⟨g,hg,ys⟩ := (cert_iff _ _).mp hy
  obtain ⟨i,hi,ix,minX⟩ := first xs
  obtain ⟨j,hj,jy,minY⟩ := first ys
  have : IsOrdinal i := Seq.isOrdinal_of_mem_lh hi
  have : IsOrdinal j := Seq.isOrdinal_of_mem_lh hj
  rcases IsOrdinal.mem_trichotomy i j with ij | rfl | ji
  · have ig := (isOrdinal_lh g).transitive j hj i ij
    exact .inl ⟨g,hg,j,hj,jy,minY,i,ij,(h.agree f g hf hg i hi ig).symm.trans ix⟩
  · exact .inr (.inl (ix.symm.trans ((h.agree f g hf hg i hi hj).trans jy)))
  have jf := (isOrdinal_lh f).transitive i hi j ji
  exact .inr (.inr ⟨f,hf,i,hi,ix,minX,j,ji,(h.agree f g hf hg j jf hj).trans jy⟩)


/-- Any occurrence of y, in any attempt, already has x before it. -/
theorem earlier (hf : V ⊧/![f] P) (hi : i ∈ lh f) (hy : f ‘ i = y) (b : Before P x y) :
    ∃ t ∈ i, f ‘ t = x := by
  obtain ⟨g,hg,j,hj,jy,minY,t,tj,tx⟩ := b
  have oi : IsOrdinal i := Seq.isOrdinal_of_mem_lh hi
  have : IsOrdinal j := Seq.isOrdinal_of_mem_lh hj
  have ti : t ∈ i := by
    rcases IsOrdinal.mem_trichotomy i j with ij | rfl | ji
    · have ig := (isOrdinal_lh g).transitive j hj i ij
      exact (minY i ij ((h.agree f g hf hg i hi ig).symm.trans hy)).elim
    · exact tj
    exact oi.transitive j ji t tj
  have tf := (isOrdinal_lh f).transitive i hi t ti
  have tg := (isOrdinal_lh g).transitive j hj t tj
  exact ⟨t,ti,(h.agree f g hf hg t tf tg).trans tx⟩

/-- Lift any internal nonempty subset of the range back to a set of
indices and apply Foundation there. -/
theorem minimum (hf : V ⊧/![f] P) {S : V} (sub : S ⊆ range f) (ne : IsNonempty S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ Before P z y := by
  obtain ⟨I,mem⟩ := separation_exists (lh f) (fun t => f ‘ t ∈ S) (by definability)
  obtain ⟨x,hx⟩ := ne.nonempty
  obtain ⟨i,hi,rfl⟩ := h.occurs_in hf (sub x hx)
  have : IsNonempty I := ⟨i,(mem _).mpr ⟨hi,hx⟩⟩
  obtain ⟨j,hj,minJ⟩ := foundation I
  obtain ⟨jl,js⟩ := (mem _).mp hj
  refine ⟨_,js,fun z zs b => ?_⟩
  obtain ⟨t,tj,rfl⟩ := h.earlier hf jl rfl b
  exact minJ t ((mem _).mpr ⟨(isOrdinal_lh f).transitive j jl t tj,zs⟩) tj


/-- The range of any witnessing attempt serves as a set-sized initial
segment even if the attempted enumeration stops at a cut of the ordinals. -/
def order : Twins.ClassOrder V where
  cert := certDef P
  lt := beforeDef P
  connected x y hx hy := by simpa only [before_iff] using h.compare hx hy
  initial x hx := by
    obtain ⟨f,hf,i,hi,rfl⟩ := (cert_iff _ _).mp hx
    refine ⟨range f,h.value_in_range hf hi,fun y hy =>
      (cert_iff _ _).mpr ⟨f,hf,h.occurs_in hf hy⟩,?_,?_⟩
    · intro y hy z _ lt
      obtain ⟨j,hj,jy⟩ := h.occurs_in hf hy
      obtain ⟨t,tj,rfl⟩ := h.earlier hf hj jy ((before_iff _ _ _).mp lt)
      exact h.value_in_range hf ((isOrdinal_lh f).transitive j hj t tj)
    intro S sub ne
    simpa only [before_iff] using h.minimum hf sub ne

@[simp] theorem certified_iff (x : V) :
    h.order.Certified x ↔ ∃ f : V, (V ⊧/![f] P) ∧ ∃ i ∈ lh f, f ‘ i = x :=
  cert_iff P x

@[simp] theorem lt_iff (x y : V) : (V ⊧/![x,y] h.order.lt) ↔ Before P x y :=
  before_iff P x y

end SequenceOrder
end Cardinals.Triples
end
