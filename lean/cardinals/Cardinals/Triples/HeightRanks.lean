module

public import Cardinals.Triples.HeightCut

/-! Comparing ordinal enumerations by their relations on a small domain. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Height

set_option maxHeartbeats 2500000

variable {U W : Type*} [SetStructure U] [SetStructure W] [Nonempty U] [Nonempty W]
  [U↓[ℒₛₑₜ] ⊧* 𝗭] [W↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The argument needs only the values of f on X. This also permits the
inverse of an injection on its range. -/
def Onto (f X k : W) : Prop :=
  (∀ x ∈ X, f ‘ x ∈ k) ∧ (∀ a ∈ k, ∃ x ∈ X, f ‘ x = a)

def Ranks (X R k : W) : Prop :=
  IsOrdinal k ∧ ∃ f, Onto f X k ∧ ∀ x ∈ X, ∀ y ∈ X, (⟨x,y⟩ₖ ∈ R ↔ f ‘ x ∈ f ‘ y)

def Ranks.dfn : SetTheorySemisentence 3 :=
  f“X R k. !IsOrdinal.dfn k ∧ ∃ f,
    ((∀ x ∈ X, !value.dfn f x ∈ k) ∧ (∀ a ∈ k, ∃ x ∈ X, !value.dfn f x = a)) ∧
    ∀ x ∈ X, ∀ y ∈ X, (!kpair.dfn x y ∈ R ↔ !value.dfn f x ∈ !value.dfn f y)”

instance Ranks.defined : ℒₛₑₜ-relation₃[W] Ranks via Ranks.dfn :=
  ⟨fun v => by simp [Ranks,Onto,dfn]⟩

theorem Onto.of_range {f X k : W} (hf : f ∈ k ^ X) (hr : range f = k) : Onto f X k := by
  refine ⟨fun x hx => (Positive.at_argument hf hx).2,?_⟩
  intro a ha
  obtain ⟨x,g⟩ := mem_range_iff.mp (show a ∈ range f by rwa [hr])
  have hx := (mem_of_mem_functions hf g).1
  have : IsFunction f := IsFunction.of_mem hf
  exact ⟨x,hx,IsFunction.unique (Positive.at_argument hf hx).1 g⟩

theorem Onto.ranks {f X k : W} (o : IsOrdinal k) (hf : Onto f X k) :
    ∃ R : W, R ⊆ X ×ˢ X ∧ Ranks X R k := by
  obtain ⟨R,hR⟩ := separation_exists (X ×ˢ X)
    (fun p => f ‘ (kpair.π₁ p) ∈ f ‘ (kpair.π₂ p)) (by definability)
  exact ⟨R,fun p hp => ((hR p).mp hp).1,o,f,hf,fun x hx y hy => by simp [hR,hx,hy]⟩

/-- Foundation in W, applied to the set of first-coordinate values of
disagreements, works even when W has externally ill-founded ordinals. -/
theorem Ranks.unique {X R k l : W} (p : Ranks X R k) (q : Ranks X R l) : k = l := by
  obtain ⟨ok,f,hf,rf⟩ := p
  obtain ⟨ol,g,hg,rg⟩ := q
  obtain ⟨D,hD⟩ := separation_exists k
    (fun a => ∃ x ∈ X, f ‘ x = a ∧ f ‘ x ≠ g ‘ x) (by definability)
  have same (x) (hx : x ∈ X) : f ‘ x = g ‘ x := by
    by_contra ne
    have : IsNonempty D := ⟨_,(hD _).mpr ⟨hf.1 x hx,x,hx,rfl,ne⟩⟩
    obtain ⟨a,ha,first⟩ := foundation D
    obtain ⟨ak,y,hy,fy,bad⟩ := (hD a).mp ha
    have below (z) (hz : z ∈ X) (lt : f ‘ z ∈ f ‘ y) : f ‘ z = g ‘ z := by
      by_contra neq
      exact first _ ((hD _).mpr ⟨hf.1 z hz,z,hz,rfl,neq⟩) (fy ▸ lt)
    apply bad
    apply mem_ext_iff.mpr
    intro b
    constructor
    · intro hb
      obtain ⟨z,hz,rfl⟩ := hf.2 b (ok.transitive _ (hf.1 y hy) _ hb)
      rw [below z hz hb]
      exact (rg _ hz _ hy).mp ((rf _ hz _ hy).mpr hb)
    intro hb
    obtain ⟨z,hz,rfl⟩ := hg.2 b (ol.transitive _ (hg.1 y hy) _ hb)
    have h := (rf _ hz _ hy).mp ((rg _ hz _ hy).mpr hb)
    rwa [← below z hz h]
  apply mem_ext_iff.mpr
  intro a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := hf.2 a ha
    rw [same x hx]
    exact hg.1 x hx
  intro ha
  obtain ⟨x,hx,rfl⟩ := hg.2 a ha
  rw [← same x hx]
  exact hf.1 x hx

variable {j : U → W} {κ : W}

theorem Ranks.reflect (hj : Elementary j) {X R : U} (h : Ranks (j X) (j R) κ) :
    ∃ u, j u = κ := by
  have ex : (∃ u, Ranks X R u) ↔ (∃ v, Ranks (j X) (j R) v) := by
    simpa [Function.comp_def] using hj f“X R. ∃ k, !Ranks.dfn X R k” ![X,R]
  obtain ⟨u,hu⟩ := ex.mpr ⟨κ,h⟩
  have up : Ranks (j X) (j R) (j u) := by
    simpa [Function.comp_def,hu] using hj Ranks.dfn ![X,R,u]
  exact ⟨u,up.unique h⟩

/-- A new enumeration in the larger model would already determine an old
relation on X. The unique ordinal realizing it would then be old as well. -/
theorem Cut.no_onto (h : Cut j κ) (X : U) (f : W) : ¬Onto f (j X) κ := by
  intro hit
  obtain ⟨R,sub,rank⟩ := hit.ranks h.ordinal
  rw [← h.product] at sub
  obtain ⟨r,rfl⟩ := h.closed _ _ sub
  obtain ⟨u,eq⟩ := rank.reflect h.elementary
  exact h.outside u eq

end Cardinals.Triples.Height
end
