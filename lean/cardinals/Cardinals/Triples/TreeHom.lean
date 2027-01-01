module

public import Cardinals.Triples.TreeForest

/-!
# Restriction preserves the product

At a full prefix the product restricts to the restriction of its right
factor. At a proper prefix both paths to the input of the new child rule
agree by composition at the shorter mask length.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees.Forest
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E s t u I x y z x' y' z' : V} {A : V → V → Prop}
  (a : Forest I E A)

include a

theorem cut_mem [IsOrdinal t] (hs : s ∈ I) (sub : t ⊆ s) (hx : x ∈ E ‘ s)
    (c : Cut E t x y) : y ∈ E ‘ t := by
  obtain ⟨_,hy,p⟩ := a.cut hs sub hx
  exact p.unique c ▸ hy

theorem product_mem (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s)
    (p : Product E x y z) : z ∈ E ‘ s := by
  obtain ⟨_,hz,q⟩ := a.product hs hx hy
  exact q.unique p ▸ hz

theorem uncut (hs : s ∈ I) (hx : x ∈ E ‘ s) (sub : s ⊆ t)
    (c : Cut E t x y) : y = x :=
  c.unique (a.fixes hs sub hx)

theorem cut_product [ot : IsOrdinal t] (hs : s ∈ I) (sub : t ⊆ s)
    (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s)
    (p : Product E x y z) (c : Cut E t x x') (d : Cut E t y y') (f : Cut E t z z') :
    Product E x' y' z' := by
  have os := a.ord_at hs
  rcases IsOrdinal.subset_iff.mp sub with eq | ts
  · subst t
    rw [a.uncut hs hx sub c,a.uncut hs hy sub d,a.uncut hs (a.product_mem hs hx hy p) sub f]
    exact p
  rcases p with ⟨rfl,rfl⟩ | ⟨ne,i,b,rfl⟩
  · exact .inl ⟨c.on_empty,f.unique d⟩
  have law := a.law hs hx ne
  have r := a.raw hs hx ne
  have oi := law.1.1
  have rx := a.len_mem hs hx ne
  have hi := a.cut_mem hs (os.transitive _ rx) hy b
  have arg : i ∈ domain (rule x) := by rwa [r.2.2]
  obtain ⟨v,_,g⟩ := law.2.2.2.2.1 t ts
  have g' : Commutes E t x x' := g.1.unique c ▸ g
  have h := (c.out.resolve_left (fun h => ne h.1)).2
  rcases g'.2 _ arg with ⟨eq,j,u,q⟩ | ⟨n,qt,j,u,q⟩
  · have full := (h.resolve_right (fun a => a.2.1.ne eq)).1
    obtain ⟨m,pm,_⟩ := mask_prefix law.1.orderType t
    have tr : t ⊆ len x := pm.full full ▸ pm.le_length law.1.orderType
    exact .inl ⟨eq,(f.unique q).trans ((b.comp u tr).unique d)⟩
  obtain ⟨_,_,_,mask',_⟩ := h.resolve_left (fun a => n a.2)
  have oq := mask'.1
  have qr := mask'.le_length law.1.orderType
  obtain ⟨j',_,w⟩ := a.cut (a.earlier hs ts) (ot.transitive _ qt) (a.cut_mem hs sub hy d)
  have same := (d.comp w (ot.transitive _ qt)).unique (b.comp u qr)
  exact .inr ⟨n,j,same ▸ w,f.unique q⟩

/-- The child homomorphism and the restriction homomorphism combine
to give left distributivity on the entire label graph. -/
theorem ld {xy xz yz w : V} (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s)
    (hz : z ∈ E ‘ s) (hxy : Product E x y xy) (hxz : Product E x z xz)
    (hyz : Product E y z yz) (hw : Product E x yz w) :
    Product E xy xz w := by
  by_cases ne : x = ∅
  · subst x
    rw [hxy.unique Product.unit,hxz.unique Product.unit,hw.unique Product.unit]
    exact hyz
  obtain ⟨_,b,cy,rfl⟩ := hxy.resolve_left (fun h => ne h.1)
  obtain ⟨_,c,cz,rfl⟩ := hxz.resolve_left (fun h => ne h.1)
  obtain ⟨_,d,cd,rfl⟩ := hw.resolve_left (fun h => ne h.1)
  have os := a.ord_at hs
  have rs := a.len_mem hs hx ne
  have sub := os.transitive _ rs
  have r := a.raw hs hx ne
  have or' := IsOrdinal.of_mem rs
  have h := a.cut_product hs sub hy hz hyz cy cz cd
  have hb := a.cut_mem hs sub hy cy
  have hc := a.cut_mem hs sub hz cz
  rw [← r.2.2] at hb hc
  obtain ⟨e,_,p,q⟩ := (a.law hs hx ne).2.2.2.2.2 b hb c hc
  rw [h.unique p.2]
  exact q.2

end Cardinals.Triples.Trees.Forest
end

