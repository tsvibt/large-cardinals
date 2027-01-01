module

public import Cardinals.Triples.TreeHom

/-! Generation for the actual trees. The operation on each level and the
projections to shorter levels are graphs in the source model. Every proper
row factors through the projection to its length, with the stored child
map as reply. Proper products descend inside the original nested code. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I E M s t x y z : V} {A : V → V → Prop}

local macro "family_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- The actual operation graph on X, with its full domain X × X. -/
def Operation (E X m : V) : Prop :=
  m ∈ X ^ (X ×ˢ X) ∧ ∀ x ∈ X, ∀ y ∈ X, Product E x y (Internal.mul m x y)

instance operation_def : ℒₛₑₜ-relation₃[V] Operation := by
  unfold Operation
  family_def

theorem Operation.exists_of_total {X : V}
    (prod : ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, Product E x y z) :
    ∃ m : V, Operation E X m := by
  let R (p z : V) := ∃ x y, p = ⟨x,y⟩ₖ ∧ Product E x y z
  have dR : ℒₛₑₜ-relation R := by unfold R; family_def
  have total (p : V) (hp : p ∈ X ×ˢ X) : ∃ z ∈ X, R p z := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z,hz,a⟩ := prod x hx y hy
    exact ⟨z,hz,x,y,rfl,a⟩
  obtain ⟨m,hm,choice⟩ := Huge.bounded_choice (X ×ˢ X) X R dR total
  refine ⟨m,hm,?_⟩
  intro x hx y hy
  obtain ⟨a,b,eq,p⟩ := choice _ (kpair_mem_iff.mpr ⟨hx,hy⟩)
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
  exact p

theorem Operation.maps {X m : V} (op : Operation E X m) (hx : x ∈ X) (hy : y ∈ X) :
    Internal.mul m x y ∈ X :=
  range_subset_of_mem_function op.1 _ (value_mem_range op.1 (kpair_mem_iff.mpr ⟨hx,hy⟩))

theorem Operation.closed {X m : V} (op : Operation E X m) (e : ∅ ∈ X) :
    Internal.Closed ∅ m X := ⟨e,fun _ hx _ hy => op.maps hx hy⟩

theorem Operation.unit {X m : V} (op : Operation E X m) (e : ∅ ∈ X) (hx : x ∈ X) :
    Internal.mul m ∅ x = x :=
  (op.2 _ e _ hx).unique Product.unit

theorem Operation.reply {X m i : V} (op : Operation E X m)
    (hx : x ∈ X) (ne : x ≠ ∅) (hy : y ∈ X) (cut : Cut E (len x) y i) :
    Internal.mul m x y = child x i :=
  (op.2 _ hx _ hy).unique (.inr ⟨ne,i,cut,rfl⟩)

def Operations (I E M : V) : Prop :=
  IsFunction M ∧ domain M = I ∧ ∀ s ∈ I, Operation E (E ‘ s) (M ‘ s)

instance operations_def : ℒₛₑₜ-relation₃[V] Operations := by
  unfold Operations
  family_def

theorem Operations.exists_of_total
    (prod : ∀ s ∈ I, ∀ x ∈ E ‘ s, ∀ y ∈ E ‘ s, ∃ z ∈ E ‘ s, Product E x y z) :
    ∃ M : V, Operations I E M := by
  obtain ⟨_,M,hm,choose⟩ := Huge.internal_choice I
    (fun s m => Operation E (E ‘ s) m) (by family_def)
  exact ⟨M,IsFunction.of_mem hm,domain_eq_of_mem_function hm,
    fun s hs => choose s hs (Operation.exists_of_total (prod s hs))⟩

/-- The restriction from s to t, evaluated on the entire source level. -/
def Projection (E s t p : V) : Prop :=
  p ∈ (E ‘ t) ^ (E ‘ s) ∧ ∀ x ∈ E ‘ s, Cut E t x (p ‘ x)

instance projection_def : ℒₛₑₜ-relation₄[V] Projection := by
  unfold Projection
  family_def

theorem Projection.maps {p : V} (pr : Projection E s t p) (hx : x ∈ E ‘ s) :
    p ‘ x ∈ E ‘ t :=
  range_subset_of_mem_function pr.1 _ (value_mem_range pr.1 hx)

theorem Projection.exists_of_total
    (cuts : ∀ x ∈ E ‘ s, ∃ y ∈ E ‘ t, Cut E t x y) :
    ∃ p : V, Projection E s t p :=
  Huge.bounded_choice _ _ (Cut E t) (by family_def) cuts

namespace Forest
variable (a : Forest I E A)
include a

theorem operations : ∃ M : V, Operations I E M :=
  Operations.exists_of_total (fun _ hs _ hx _ hy => a.product hs hx hy)

theorem projection (hs : s ∈ I) [IsOrdinal t] (sub : t ⊆ s) :
    ∃ p : V, Projection E s t p :=
  Projection.exists_of_total (fun _ hx => a.cut hs sub hx)

/-- A proper product is one of the actual children. -/
theorem proper_product (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅)
    (hy : y ∈ E ‘ s) (prod : Product E x y z) :
    ∃ i ∈ E ‘ (len x), z = child x i := by
  have os := a.ord.of_mem hs
  have l := a.len_mem hs hx ne
  have ol := os.of_mem l
  obtain ⟨i,hi,c⟩ := a.cut hs (os.toIsTransitive.transitive _ l) hy
  exact ⟨i,hi,prod.unique (.inr ⟨ne,i,c,rfl⟩)⟩

theorem descends {m : V} (hs : s ∈ I) (op : Operation E (E ‘ s) m) :
    Internal.Descends (E ‘ s) ∅ m := by
  constructor
  intro B sub ne
  obtain ⟨x,hx,least⟩ := minimal B ne
  refine ⟨x,hx,?_⟩
  rintro z hz ⟨neq,y,hy,rfl⟩
  have mem := sub x hx
  obtain ⟨i,hi,eq⟩ := a.proper_product hs mem neq hy (op.2 _ mem _ hy)
  exact least _ hz (eq.symm ▸ (a.raw hs mem neq).below hi)

/-- The cut graph preserves the operation computed by the two level
graphs. The reply map is literally the stored rule of x. -/
theorem factors {m u p : V} (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅)
    (op : Operation E (E ‘ s) m) (sm : Operation E (E ‘ (len x)) u)
    (pr : Projection E s (len x) p) :
    Internal.Factors (E ‘ s) ∅ m x (E ‘ (len x)) u p (rule x) := by
  refine ⟨(pr.2 _ (a.empty hs)).on_empty,fun _ hy => pr.maps hy,?_,
    fun y hy => op.reply hx ne hy (pr.2 y hy)⟩
  intro y hy z hz
  have os := a.ord.of_mem hs
  have l := a.len_mem hs hx ne
  have ol := os.of_mem l
  have q := a.cut_product hs (os.toIsTransitive.transitive _ l) hy hz
    (op.2 _ hy _ hz) (pr.2 _ hy) (pr.2 _ hz) (pr.2 _ (op.maps hy hz))
  exact q.unique (sm.2 _ (pr.maps hy) _ (pr.maps hz))

theorem as_family (ops : Operations I E M) : Internal.Family I E M ∅ := by
  have op := ops.2.2
  refine ⟨fun s hs => (op s hs).closed (a.empty hs),
    fun s hs _ hx => (op s hs).unit (a.empty hs) hx,
    fun s hs => a.descends hs (op s hs),?_⟩
  intro s hs x hx ne
  have os := a.ord.of_mem hs
  have l := a.len_mem hs hx ne
  have ol := os.of_mem l
  have lo := a.ord.toIsTransitive.mem_trans l hs
  obtain ⟨p,pr⟩ := a.projection hs (os.toIsTransitive.transitive _ l)
  exact ⟨_,lo,l,p,rule x,a.factors hs hx ne (op _ hs) (op _ lo) pr⟩

theorem family :
    ∃ M : V, Internal.Family I E M ∅ ∧
      ∀ s ∈ I, ∀ x ∈ E ‘ s, ∀ y ∈ E ‘ s, Product E x y (Internal.mul (M ‘ s) x y) := by
  obtain ⟨M,ops⟩ := a.operations
  exact ⟨M,a.as_family ops,fun s hs => (ops.2.2 s hs).2⟩

/-- The finite hull of arbitrary internally finite seeds, with all
products calculated by the actual tree rule. -/
theorem generate {S : V} (hs : s ∈ I) (sub : S ⊆ E ‘ s) (fin : Internal.Small S) :
    ∃ G m : V, Internal.Hull (E ‘ s) ∅ m S G ∧ Internal.Small G ∧
      Operation E (E ‘ s) m := by
  obtain ⟨M,ops⟩ := a.operations
  obtain ⟨G,h,small⟩ := (a.as_family ops).generate hs sub fin
  exact ⟨G,_,h,small,ops.2.2 s hs⟩


/-- Eliminate operation codes from the generation conclusion. In each
level there is a least internally finite subalgebra containing S. -/
theorem generate_products {S : V} (hs : s ∈ I) (sub : S ⊆ E ‘ s) (fin : Internal.Small S) :
    ∃ G : V, G ⊆ E ‘ s ∧ S ⊆ G ∧ Internal.Small G ∧ ∅ ∈ G ∧
      (∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, Product E x y z) ∧
      ∀ T : V, T ⊆ E ‘ s → S ⊆ T → ∅ ∈ T →
        (∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, Product E x y z) → G ⊆ T := by
  obtain ⟨G,m,h,sm,op⟩ := a.generate hs sub fin
  refine ⟨G,h.sub,h.seeds,sm,h.closed.1,?_,?_⟩
  · intro x hx y hy
    exact ⟨_,h.closed.2 _ hx _ hy,op.2 x (h.sub x hx) y (h.sub y hy)⟩
  · intro T incl seeds empty closed
    refine h.least T incl seeds ⟨empty,?_⟩
    intro x hx y hy
    obtain ⟨z,hz,p⟩ := closed x hx y hy
    exact p.unique (op.2 _ (incl x hx) _ (incl y hy)) ▸ hz

end Forest
end Cardinals.Triples.Trees
end
