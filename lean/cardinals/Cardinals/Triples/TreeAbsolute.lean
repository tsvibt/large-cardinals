module

public import Cardinals.Triples.TreeTarget

/-!
# Reading labels in a transitive target

A target graph has the same domain and values in the source. A raw root
therefore has the same fields and children. This uses transitivity, not
closure under arbitrary sets of target elements.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V} (H : Witness k l d U)
  {a b x y f i E A B : ↥H.Target}

theorem val_mem {v : V} : v ∈ a.val ↔ ∃ z ∈ a, z.val = v := by
  constructor
  · intro u
    exact ⟨⟨v,H.ultra.transitive H.well a.property u⟩,u,rfl⟩
  rintro ⟨z,m,rfl⟩
  exact m

theorem val_subset (sub : a ⊆ b) : a.val ⊆ b.val := by
  intro v m
  obtain ⟨z,hz,rfl⟩ := H.val_mem.mp m
  exact sub z hz

theorem val_inter (a b : ↥H.Target) : (a ∩ b).val = a.val ∩ b.val := by
  ext u
  rw [mem_inter_iff]
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := H.val_mem.mp h
    obtain ⟨u,v⟩ := mem_inter_iff.mp hz
    exact ⟨u,v⟩
  rintro ⟨m,n⟩
  obtain ⟨z,hz,rfl⟩ := H.val_mem.mp m
  exact (show z ∈ a ∩ b from mem_inter_iff.mpr ⟨hz,n⟩)

theorem val_ordinal (o : IsOrdinal a) : IsOrdinal a.val := by
  obtain ⟨u,rfl⟩ := (H.ultra.iso H.well).surjective a
  exact H.ultra.collapse_ord H.well (((H.ultra.iso_elementary H.well).ordinal_iff u).mpr o)

theorem val_function (h : f ∈ B ^ A) : f.val ∈ B.val ^ A.val := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := H.val_mem.mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp h).1 u hu)
    rw [H.val_pair,kpair_mem_iff]
    exact ⟨hx,hy⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := H.val_mem.mp hv
  obtain ⟨w,_,p⟩ := exists_of_mem_function h _ hz
  refine ⟨w.val,?_,?_⟩
  · change ⟨z.val,w.val⟩ₖ ∈ f.val
    rw [← H.val_pair]
    exact p
  intro y hy
  obtain ⟨u,hu,eq⟩ := H.val_mem.mp hy
  obtain ⟨v,_,t,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp h).1 u hu)
  rw [H.val_pair,kpair_iff] at eq
  obtain ⟨e,rfl⟩ := eq
  obtain rfl := Subtype.ext e
  exact congrArg Subtype.val (IsFunction.unique (hf := IsFunction.of_mem h) hu p)

theorem val_apply (h : f ∈ B ^ A) (hi : i ∈ A) : f.val ‘ i.val = (f ‘ i).val := by
  apply value_eq (H.val_function h)
  rw [← H.val_pair]
  exact (Positive.at_argument h hi).1

theorem val_enum {r : ↥H.Target} (e : MaskEnum f r A) : MaskEnum f.val r.val A.val := by
  have graph := H.val_function e.bij.1
  refine ⟨⟨graph,?_,?_⟩,?_⟩
  · intro i j z p q
    obtain ⟨a,ha,rfl⟩ := H.val_mem.mp (show i ∈ r.val from (mem_of_mem_functions graph p).1)
    obtain ⟨b,hb,rfl⟩ := H.val_mem.mp (show j ∈ r.val from (mem_of_mem_functions graph q).1)
    have eq := (value_eq graph p).trans (value_eq graph q).symm
    rw [H.val_apply e.bij.1 ha,H.val_apply e.bij.1 hb] at eq
    exact congrArg Subtype.val (inj_eval e.bij.1 e.bij.2.1 ha hb (Subtype.ext eq))
  · apply subset_antisymm (range_subset_of_mem_function graph)
    intro z hz
    obtain ⟨b,hb,rfl⟩ := H.val_mem.mp hz
    obtain ⟨a,ha,rfl⟩ := e.bij.onto hb
    rw [← H.val_apply e.bij.1 ha]
    exact value_mem_range graph ha
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := H.val_mem.mp hi
  obtain ⟨b,hb,rfl⟩ := H.val_mem.mp hj
  rw [H.val_apply e.bij.1 ha,H.val_apply e.bij.1 hb]
  exact e.order a ha b hb

theorem val_node (A r f : ↥H.Target) :
    (node A r f).val = node A.val r.val f.val := by
  rw [node,H.val_pair,H.val_pair]; rfl

theorem val_root (r : Root x) :
    Root x.val ∧ Trees.mask x.val = (Trees.mask x).val ∧ len x.val = (len x).val ∧
      rule x.val = (rule x).val ∧ domain (rule x.val) = (domain (rule x)).val := by
  have funf := H.val_function (isFunction_iff.mp r.2)
  have m := congrArg Subtype.val r.1
  rw [H.val_node] at m
  generalize h : x.val = v at m ⊢
  rw [m]
  simp only [Root,mask_node,len_node,rule_node]
  exact ⟨⟨trivial,IsFunction.of_mem funf⟩,trivial,trivial,trivial,domain_eq_of_mem_function funf⟩

theorem val_child (r : Root x) (hi : i ∈ domain (rule x)) :
    child x.val i.val = (child x i).val := by
  rw [child,(H.val_root r).2.2.2.1]
  exact H.val_apply (isFunction_iff.mp r.2) hi

theorem val_cut {F : V} {t : ↥H.Target} (eq : ∀ q ∈ t, (E ‘ q).val = F ‘ q.val)
    (c : Cut E t x y) : Cut F t.val x.val y.val := by
  obtain ⟨p,cert,m⟩ := c
  refine ⟨p.val,?_,by rw [← H.val_pair]; exact m⟩
  intro u v h
  have pair := H.ultra.transitive H.well p.property h
  have both := H.ultra.transitive H.well pair (show ({u,v} : V) ∈ ⟨u,v⟩ₖ by simp [kpair])
  let X : ↥H.Target := ⟨u,H.ultra.transitive H.well both (by simp)⟩
  let Y : ↥H.Target := ⟨v,H.ultra.transitive H.well both (by simp)⟩
  have h' : ⟨X,Y⟩ₖ ∈ p := by
    change (⟨X,Y⟩ₖ : ↥H.Target).val ∈ p.val
    rw [H.val_pair]
    exact h
  change Clause F t.val _ X.val Y.val
  rcases cert X Y h' with ⟨e,f⟩ | ⟨rx,case⟩
  · exact .inl ⟨(congrArg Subtype.val e).trans H.val_empty,
      (congrArg Subtype.val f).trans H.val_empty⟩
  obtain ⟨rt,maskx,_,_,domx⟩ := H.val_root rx
  refine .inr ⟨rt,?_⟩
  rw [maskx,← H.val_inter]
  rcases case with ⟨full,e⟩ | ⟨ne,ry,my,pref,lt,sub,next⟩
  · exact .inl ⟨congrArg Subtype.val full,(congrArg Subtype.val e).trans H.val_empty⟩
  obtain ⟨ru,masky,leny,_,domy⟩ := H.val_root ry.root
  have dom : domain (rule Y.val) = F ‘ (len Y.val) := by
    rw [domy,ry.2.2,leny,eq _ lt]
  refine .inr ⟨fun e => ne (Subtype.ext e),⟨ru.1,ru.2,dom⟩,
    masky.trans (congrArg Subtype.val my),?_,?_,?_,?_⟩
  · rw [leny]
    refine ⟨H.val_ordinal pref.1,?_⟩
    obtain ⟨a,e⟩ := orderType_iff.mp pref.2
    rw [← H.val_inter]
    exact (H.val_enum e).orderType
  · rw [leny]
    exact lt
  · rw [leny,← eq _ lt,domx]
    exact H.val_subset sub
  intro j hj
  rw [leny,← eq _ lt] at hj
  obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hj
  have hy : i ∈ domain (rule Y) := by rwa [ry.2.2]
  change ⟨child X.val i.val,child Y.val i.val⟩ₖ ∈ p.val
  rw [H.val_child rx (sub i hi),H.val_child ry.root hy,← H.val_pair]
  exact next i hi

end Cardinals.Triples.Huge.Witness
end
