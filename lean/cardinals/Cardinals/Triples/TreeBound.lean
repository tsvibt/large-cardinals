module

public import Cardinals.Triples.TreeBoundSets
public import Cardinals.Triples.TreeCode

/-! A set bound for the raw tree codes at one width. No legality conditions
are needed. We allow all masks in the powerset of s and all child graphs
on any subset of D. The constructors are the actual nested Kuratowski
pairs, so no decoding or relabeling is required. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.NaturalNumberRec FFL.FirstOrder.SetTheory.TransitiveClosure

namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {X T x y f D s : V}

namespace Addresses

def spec : Blueprint 1 where
  zero := “y T. y = T”
  succ := f“y z i T. !union.dfn z (!prod.dfn z z) = y”

def growth : Construction V spec where
  zero v := v 0
  succ _ _ z := z ∪ (z ×ˢ z)
  zero_defined := ⟨fun _ => by simp [spec]⟩
  succ_defined := ⟨fun _ => by simp [spec,eq_comm]⟩

theorem growth_def (T : V) : ℒₛₑₜ-function₁ growth.result ![T] := by
  refine ⟨⟨spec.resultDef.emb/[#0,#1,&T],?_⟩⟩
  intro v
  simp [growth.result_defined (V := V).iff ![v 0,v 1,T]]
  simp [Matrix.vec_single_eq_const]

/-- Close an arbitrary set of names under ordered pairing by internal
recursion of length ω. -/
theorem extend (T : V) : ∃ X : V, Addresses X ∧ T ⊆ X := by
  let S := insert (∅ : V) T
  let g := growth.result ![S]
  have d : ℒₛₑₜ-function₁ g := growth_def S
  have start : g 0 = S := growth.result_zero ![S]
  have step (i : V) (hi : i ∈ (ω : V)) :
      g (succ i) = g i ∪ (g i ×ˢ g i) := growth.result_succ ![S] hi
  have mono : ∀ j ∈ (ω : V), ∀ i ∈ j, g i ⊆ g j := by
    refine naturalNumber_induction (fun j => ∀ i ∈ j, g i ⊆ g j) (by definability) ?_ ?_
    · simp [zero_def]
    · intro j hj ih i hi a ha
      rw [step j hj]
      apply mem_union_iff.mpr
      left
      rcases mem_succ_iff.mp hi with rfl|ij
      · exact ha
      · exact ih i ij a ha
  obtain ⟨Y,hY⟩ := replacement_exists ω g d
  let X := ⋃ˢ Y
  have xs (x : V) : x ∈ X ↔ ∃ i ∈ (ω : V), x ∈ g i := by
    simp [X,mem_sUnion_iff,hY]
  have base : S ⊆ X := fun a ha => (xs a).mpr ⟨0,zero_mem_ω,start.symm ▸ ha⟩
  refine ⟨X,⟨base _ (by simp [S]),?_⟩,fun a ha => base _ (mem_insert.mpr (.inr ha))⟩
  intro a ha b hb
  obtain ⟨i,hi,ai⟩ := (xs a).mp ha
  obtain ⟨j,hj,bj⟩ := (xs b).mp hb
  have together : ∃ t ∈ (ω : V), a ∈ g t ∧ b ∈ g t := by
    have ord : IsOrdinal (ω : V) := inferInstance
    rcases ord.trichotomy i hi j hj with ij|rfl|ji
    · exact ⟨j,hj,mono j hj i ij _ ai,bj⟩
    · exact ⟨i,hi,ai,bj⟩
    · exact ⟨i,hi,ai,mono i hi j ji _ bj⟩
  obtain ⟨t,ht,at',bt⟩ := together
  refine (xs _).mpr ⟨_,ω_succ_closed ht,?_⟩
  rw [step t ht]
  exact mem_union_iff.mpr (.inr (kpair_mem_iff.mpr ⟨at',bt⟩))

variable (h : Addresses X)
include h

theorem indexed (x : V) (sub : x ⊆ X) (sm : ∀ y ∈ x, Small X y) : Small X x :=
  h.combine x (· = ·) (by definability) (by intros; subst_vars; rfl)
    (fun y hy => ⟨_,sub y hy,rfl⟩) sm

theorem base (t : IsTransitive T) (sub : T ⊆ X) (x : V) (hx : x ∈ T) :
    Small X x := by
  refine Huge.set_induction (fun y => y ∈ T → Small X y) (by definability) ?_ x hx
  intro a ih ha
  exact h.indexed a (subset_trans (t.transitive a ha) sub)
    (fun y hy => ih _ hy (t.transitive a ha y hy))

theorem empty : Small X ∅ := h.indexed ∅ (by simp) (by simp)

theorem two (hx : Small X x) (hy : Small X y) : Small X ({x,y} : V) := by
  let a := (∅ : V)
  let b := ⟨a,a⟩ₖ
  have neq : b ≠ a := pair_ne_root _ _
  let P (i z : V) := (i = a ∧ z = x) ∨ (i = b ∧ z = y)
  refine h.combine _ P (by unfold P; definability) ?_ ?_ ?_
  · intro i z w hz hw
    unfold P at *
    grind
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨a,h.root,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,h.pair _ h.root _ h.root,.inr ⟨rfl,mem_singleton_iff.mp hz⟩⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hx
    · exact (mem_singleton_iff.mp hz) ▸ hy

theorem ordered (hx : Small X x) (hy : Small X y) : Small X ⟨x,y⟩ₖ := by
  have one : Small X ({x} : V) := by simpa using h.two hx hx
  exact h.two one (h.two hx hy)

theorem graph (hf : IsFunction f) (dom : domain f ⊆ X)
    (args : ∀ i ∈ domain f, Small X i) (vals : ∀ i ∈ domain f, Small X (f ‘ i)) :
    Small X f := by
  let L (i z : V) := z = ⟨i,f ‘ i⟩ₖ
  have graph := isFunction_iff.mp hf
  refine h.combine f L (by unfold L; definability) (fun _ _ _ a b => a.trans b.symm) ?_ ?_
  · intro z hz
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
    exact ⟨_,dom _ hi,by unfold L; rw [Huge.value_eq graph hz]⟩
  · intro z hz
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
    rw [← Huge.value_eq graph hz]
    exact h.ordered (args _ hi) (vals _ hi)

end Addresses


/-- A fixed bound on all nested codes from the two alphabets s and D. -/
theorem tree_bound_graph (s D : V) :
    ∃ B : V, ∅ ∈ B ∧ ∀ A, A ⊆ s → ∀ r ∈ s, ∀ f, IsFunction f →
      domain f ⊆ D → (∀ i ∈ domain f, f ‘ i ∈ B) → node A r f ∈ B := by
  let T := transClosure (s ∪ D)
  have tr : IsTransitive T := isTransitive_transClosure
  have st : s ⊆ T := fun _ h => self_subset_transClosure _ (mem_union_iff.mpr (.inl h))
  have dt : D ⊆ T := fun _ h => self_subset_transClosure _ (mem_union_iff.mpr (.inr h))
  obtain ⟨X,h,sub⟩ := Addresses.extend T
  obtain ⟨B,hB⟩ := small_set X
  refine ⟨B,(hB _).mpr h.empty,?_⟩
  intro A hA r hr f hf hd hv
  have at' := subset_trans hA st
  have ft := subset_trans hd dt
  have a := h.indexed A (subset_trans at' sub) (fun i hi => h.base tr sub _ (at' i hi))
  have b := h.graph hf (subset_trans ft sub) (fun i hi => h.base tr sub _ (ft i hi))
    (fun i hi => (hB _).mp (hv i hi))
  exact (hB _).mpr (h.ordered a (h.ordered (h.base tr sub _ (st r hr)) b))

/-- In particular, a single set is closed under all raw nodes with child
domain any subset of D. This includes empty child domains. -/
theorem tree_bound (s D : V) :
    ∃ B : V, ∅ ∈ B ∧ ∀ A, A ⊆ s → ∀ r ∈ s, ∀ Y, Y ⊆ D →
      ∀ f ∈ B ^ Y, node A r f ∈ B := by
  obtain ⟨B,e,cl⟩ := tree_bound_graph s D
  refine ⟨B,e,?_⟩
  intro A ha r hr Y sub f hf
  apply cl A ha r hr f (IsFunction.of_mem hf)
  · rwa [domain_eq_of_mem_function hf]
  · intro i hi
    rw [domain_eq_of_mem_function hf] at hi
    exact range_subset_of_mem_function hf _ (value_mem_range hf hi)


/-- Any definable hereditary class with masks from s and branches from D
is a set, even if it omits some of the possible node constructors. -/
theorem collect_trees (s D : V) (P : V → Prop) (dP : ℒₛₑₜ-predicate P)
    (decompose : ∀ x, P x → x = ∅ ∨ ∃ A, A ⊆ s ∧ ∃ r ∈ s, ∃ f : V,
      x = node A r f ∧ IsFunction f ∧ domain f ⊆ D ∧ ∀ i ∈ domain f, P (f ‘ i)) :
    ∃ B : V, ∀ x, x ∈ B ↔ P x := by
  obtain ⟨B,e,build⟩ := tree_bound_graph s D
  have incl : ∀ x, P x → x ∈ B := by
    refine descend (fun x => P x → x ∈ B) (by definability) ?_
    intro x ih hx
    rcases decompose x hx with rfl|⟨A,ha,r,hr,f,rfl,hf,dom,c⟩
    · exact e
    apply build A ha r hr f hf dom
    intro i hi
    obtain ⟨z,hz⟩ := mem_domain_iff.mp hi
    apply ih _ _ (c i hi)
    rw [Huge.value_eq (isFunction_iff.mp hf) hz]
    apply child_below (i := i)
    · simp
    · simpa using hz
  obtain ⟨L,hL⟩ := separation_exists B P dP
  exact ⟨L,fun x => (hL x).trans (and_iff_right_of_imp (incl x))⟩

/-- One step of the legal-family recursion. E records the lower domains.
The local test P is independent of the family L currently being built. -/
def Admit (s E : V) (P : V → Prop) (L x : V) : Prop :=
  x = ∅ ∨ Raw E x ∧ mask x ⊆ s ∧ len x ∈ s ∧ P x ∧
    ∀ i ∈ E ‘ (len x), child x i ∈ L

theorem admit_def (s E : V) {P : V → Prop} (dP : ℒₛₑₜ-predicate P) :
    ℒₛₑₜ-relation (Admit s E P) := by
  unfold Admit
  definability

variable {E L M : V} {P : V → Prop}

theorem Admit.mono (a : Admit s E P L x) (sub : L ⊆ M) : Admit s E P M x := by
  rcases a with e|⟨r,m,l,p,c⟩
  · exact .inl e
  · exact .inr ⟨r,m,l,p,fun i hi => sub _ (c i hi)⟩

/-- Every family that decomposes by this rule is contained in any family
closed under the rule. Descent is on the literal nested codes. -/
theorem family_subset (a : ∀ x ∈ L, Admit s E P L x)
    (b : ∀ x, Admit s E P M x → x ∈ M) : L ⊆ M := by
  refine descend (fun x => x ∈ L → x ∈ M) (by definability) ?_
  intro x ih hx
  apply b
  rcases a _ hx with e|⟨r,m,l,p,c⟩
  · exact .inl e
  · exact .inr ⟨r,m,l,p,fun i hi => ih _ (r.below hi) (c i hi)⟩

/-- A set closed under the local rule, with no assumption on E outside
the lengths in s. -/
theorem closed_family (s E : V) (P : V → Prop) :
    ∃ B : V, ∀ x, Admit s E P B x → x ∈ B := by
  obtain ⟨B,e,build⟩ := tree_bound_graph s (⋃ˢ range E)
  refine ⟨B,?_⟩
  rintro x (rfl|⟨r,m,l,_,c⟩)
  · exact e
  have dom : domain (rule x) ⊆ ⋃ˢ range E := by
    rw [r.2.2]
    intro i hi
    exact (mem_sep_iff.mp hi).1
  have vals : ∀ i ∈ domain (rule x), (rule x) ‘ i ∈ B := by
    rw [r.2.2]
    exact c
  exact r.1.symm ▸ build _ m _ l _ r.2.1 dom vals

/-- Intersect all closed sets, then apply the rule once. Monotonicity
makes that one-step image closed as well, giving the reverse inclusion.
Uniqueness follows independently by descent. -/
theorem legal_family (s E : V) (P : V → Prop) (dP : ℒₛₑₜ-predicate P) :
    ∃! L : V, ∀ x, x ∈ L ↔ Admit s E P L x := by
  have da := admit_def s E dP
  let closed (B : V) := ∀ x, Admit s E P B x → x ∈ B
  have dc : ℒₛₑₜ-predicate closed := by unfold closed; definability
  obtain ⟨B,hB⟩ := closed_family s E P
  obtain ⟨L,hL⟩ := separation_exists B (fun x => ∀ C, closed C → x ∈ C) (by definability)
  have least (C : V) (hC : closed C) : L ⊆ C :=
    fun _ hx => ((hL _).mp hx).2 _ hC
  have cl : closed L := by
    intro x hx
    have all (C : V) (hC : closed C) := hC x (hx.mono (least C hC))
    exact (hL _).mpr ⟨all B hB,all⟩
  obtain ⟨M,hM⟩ := separation_exists L (Admit s E P L) (by definability)
  have sub : M ⊆ L := fun _ hm => ((hM _).mp hm).1
  have cm : closed M := fun x hx =>
    (hM _).mpr ⟨cl _ (hx.mono sub),hx.mono sub⟩
  have out (x : V) (hx : x ∈ L) : Admit s E P L x :=
    ((hM _).mp (least M cm x hx)).2
  refine ⟨L,fun x => ⟨out x,cl x⟩,?_⟩
  intro K hK
  exact subset_antisymm (family_subset (fun x => (hK x).mp) cl)
    (least K (fun x => (hK x).mpr))

end Cardinals.Triples.Trees
end
