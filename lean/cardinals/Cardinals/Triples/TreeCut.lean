module

public import Cardinals.Triples.TreeCode
public import Cardinals.Triples.MaskOrder

/-!
# Recursive restriction of raw trees

At a proper prefix retain precisely the arguments belonging to the
shorter domain. They are their own lifts. Compatibility with *all* lifts
is a separate legality test. A certificate is a graph of recursive calls
closed under the selected children. Uniqueness uses internal Foundation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open TransitiveClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E t u x y z i : V}

/-- Only output nodes consult the family E, and only below the requested
width. This allows restriction to be computed before the next level exists. -/
def Root (x : V) := x = node (mask x) (len x) (rule x) ∧ IsFunction (rule x)
instance root_def : ℒₛₑₜ-predicate[V] Root := by unfold Root; definability

theorem Root.ne (a : Root x) : x ≠ ∅ := a.1.symm ▸ node_ne _ _ _

theorem Raw.root (a : Raw E x) : Root x := ⟨a.1,a.2.1⟩

theorem Root.below (a : Root x) (hi : i ∈ domain (rule x)) : child x i ∈ transClosure x := by
  have g := isFunction_iff.mp a.2
  obtain ⟨w,_,q⟩ := exists_of_mem_function g i hi
  unfold child
  rw [Huge.value_eq g q]
  exact child_below a.1 q

/-- The local alternatives for restriction. -/
def Clause (E t : V) (R : V → V → Prop) (x y : V) : Prop :=
  (x = ∅ ∧ y = ∅) ∨ Root x ∧ (
    (mask x ∩ t = t ∧ y = ∅) ∨
    (mask x ∩ t ≠ t ∧ Raw E y ∧ mask y = mask x ∩ t ∧
      MaskPrefix (mask x) t (len y) ∧ len y ∈ t ∧ E ‘ (len y) ⊆ domain (rule x) ∧
      ∀ i ∈ E ‘ (len y), R (child x i) (child y i)))

def Cert (E t p : V) : Prop :=
  ∀ x y, ⟨x,y⟩ₖ ∈ p → Clause E t (fun a b => ⟨a,b⟩ₖ ∈ p) x y

instance cert_def : ℒₛₑₜ-relation₃[V] Cert := by unfold Cert Clause; aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])

def Cut (E t x y : V) : Prop := ∃ p, Cert E t p ∧ ⟨x,y⟩ₖ ∈ p

instance cut_def : ℒₛₑₜ-relation₄[V] Cut := by unfold Cut; aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])

theorem Clause.change {R S : V → V → Prop} (h : Clause E t R x y)
    (next : ∀ a ∈ transClosure x, ∀ b ∈ transClosure y, R a b → S a b) :
    Clause E t S x y := by
  refine h.imp id (fun ⟨a,b⟩ => ⟨a,b.imp id ?_⟩)
  rintro ⟨n,c,m,l,lt,f,r⟩
  exact ⟨n,c,m,l,lt,f,fun i hi => next _ (a.below (f _ hi)) _ (c.below hi) (r i hi)⟩

theorem Cut.out (h : Cut E t x y) : Clause E t (Cut E t) x y := by
  obtain ⟨p,hp,h⟩ := h
  exact (hp x y h).change fun _ _ _ _ b => ⟨p,hp,b⟩

/-- The set certificate only needs the two transitive closures. -/
theorem Cut.intro (h : Clause E t (Cut E t) x y) : Cut E t x y := by
  let T := transClosure ({x,y} : V)
  let R (a b : V) := (a = x ∧ b = y) ∨ Cut E t a b
  obtain ⟨p,hp⟩ := separation_exists (T ×ˢ T)
    (fun w => ∃ a b, w = ⟨a,b⟩ₖ ∧ R a b) (by unfold R; definability)
  have mem (a b : V) : ⟨a,b⟩ₖ ∈ p ↔ (a ∈ T ∧ b ∈ T) ∧ R a b := by
    rw [hp,kpair_mem_iff]
    simp only [kpair_iff]
    exact and_congr_right fun _ => ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,q⟩; exact q,
      fun q => ⟨_,_,⟨rfl,rfl⟩,q⟩⟩
  refine ⟨p,?_,(mem x y).mpr
    ⟨⟨self_subset_transClosure _ (by simp),self_subset_transClosure _ (by simp)⟩,.inl ⟨rfl,rfl⟩⟩⟩
  intro a b ab
  obtain ⟨⟨at',bt⟩,r⟩ := (mem a b).mp ab
  have step : Clause E t (Cut E t) a b := by
    rcases r with ⟨rfl,rfl⟩ | c
    · exact h
    exact c.out
  exact step.change fun i hi j hj c =>
    (mem i j).mpr ⟨⟨closure_sub at' _ hi,closure_sub bt _ hj⟩,.inr c⟩

theorem Cut.empty : Cut E t ∅ ∅ := Cut.intro (.inl ⟨rfl,rfl⟩)

theorem Cut.on_empty (h : Cut E t ∅ y) : y = ∅ :=
  h.out.elim And.right (fun a => (a.1.ne rfl).elim)

theorem Cut.full (a : Root x) (m : mask x ∩ t = t) : Cut E t x ∅ :=
  Cut.intro (.inr ⟨a,.inl ⟨m,rfl⟩⟩)

theorem Cut.unique (a : Cut E t x y) (b : Cut E t x z) : y = z := by
  suffices ∀ x : V, ∀ y z, Cut E t x y → Cut E t x z → y = z from this _ _ _ a b
  refine descend (fun x => ∀ y z, Cut E t x y → Cut E t x z → y = z)
    (by aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])) ?_
  intro x ih y z a b
  rcases a.out with ⟨rfl,rfl⟩ | ⟨r,ha⟩
  · exact b.on_empty.symm
  have hb := (b.out.resolve_left (fun h => r.ne h.1)).2
  rcases ha with ⟨ft,rfl⟩ | ⟨nt,ry,my,py,_,sy,ay⟩
  · exact (hb.resolve_right (fun h => h.1 ft)).2.symm
  obtain ⟨_,rz,mz,pz,_,_,az⟩ := hb.resolve_left (fun h => nt h.1)
  have eq := py.unique pz
  exact ry.ext rz (my.trans mz.symm) eq fun i hi =>
    ih _ (r.below (sy _ hi)) _ _ (ay i hi) (az i (by rwa [← eq]))

/-- Restricting a restricted tree gives exactly the direct tree, including
the whole child graph. A full first prefix makes the smaller one full. -/
theorem Cut.comp (a : Cut E t x y) (b : Cut E u y z) (ut : u ⊆ t) : Cut E u x z := by
  suffices ∀ x : V, ∀ y z, Cut E t x y → Cut E u y z → Cut E u x z from this _ _ _ a b
  refine descend (fun x => ∀ y z, Cut E t x y → Cut E u y z → Cut E u x z)
    (by aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])) ?_
  intro x ih y z a b
  have inter : (mask x ∩ t) ∩ u = mask x ∩ u := by
    rw [inter_assoc,inter_eq_right_of_subset ut]
  rcases a.out with ⟨rfl,rfl⟩ | ⟨rx,ha⟩
  · rw [b.on_empty]; exact Cut.empty
  rcases ha with ⟨ft,rfl⟩ | ⟨_,ry,my,_,_,sy,ay⟩
  · rw [b.on_empty]
    exact Cut.full rx (by rw [← inter,ft,inter_eq_right_of_subset ut])
  have eq : mask y ∩ u = mask x ∩ u := by rw [my,inter]
  have hb := (b.out.resolve_left (fun h => ry.ne h.1)).2
  rcases hb with ⟨ft,rfl⟩ | ⟨nz,rz,mz,pz,lz,sz,az⟩
  · exact Cut.full rx (eq.symm.trans ft)
  rw [ry.2.2] at sz
  refine Cut.intro (.inr ⟨rx,.inr ⟨fun h => nz (eq.trans h),rz,mz.trans eq,?_,lz,
    subset_trans sz sy,?_⟩⟩)
  · unfold MaskPrefix at *
    rwa [← eq]
  intro i hi
  exact ih _ (rx.below (sy _ (sz _ hi))) _ _ (ay i (sz _ hi)) (az i hi)

theorem Cut.change {D : V} (a : Cut E t x y) (eq : ∀ r ∈ t, E ‘ r = D ‘ r) :
    Cut D t x y := by
  obtain ⟨p,hp,h⟩ := a
  refine ⟨p,?_,h⟩
  intro i j ij
  refine (hp i j ij).imp id (fun ⟨r,c⟩ => ⟨r,c.imp id ?_⟩)
  rintro ⟨n,b,m,k,jt,f,g⟩
  have e := eq _ jt
  refine ⟨n,⟨b.1,b.2.1,b.2.2.trans e⟩,m,k,jt,?_,?_⟩
  · rwa [← e]
  rwa [← e]

theorem Cut.same {D : V} (eq : ∀ r ∈ t, E ‘ r = D ‘ r) :
    Cut E t x y ↔ Cut D t x y :=
  ⟨fun a => a.change eq,fun a => a.change (fun r h => (eq r h).symm)⟩

end Cardinals.Triples.Trees
end

