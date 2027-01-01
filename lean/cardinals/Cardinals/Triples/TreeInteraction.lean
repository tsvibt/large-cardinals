module

public import Cardinals.Triples.TreeLaw

/-!
# Ordinal actions at a tree node

All enumerations, masks and markers live in the membership model. The three
interaction equations can therefore be tested before the width recursion.
Padding only changes the value of a saturated evaluation. The same change
of marker describes the action of a canonical initial mask on its domain
together with the endpoint.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Classical

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {s t x b a i d : V}

local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- The empty label has the full mask. -/
def Shape (s x : V) : Prop := x = ∅ ∨ MaskCross (mask x) (len x) s

instance shape_def : ℒₛₑₜ-relation[V] Shape := by unfold Shape; tree_def

/-- Union of the enumerations. At a proper node there is exactly one. -/
def enumGraph (x : V) :=
  ⋃ˢ (sep (℘ ((len x) ×ˢ (mask x))) (fun a => MaskEnum a (len x) (mask x)) (by tree_def))

theorem mem_enumGraph {p : V} :
    p ∈ enumGraph x ↔ ∃ a, MaskEnum a (len x) (mask x) ∧ p ∈ a := by
  unfold enumGraph
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨a,h,hp⟩
    exact ⟨a,(mem_sep_iff.mp h).2,hp⟩
  · rintro ⟨a,e,hp⟩
    exact ⟨a,mem_sep_iff.mpr ⟨function_subset_power_prod _ _ _ e.bij.1,e⟩,hp⟩

instance enumGraph_def : ℒₛₑₜ-function₁[V] enumGraph := by
  have h : ℒₛₑₜ-relation (fun g x : V => ∀ p, p ∈ g ↔
      ∃ a, MaskEnum a (len x) (mask x) ∧ p ∈ a) := by tree_def
  exact Language.Definable.of_iff h (fun v => by
    change v 0 = enumGraph (v 1) ↔ _
    simp only [mem_ext_iff,mem_enumGraph])

theorem enumGraph_eq [IsOrdinal (len x)] (e : MaskEnum a (len x) (mask x)) :
    enumGraph x = a := by
  ext p
  rw [mem_enumGraph]
  exact ⟨fun ⟨_,f,h⟩ => f.unique e ▸ h,fun h => ⟨a,e,h⟩⟩

def rootAct (s x i : V) := if i ∈ len x then (enumGraph x) ‘ i else s

def act (s x i : V) := if x = ∅ then i else rootAct s x i

def maskAt (s x : V) := if x = ∅ then s else mask x

def firstMove (s x : V) := if x = ∅ then s else ⋂ˢ (s \ mask x)

instance rootAct_def : ℒₛₑₜ-function₃[V] rootAct := by
  have h : ℒₛₑₜ-relation₄ (fun z s x i : V =>
    (i ∈ len x ∧ z = (enumGraph x) ‘ i) ∨ (i ∉ len x ∧ z = s)) := by tree_def
  exact Language.Definable.of_iff h (fun _ => eq_ite_iff)

instance act_def : ℒₛₑₜ-function₃[V] act := by
  have h : ℒₛₑₜ-relation₄ (fun z s x i : V =>
    (x = ∅ ∧ z = i) ∨ (x ≠ ∅ ∧ z = rootAct s x i)) := by tree_def
  exact Language.Definable.of_iff h (fun _ => eq_ite_iff)

instance maskAt_def : ℒₛₑₜ-function₂[V] maskAt := by
  have h : ℒₛₑₜ-relation₃ (fun z s x : V =>
    (x = ∅ ∧ z = s) ∨ (x ≠ ∅ ∧ z = mask x)) := by tree_def
  exact Language.Definable.of_iff h (fun _ => eq_ite_iff)

instance firstMove_def : ℒₛₑₜ-function₂[V] firstMove := by
  have h : ℒₛₑₜ-relation₃ (fun z s x : V =>
    (x = ∅ ∧ z = s) ∨ (x ≠ ∅ ∧ z = ⋂ˢ (s \ mask x))) := by tree_def
  exact Language.Definable.of_iff h (fun _ => eq_ite_iff)

/-- Intertwining through the endpoint, transport of the first move,
and equality with the direct image of the argument's mask. -/
def Interaction (s x : V) : Prop :=
  ∀ b ∈ domain (rule x),
    (∀ i ∈ succ (len x), act s (child x b) (rootAct s x i) =
      rootAct s x (act (len x) b i)) ∧
    firstMove s (child x b) = rootAct s x (firstMove (len x) b) ∧
    (∀ y, y ∈ maskAt s (child x b) ∩ mask x ↔
      ∃ i ∈ len x, i ∈ maskAt (len x) b ∧ y = rootAct s x i)

instance interaction_def : ℒₛₑₜ-relation[V] Interaction := by unfold Interaction; tree_def


@[simp] theorem act_unit (s i : V) : act s ∅ i = i := ite_eq_left rfl

@[simp] theorem maskAt_unit (s : V) : maskAt s ∅ = s := ite_eq_left rfl

@[simp] theorem firstMove_unit (s : V) : firstMove s ∅ = s := ite_eq_left rfl

theorem act_proper (hx : x ≠ ∅) : act s x i = rootAct s x i := ite_eq_right hx

theorem maskAt_proper (hx : x ≠ ∅) : maskAt s x = mask x := ite_eq_right hx

theorem rootAct_at (hi : i ∈ len x) : rootAct s x i = (enumGraph x) ‘ i := ite_eq_left hi

theorem rootAct_sat (hi : i ∉ len x) : rootAct s x i = s := ite_eq_right hi

theorem rootAct_mem (h : MaskCross (mask x) (len x) s) (hi : i ∈ len x) :
    rootAct s x i ∈ mask x := by
  have ol := h.1
  obtain ⟨a,e⟩ := orderType_iff.mp h.orderType
  rw [rootAct_at hi,enumGraph_eq e]
  exact e.bij.into hi

theorem Shape.mask_subset (h : Shape s x) : maskAt s x ⊆ s := by
  by_cases hx : x = ∅
  · rw [hx,maskAt_unit]
  rw [maskAt_proper hx]
  exact (h.resolve_left hx).2.1

theorem Shape.act_mem (h : Shape s x) (hi : i ∈ succ s) : act s x i ∈ succ s := by
  by_cases hx : x = ∅
  · rwa [hx,act_unit]
  rw [act_proper hx]
  by_cases hi : i ∈ len x
  · have c := h.resolve_left hx
    exact mem_subset_refl s _ (c.2.1 _ (rootAct_mem c hi))
  rw [rootAct_sat hi]
  exact mem_succ_self s

theorem firstMove_eq [os : IsOrdinal s] (hx : x ≠ ∅) (ds : d ∈ s)
    (sub : d ⊆ mask x) (missing : d ∉ mask x) : firstMove s x = d := by
  have md : d ∈ s \ mask x := mem_sdiff_iff.mpr ⟨ds,missing⟩
  rw [firstMove,ite_eq_right hx]
  ext z
  rw [mem_sInter_iff]
  refine ⟨fun u => u.2 d md,fun zd => ⟨⟨d,md⟩,?_⟩⟩
  intro y hy
  obtain ⟨ys,miss⟩ := mem_sdiff_iff.mp hy
  rcases os.trichotomy _ ds _ ys with lt | eq | gt
  · exact (IsOrdinal.of_mem ys).transitive _ lt _ zd
  · exact eq ▸ zd
  · exact (miss (sub _ gt)).elim

theorem firstMove_spec [IsOrdinal s] (h : MaskCross (mask x) (len x) s)
    (hx : x ≠ ∅) : firstMove s x ∈ s ∧ firstMove s x ⊆ mask x ∧
      firstMove s x ∉ mask x := by
  obtain ⟨_,_,_,d,_,ds,sub,missing,_⟩ := h
  rw [firstMove_eq hx ds sub missing]
  exact ⟨ds,sub,missing⟩

theorem Shape.first_mem [IsOrdinal s] (h : Shape s x) : firstMove s x ∈ succ s := by
  by_cases hx : x = ∅
  · rw [hx,firstMove_unit]
    exact mem_succ_self s
  exact mem_subset_refl s _ (firstMove_spec (h.resolve_left hx) hx).1

/-- The injection of the old evaluations into a larger width.
Its only change on the old domain is to send the old marker to the new one. -/
def shiftMarker (s t i : V) := if i = s then t else i

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] in
@[simp] theorem shiftMarker_top (s t : V) : shiftMarker s t s = t := ite_eq_left rfl

theorem shiftMarker_mem (hi : i ∈ s) : shiftMarker s t i = i := ite_eq_right (ne_of_mem hi)

theorem rootAct_pad (h : MaskCross (mask x) (len x) s) (t i : V) :
    rootAct t x i = shiftMarker s t (rootAct s x i) := by
  by_cases hi : i ∈ len x
  · rw [shiftMarker_mem (h.2.1 _ (rootAct_mem h hi)),rootAct_at hi,rootAct_at hi]
  rw [rootAct_sat hi,rootAct_sat hi,shiftMarker_top]

theorem Shape.act_pad [IsOrdinal s] [IsOrdinal t] (h : Shape s x)
    (st : s ⊆ t) (i : V) :
    act t x (shiftMarker s t i) = shiftMarker s t (act s x i) := by
  by_cases hx : x = ∅
  · rw [hx,act_unit,act_unit]
  have c := h.resolve_left hx
  rw [act_proper hx,act_proper hx,← rootAct_pad c]
  by_cases eq : i = s
  · rw [eq,shiftMarker_top,rootAct_sat (mem_asymm (st _ c.lt)),rootAct_sat (mem_asymm c.lt)]
  rw [shiftMarker,ite_eq_right eq]

theorem Shape.first_pad [IsOrdinal s] [IsOrdinal t] (h : Shape s x)
    (st : s ⊆ t) : firstMove t x = shiftMarker s t (firstMove s x) := by
  by_cases hx : x = ∅
  · rw [hx,firstMove_unit,firstMove_unit,shiftMarker_top]
  obtain ⟨ds,sub,miss⟩ := firstMove_spec (h.resolve_left hx) hx
  rw [shiftMarker_mem ds]
  exact firstMove_eq hx (st _ ds) sub miss

theorem Shape.mask_pad (h : Shape s x) (st : s ⊆ t) :
    maskAt t x ∩ s = maskAt s x := by
  by_cases hx : x = ∅
  · rw [hx,maskAt_unit,maskAt_unit,inter_eq_right_of_subset st]
  rw [maskAt_proper hx,maskAt_proper hx,inter_eq_left_of_subset (h.resolve_left hx).2.1]


/-- The interaction laws survive padding from s to t. Legality of the
arguments plays no role as their width is unchanged. -/
theorem Interaction.pad [IsOrdinal s] [IsOrdinal t] (h : Interaction s x)
    (cross : MaskCross (mask x) (len x) s) (st : s ⊆ t)
    (children : ∀ b ∈ domain (rule x), Shape s (child x b)) : Interaction t x := by
  intro b hb
  obtain ⟨eq,first,image⟩ := h b hb
  have c := children b hb
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [rootAct_pad cross,c.act_pad st,eq i hi,rootAct_pad cross t]
  · rw [c.first_pad st,first,rootAct_pad cross t]
  intro y
  have same : y ∈ maskAt t (child x b) ∩ mask x ↔ y ∈ maskAt s (child x b) ∩ mask x := by
    rw [← c.mask_pad st,mem_inter_iff,mem_inter_iff,mem_inter_iff]
    exact ⟨fun u => ⟨⟨u.1,cross.2.1 _ u.2⟩,u.2⟩,fun u => ⟨u.1.1,u.2⟩⟩
  rw [same,image]
  exact exists_congr fun i => and_congr_right fun hi => by rw [rootAct_at hi,rootAct_at hi]

theorem rootAct_initial [IsOrdinal (len x)] (initial : mask x = len x)
    (hi : i ∈ len x) : rootAct s x i = i := by
  have e : MaskEnum (identity (len x)) (len x) (mask x) := by rw [initial]; exact .initial _
  rw [rootAct_at hi,enumGraph_eq e,identity_at hi]

theorem rootAct_initial_shift [IsOrdinal (len x)] (initial : mask x = len x)
    (hi : i ∈ succ (len x)) : rootAct s x i = shiftMarker (len x) s i := by
  rcases mem_succ_iff.mp hi with rfl | lt
  · rw [rootAct_sat (mem_irrefl _),shiftMarker_top]
  rw [rootAct_initial initial lt,shiftMarker_mem lt]

/-- A canonical cut keeps the entire argument tree unchanged as its child. -/
theorem Interaction.initial [os : IsOrdinal s] (cross : MaskCross (mask x) (len x) s)
    (initial : mask x = len x) (unchanged : ∀ b ∈ domain (rule x), child x b = b)
    (valid : ∀ b ∈ domain (rule x), Shape (len x) b) : Interaction s x := by
  have ol := cross.1
  have sub := os.transitive _ cross.lt
  intro b hb
  have h := valid b hb
  rw [unchanged b hb]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [rootAct_initial_shift initial hi,h.act_pad sub,
      rootAct_initial_shift initial (h.act_mem hi)]
  · rw [h.first_pad sub,rootAct_initial_shift initial h.first_mem]
  intro y
  rw [initial,h.mask_pad sub]
  constructor
  · intro u
    have hi := h.mask_subset y u
    exact ⟨y,hi,u,(rootAct_initial initial hi).symm⟩
  rintro ⟨i,hi,u,rfl⟩
  rwa [rootAct_initial initial hi]


theorem enumGraph_spec (h : MaskCross (mask x) (len x) s) :
    MaskEnum (enumGraph x) (len x) (mask x) := by
  have ol := h.1
  obtain ⟨a,e⟩ := orderType_iff.mp h.orderType
  rwa [enumGraph_eq e]

/-- The least omitted point really is the threshold of movement. -/
theorem Shape.fix [IsOrdinal s] (h : Shape s x) (hi : i ∈ firstMove s x) :
    act s x i = i := by
  by_cases hx : x = ∅
  · rw [hx,act_unit]
  have c := h.resolve_left hx
  have ol := c.1
  obtain ⟨ds,sub,_⟩ := firstMove_spec c hx
  have od := IsOrdinal.of_mem ds
  have p : MaskPrefix (mask x) (firstMove s x) (firstMove s x) :=
    ⟨od,by rw [inter_eq_right_of_subset sub]; exact (MaskEnum.initial _).orderType⟩
  have il := p.le_length c.orderType _ hi
  rw [act_proper hx,rootAct_at il]
  exact (enumGraph_spec c).fix_below sub hi

theorem Shape.rise [IsOrdinal s] (h : Shape s x) (di : firstMove s x ⊆ i)
    (hi : i ∈ s) : i ∈ act s x i := by
  have hx : x ≠ ∅ := by
    intro eq
    rw [eq,firstMove_unit] at di
    exact mem_irrefl _ (di _ hi)
  have c := h.resolve_left hx
  rw [act_proper hx]
  by_cases il : i ∈ len x
  · obtain ⟨ds,_,miss⟩ := firstMove_spec c hx
    rw [rootAct_at il]
    exact c.rise (enumGraph_spec c) ds miss di il
  rwa [rootAct_sat il]


end Cardinals.Triples.Trees
end
