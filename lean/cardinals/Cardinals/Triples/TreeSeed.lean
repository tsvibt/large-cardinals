module

public import Cardinals.Triples.TreeElementary

/-!
# The new mask and its trajectory inside the target

Closure on the old last ordinal gives the increasing enumeration of
its image set. Append the endpoint image and record the three steps
before saturation as a finite graph in the target itself.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Trees WindowInduction
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V}

theorem Trees.flight_three {a r s X : V} (hk : k ∈ r) (hl : l ∈ r) (hd : d ∈ r)
    (hs : r ⊆ s) (hx : X ∈ s) (out : X ∉ r)
    (e : a ‘ k = l) (f : a ‘ l = d) (g : a ‘ d = X) : ∃ w, MaskFlight a r k 3 w := by
  let u := insert ⟨(0 : V),k⟩ₖ (∅ : V)
  let v := insert ⟨(1 : V),l⟩ₖ u
  let w := insert ⟨(2 : V),d⟩ₖ v
  let p := insert ⟨(3 : V),X⟩ₖ w
  have emp : (∅ : V) ∈ s ^ (0 : V) := by simp [zero_def,mem_function_iff]
  have m : u ∈ s ^ (1 : V) := append emp (hs _ hk)
  have n : v ∈ s ^ (2 : V) := append m (hs _ hl)
  have o : w ∈ s ^ (3 : V) := append n (hs _ hd)
  have b : p ∈ s ^ (succ (3 : V)) := append o hx
  have p₀ : p ‘ (0 : V) = k := Huge.value_eq b (by simp [p,w,v,u])
  have p₁ : p ‘ (1 : V) = l := Huge.value_eq b (by simp [p,w,v])
  have p₂ : p ‘ (2 : V) = d := Huge.value_eq b (by simp [p,w])
  have p₃ : p ‘ (3 : V) = X := Huge.value_eq b (by simp [p])
  refine ⟨p,ω_succ_closed (ω_succ_closed (ω_succ_closed zero_mem_ω)),
    IsFunction.of_mem b,by rw [domain_eq_of_mem_function b],p₀,?_,by rwa [p₃]⟩
  intro j hj
  change j ∈ succ (2 : V) at hj
  rcases mem_succ_iff.mp hj with rfl | h
  · change p ‘ (2 : V) ∈ r ∧ p ‘ (3 : V) = a ‘ (p ‘ (2 : V))
    rw [p₂,p₃,g]
    exact ⟨hd,rfl⟩
  rcases (mem_two_iff _).mp h with rfl | rfl
  · change p ‘ (0 : V) ∈ r ∧ p ‘ (1 : V) = a ‘ (p ‘ (0 : V))
    rw [p₀,p₁,e]
    exact ⟨hk,rfl⟩
  change p ‘ (1 : V) ∈ r ∧ p ‘ (2 : V) = a ‘ (p ‘ (1 : V))
  rw [p₁,p₂,f]
  exact ⟨hl,rfl⟩

namespace Huge.Witness
variable (H : Witness k l d U)

abbrev oldEnd := H.J' l
abbrev oldWidth := succ H.oldEnd
abbrev newWidth := succ (H.J' d)
abbrev gap : ↥H.Target :=
  ⟨k,H.ultra.transitive H.well (H.J' k).property (by
    change k ∈ H.J k
    rw [H.image_first]
    exact H.step₁)⟩

theorem val_old : H.oldWidth.val = succ d := (H.val_succ H.oldEnd).trans (congrArg succ H.image_middle)

theorem old_ordinal : IsOrdinal H.oldWidth := by
  have od : IsOrdinal H.oldEnd := (H.elem.ordinal_iff _).mp H.middle.1
  exact IsOrdinal.succ

theorem new_ordinal : IsOrdinal H.newWidth := by
  have ox : IsOrdinal (H.J' d) := (H.elem.ordinal_iff _).mp H.last.1
  exact IsOrdinal.succ

theorem before : H.oldEnd ∈ H.J' d := by
  change H.J l ∈ H.J d
  rw [H.image_middle]
  exact H.critical_sequence.2.2.2

theorem old_sub : H.oldWidth ⊆ H.newWidth := by
  have ox : IsOrdinal (H.J' d) := (H.elem.ordinal_iff _).mp H.last.1
  exact H.new_ordinal.transitive _ (next_mem H.before)

theorem gap_mem : H.gap ∈ H.oldWidth := by
  change k ∈ H.oldWidth.val
  rw [H.val_old]
  exact mem_subset_refl _ _ (H.middle_sub _ H.step₁)

theorem enum_graph :
    ∃ a : ↥H.Target, MaskEnum a H.oldWidth (range a) ∧
      ∀ i ∈ H.oldWidth, a ‘ i = H.J' i.val := by
  have enum : Bij (identity d) d H.oldEnd.val := by
    change Bij (identity d) d (H.J l)
    rw [H.image_middle]
    exact (MaskEnum.initial d).bij
  obtain ⟨g,fn,dom,v⟩ := H.target_graph enum
  obtain ⟨fn',dom',last,prev⟩ := append_values fn dom (H.J' d)
  let a := insert ⟨H.oldEnd,H.J' d⟩ₖ g
  have eq (i : ↥H.Target) (hi : i ∈ H.oldWidth) : a ‘ i = H.J' i.val := by
    rcases mem_succ_iff.mp hi with e | m
    · subst i
      exact last.trans (congrArg H.J' H.image_middle.symm)
    exact (prev i m).trans (v i m)
  have graph : a ∈ range a ^ H.oldWidth := by
    have h := isFunction_iff.mp fn'
    rw [dom'] at h
    exact h
  refine ⟨a,⟨⟨graph,?_,rfl⟩,?_⟩,eq⟩
  · intro i j z u w
    have p := (eq i (mem_of_mem_functions graph u).1).symm.trans (value_eq graph u)
    have q := (eq j (mem_of_mem_functions graph w).1).symm.trans (value_eq graph w)
    exact Subtype.ext (H.elem.injective (p.trans q.symm))
  intro i hi j hj
  rw [eq _ hi,eq _ hj]
  exact H.elem.mem_iff i.val j.val

theorem seed_mask :
    ∃ A : ↥H.Target, MaskCross A H.oldWidth H.newWidth ∧ H.gap ∉ A ∧
      ∀ g : ↥H.Target,
        (∀ i ∈ succ H.oldWidth, rootAct H.newWidth (node A H.oldWidth g) i = H.J' i.val) ∧
        Runs H.newWidth (node A H.oldWidth g) H.gap (H.J' k) H.oldEnd (H.J' d) := by
  have o := H.old_ordinal
  have s := H.new_ordinal
  obtain ⟨a,e,v⟩ := H.enum_graph
  have sub : range a ⊆ H.newWidth := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := e.bij.onto hy
    rw [v _ hi]
    have m : i.val ∈ succ d := by rw [← H.val_old]; exact hi
    have p := (H.elem.mem_iff _ _).mp m
    rwa [H.elem.succ_map] at p
  have low : H.gap ⊆ range a := by
    intro i hi
    have m := o.transitive _ H.gap_mem _ hi
    have eq : a ‘ i = i := (v i m).trans (Subtype.ext (H.fixed _ hi))
    exact eq ▸ e.bij.into m
  have miss : H.gap ∉ range a := by
    intro bad
    obtain ⟨i,hi,eq⟩ := e.bij.onto bad
    have ik := (H.elem.mem_iff i.val k).mpr (by
      rw [← v _ hi,eq]
      change k ∈ H.J k
      rw [H.image_first]
      exact H.step₁)
    have b : H.J i.val = k := congrArg Subtype.val ((v _ hi).symm.trans eq)
    rw [H.fixed _ ik] at b
    exact (ne_of_mem ik) b
  have kl : a ‘ H.gap = H.J' k := v _ H.gap_mem
  have hl : H.J' k ∈ H.oldWidth := by
    change H.J k ∈ H.oldWidth.val
    rw [H.val_old,H.image_first]
    exact mem_subset_refl _ _ H.step₂
  have hd : H.oldEnd ∈ H.oldWidth := mem_succ_self _
  have ld : a ‘ (H.J' k) = H.oldEnd := (v _ hl).trans (congrArg H.J' H.image_first)
  have dx : a ‘ H.oldEnd = H.J' d := (v _ hd).trans (congrArg H.J' H.image_middle)
  have out : H.J' d ∉ H.oldWidth := by
    have ox : IsOrdinal (H.J' d) := (H.elem.ordinal_iff _).mp H.last.1
    intro m
    rcases mem_succ_iff.mp m with p | p
    · exact ne_of_mem H.before p.symm
    exact mem_irrefl _ (ox.transitive _ H.before _ p)
  have ks := H.old_sub _ H.gap_mem
  have xs : H.J' d ∈ H.newWidth := mem_succ_self _
  obtain ⟨w,flight⟩ := flight_three H.gap_mem hl hd H.old_sub xs out kl ld dx
  refine ⟨range a,⟨o,sub,a,H.gap,e,ks,low,miss,3,w,flight⟩,miss,?_⟩
  intro g
  let x := node (range a) H.oldWidth g
  have ne : x ≠ ∅ := node_ne _ _ _
  have ox : IsOrdinal (len x) := by simp only [x,len_node]; exact o
  have en : MaskEnum a (len x) (mask x) := by simp only [x,len_node,mask_node]; exact e
  have eq (i : ↥H.Target) (hi : i ∈ H.oldWidth) : rootAct H.newWidth x i = a ‘ i := by
    rw [rootAct_at (show i ∈ len x by simpa only [x,len_node] using hi),enumGraph_eq en]
  constructor
  · intro i hi
    rcases mem_succ_iff.mp hi with p | m
    · subst i
      rw [rootAct_sat (by rw [len_node]; exact mem_irrefl _),H.val_old,H.elem.succ_map]
    exact (eq _ m).trans (v _ m)
  refine ⟨firstMove_eq ne ks (by simpa only [x,mask_node] using low)
    (by simpa only [x,mask_node] using miss),?_,?_,?_,ks,H.old_sub _ hl,H.old_sub _ hd,xs⟩
  · exact (act_proper ne).trans ((eq _ H.gap_mem).trans kl)
  · exact (act_proper ne).trans ((eq _ hl).trans ld)
  exact (act_proper ne).trans ((eq _ hd).trans dx)

end Huge.Witness
end Cardinals.Triples
end
