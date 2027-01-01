module

public import Cardinals.Triples.TreePadding
public import Cardinals.Triples.TreeInteraction

/-!
# Initial masks and the concrete forest

A canonical cut is the node with initial mask r and the identity graph
on the labels at r. Its children use raw padding. Its restrictions are
identity below or at r, and the same node strictly above r.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E s t I r x i : V}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

theorem interaction_stable : Stable (V := V) Interaction :=
  fun _ _ _ _ _ sub m a h => a.pad m sub h

def initial (E r : V) : V := node r r (identity (E ‘ r))

instance initial_def : ℒₛₑₜ-function₂[V] initial := by unfold initial; tree_def

@[simp] theorem initial_mask : mask (initial E r) = r := mask_node _ _ _
@[simp] theorem initial_len : len (initial E r) = r := len_node _ _ _
@[simp] theorem initial_rule : rule (initial E r) = identity (E ‘ r) := rule_node _ _ _
@[simp] theorem initial_dom : domain (rule (initial E r)) = E ‘ r := by
  rw [initial_rule,domain_eq_of_mem_function (identity_mem_function _)]

theorem initial_raw (E r : V) : Raw E (initial E r) := by
  refine ⟨?_,?_,?_⟩
  · rw [initial_mask,initial_len,initial_rule]; rfl
  · rw [initial_rule]; exact IsFunction.of_mem (identity_mem_function _)
  rw [initial_dom,initial_len]

theorem initial_child (hi : i ∈ E ‘ r) : child (initial E r) i = i := by
  rw [child,initial_rule,identity_at hi]

theorem initial_cross [IsOrdinal s] (rs : r ∈ s) :
    MaskCross (mask (initial E r)) (len (initial E r)) s := by
  rw [initial_mask,initial_len]
  exact MaskCross.initial rs

theorem initial_act [IsOrdinal r] (hi : i ∈ r) :
    act s (initial E r) i = i := by
  have o : IsOrdinal (len (initial E r)) := by rwa [initial_len]
  rw [act_proper (initial_raw E r).ne]
  exact rootAct_initial (by rw [initial_mask,initial_len]) (by rwa [initial_len])

namespace Forest
variable (a : Forest I E Interaction)
include a

theorem initial_hom (hs : s ∈ I) (rs : r ∈ s) : ChildHom E s (initial E r) := by
  intro b hb c hc
  rw [initial_dom] at hb hc
  obtain ⟨d,hd,p⟩ := a.product (a.earlier hs rs) hb hc
  have w := (a.pad_product interaction_stable hs rs hb hc p).2
  refine ⟨d,by rwa [initial_dom],w,?_⟩
  rwa [initial_child hb,initial_child hc,initial_child hd]

theorem initial_mem (hs : s ∈ I) (rs : r ∈ s) : initial E r ∈ E ‘ s := by
  refine Huge.set_induction (fun v => v ∈ I → r ∈ v → initial E r ∈ E ‘ v) (by tree_def) ?_ s hs rs
  intro v ih hv rv
  have ov := a.ord_at hv
  have hr := a.earlier hv rv
  have or' := a.ord_at hr
  have m := initial_cross (E := E) rv
  have raw := initial_raw E r
  have act_id : ∀ b ∈ domain (rule (initial E r)), child (initial E r) b = b :=
    fun _ hb => initial_child (by rwa [initial_dom] at hb)
  have valid : Interaction v (initial E r) := by
    apply Interaction.initial m (by rw [initial_mask,initial_len]) act_id
    intro b hb
    rw [initial_len]
    rw [initial_dom] at hb
    exact or_iff_not_imp_left.mpr (fun n => (a.law hr hb n).1)
  refine (a.stage v hv _).mpr (.inr ⟨raw,m.2.1,m.lt,
    ⟨m,valid,initial_child (a.empty hr),fun _ => act_id,?_,a.initial_hom hv rv⟩,?_⟩)
  · intro t tv
    have ht := a.earlier hv tv
    have ot := a.ord_at ht
    by_cases low : t ⊆ r
    · refine ⟨∅,a.empty ht,Cut.full raw.root (by rw [initial_mask,inter_eq_right_of_subset low]),?_⟩
      intro b hb
      rw [initial_dom] at hb
      obtain ⟨i,_,c⟩ := a.cut hr low hb
      exact .inl ⟨rfl,i,c,by rwa [initial_child hb]⟩
    have rt := IsOrdinal.mem_iff_subset_and_not_subset.mpr
      ⟨(IsOrdinal.subset_or_supset r t).resolve_right low,low⟩
    have ok := ih t tv ht rt
    exact ⟨_,ok,a.same_prefix ht (subset_refl t) ok raw.ne⟩
  intro b hb
  rw [initial_len] at hb
  rw [initial_child hb]
  exact a.pad interaction_stable hv rv _ hb

end Forest
end Cardinals.Triples.Trees
end

