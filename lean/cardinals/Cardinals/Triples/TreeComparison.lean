module

public import Cardinals.Triples.TreeAbsolute

/-!
# Reducing old-tree agreement to equality of families

The critical fixed points are needed only on individual source labels
at κ. The ν-sized enumeration is needed only at the top old width.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V}

namespace Huge.Witness
variable (H : Witness k l d U) {x i t : ↥H.Target}

theorem val_mask (r : x ≠ ∅ → Root x) :
    (maskAt t x).val = maskAt t.val x.val := by
  by_cases e : x = ∅
  · rw [e,maskAt_unit,H.val_empty,maskAt_unit]
  obtain ⟨raw,m,_⟩ := H.val_root (r e)
  rw [maskAt_proper e,maskAt_proper raw.ne,m]

theorem val_first [IsOrdinal t] (r : x ≠ ∅ → Root x) (sh : Shape t x) :
    (firstMove t x).val = firstMove t.val x.val := by
  by_cases e : x = ∅
  · rw [e,firstMove_unit,H.val_empty,firstMove_unit]
  have o := H.val_ordinal (a := t) inferInstance
  obtain ⟨raw,m,_⟩ := H.val_root (r e)
  obtain ⟨lt,sub,miss⟩ := firstMove_spec (sh.resolve_left e) e
  symm
  apply firstMove_eq raw.ne lt
  · rw [m]; exact H.val_subset sub
  rw [m]
  exact miss

theorem val_action (r : x ≠ ∅ → Root x) (sh : Shape t x) (i : ↥H.Target) :
    (act t x i).val = act t.val x.val i.val := by
  by_cases e : x = ∅
  · rw [e,act_unit,H.val_empty,act_unit]
  obtain ⟨raw,m,n,_⟩ := H.val_root (r e)
  have cr := sh.resolve_left e
  have o := H.val_ordinal cr.1
  have ol : IsOrdinal (len x.val) := by rwa [n]
  rw [act_proper e,act_proper raw.ne]
  by_cases hi : i ∈ len x
  · have f := enumGraph_spec cr
    have u := H.val_enum f
    rw [← m,← n] at u
    rw [rootAct_at hi,rootAct_at (show i.val ∈ len x.val by rw [n]; exact hi),
      enumGraph_eq u,H.val_apply f.bij.1 hi]
  rw [rootAct_sat hi,rootAct_sat (show i.val ∉ len x.val by rw [n]; exact hi)]

/-- Equality is at old widths, not at their images under J. -/
def SameFamilies (E : V) : Prop :=
  ∀ t ∈ succ H.oldWidth, ((H.J' E) ‘ t).val = E ‘ t.val

theorem agreement_of_families (f : Forest (succ (succ d)) E Interaction)
    (eq : H.SameFamilies E) (fixed : ∀ b ∈ E ‘ k, H.J b = b) : H.Agreement E := by
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have j := H.target_forest f
  have ho := j.within (mem_succ_self _) H.old_sub
  have rt (b : ↥H.Target) (hb : b ∈ H.oldFamily E) (ne : b ≠ ∅) :=
    (j.raw ho hb ne).root
  have cuts {b q i : ↥H.Target} (m : q ∈ succ H.oldWidth)
      (c : Cut (H.J' E) q b i) : Cut E q.val b.val i.val :=
    H.val_cut (fun z hz => eq z (os.transitive _ m _ hz)) c
  refine ⟨?_,?_,?_,?_,fun _ _ _ hq _ c => cuts hq c,?_,?_⟩
  · exact (eq _ (mem_succ_self H.oldWidth)).trans (congrArg (fun r => E ‘ r) H.val_old)
  · intro b hb
    rw [H.val_first (rt _ hb) (j.shape ho hb),H.val_old]
  · intro b hb i _
    rw [H.val_action (rt _ hb) (j.shape ho hb),H.val_old]
  · intro b hb i _
    have v := H.val_mask (t := H.oldWidth) (rt b hb)
    rw [H.val_old] at v
    rw [← v]
    rfl
  · intro b hb c hc z p
    rcases p with ⟨rfl,rfl⟩ | ⟨ne,i,u,rfl⟩
    · rw [H.val_empty]
      exact Product.unit
    have r := j.raw ho hb ne
    have l := j.len_mem ho hb ne
    have ol := IsOrdinal.of_mem l
    have m : i ∈ domain (rule b) := by
      rw [r.2.2]
      exact j.cut_mem ho (o.transitive _ l) hc u
    obtain ⟨root,_,n,_⟩ := H.val_root r.root
    refine .inr ⟨root.ne,i.val,?_,(H.val_child r.root m).symm⟩
    rw [n]
    exact cuts (mem_subset_refl _ _ l) u
  intro b hb
  have e := eq _ (mem_subset_refl _ _ H.gap_mem)
  have h : b.val ∈ E ‘ H.gap.val := by rw [← e]; exact hb
  exact Subtype.ext (fixed _ h)

end Huge.Witness

/-- No separate transfer or legality hypotheses on operations, trajectories
or prefixes remain. -/
theorem upper_of_tree_families
    (compare : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, ∀ H : Huge.Witness k l d U, ∀ E : V,
        Forest (succ (succ d)) E Interaction →
          H.SameFamilies E ∧ (∀ b ∈ E ‘ k, H.J b = b) ∧ ∃ e, Huge.Bij e d (E ‘ (succ d))) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply upper_of_tree_agreement
  intro V _ _ _ k l d U H E f
  obtain ⟨eq,fix,enum⟩ := compare V k l d U H E f
  exact ⟨H.agreement_of_families f eq fix,enum⟩

end Cardinals.Triples
end
