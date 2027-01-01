module
public import ReplaySteel.Sequence
public import ReplaySteel.Reals
public import SetModel.SetTheory.ModelsOfZFC
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! The ambient interpretation in Mathlib's universe of sets.
Only infinitude of the set of Woodin cardinals is required. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel
universe u

theorem full_ZFM : FullOmega ZFM.{u} := by
  intro P
  exact ⟨⟨ZFSet.sep (fun z => P ⟨z⟩) (omega : ZFM.{u}).set⟩,
    fun x => ZFM.mem_mk_sep (P := fun z => P ⟨z⟩) (a := (omega : ZFM.{u}).set) (x := x)⟩

/-- Bound countably many distinct Woodins by an ordinal. At a minimal such
bound, every proper initial segment contains only finitely many Woodins. -/
theorem exists_limit (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ}) :
    ∃ l : ZFM.{u}, DerivedModel.IsLimWoodin l := by
  let f := Set.Infinite.natEmbedding _ h
  let g : ℕ → ZFM.{u} := fun i => (f i).val
  have hg (i : ℕ) : IsWoodin (g i) := (f i).property
  have one : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  let A : ZFM.{u} := ⟨ZFSet.range (fun i => (g i).set)⟩
  have ord : IsOrd (sUnion A) := by
    apply isOrd_sUnion
    intro δ hδ
    obtain ⟨i,he⟩ := ZFSet.mem_range.1 (show δ.set ∈ ZFSet.range (fun i => (g i).set) from hδ)
    have eq : g i = δ := ZFM.set_injective he
    exact eq ▸ (hg i).1.1.1.1
  let below := fun b : ZFM.{u} => {δ : ZFM.{u} | δ ∈ b ∧ IsWoodin δ}
  have bound : (below (succ (sUnion A))).Infinite := by
    apply Set.infinite_of_injective_forall_mem one
    intro i
    have hi : g i ∈ A := ZFSet.mem_range_self (f := fun j => (g j).set) i
    exact ⟨mem_succ.2 (((hg i).1.1.1.1.subset_iff ord).1
      (fun _ hx => mem_sUnion.2 ⟨g i,hi,hx⟩)),hg i⟩
  by_contra hn
  have descend (t : ZFSet.{u}) : IsOrd (ZFM.mk t) → (below ⟨t⟩).Finite := by
    induction t using ZFSet.inductionOn with
    | _ t ih =>
      intro ht
      by_contra many
      have cofinal (α : ZFM.{u}) (hα : α ∈ ZFM.mk t) :
          ∃ δ, δ ∈ ZFM.mk t ∧ α ∈ δ ∧ IsWoodin δ := by
        by_contra hnone
        have fin : (below α).Finite := ih α.set hα (ht.mem hα)
        apply many
        apply (fin.insert α).subset
        intro δ hd
        rcases (ht.mem hd.1).trichotomy (ht.mem hα) with hlt | he | hgt
        · exact Set.mem_insert_iff.mpr (.inr ⟨hlt,hd.2⟩)
        · exact Set.mem_insert_iff.mpr (.inl he)
        · exact (hnone ⟨δ,hd.1,hgt,hd.2⟩).elim
      obtain ⟨δ,hδ⟩ := Set.Infinite.nonempty (s := below ⟨t⟩) many
      refine hn ⟨⟨t⟩,⟨ht,⟨δ,hδ.1⟩,?_⟩,cofinal⟩
      intro α hα
      obtain ⟨β,hβ,hab,hb⟩ := cofinal α hα
      exact ht.trans (hb.1.1.1.2.2 α hab) hβ
  exact bound (descend (succ (sUnion A)).set ord.succ)

end ReplaySteel
