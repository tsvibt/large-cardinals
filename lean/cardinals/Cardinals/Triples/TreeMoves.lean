module

public import Cardinals.Triples.TreeAgreement
public import Cardinals.Triples.TreeFamily
public import Cardinals.Triples.InternalExtraction

/-!
# The extraction laws for canonical trees

Cutting one step above the first move uses the initial segment label.
At the last possible step this means the identity. Both choices work
also in a model with externally ill-founded ordinals.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Classical

namespace Cardinals.Triples.Trees
open Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E s I x y z m c : V}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

def trim (E s z : V) : V :=
  if succ (firstMove s z) ∈ s then initial E (succ (firstMove s z)) else ∅

theorem trim_graph (E s : V) : ∃ c : V, ∀ z ∈ E ‘ s, c ‘ z = trim E s z := by
  let R (z y : V) := (succ (firstMove s z) ∈ s ∧ y = initial E (succ (firstMove s z))) ∨
    (succ (firstMove s z) ∉ s ∧ y = ∅)
  have iff (z y : V) : R z y ↔ y = trim E s z := eq_ite_iff.symm
  obtain ⟨_,f,_,h⟩ := Huge.internal_choice (E ‘ s) R (by unfold R; tree_def)
  exact ⟨f,fun z hz => (iff _ _).mp (h z hz ⟨_,(iff _ _).mpr rfl⟩)⟩

namespace Forest
variable (a : Forest I E Interaction)
include a

theorem trimmed (hs : s ∈ I) (hz : z ∈ E ‘ s) (op : Operation E (E ‘ s) m)
    (ht : firstMove s z ∈ s) :
    trim E s z ∈ E ‘ s ∧ ∀ y ∈ E ‘ s,
      (firstMove s y ⊆ firstMove s z →
        firstMove s (mul m (trim E s z) y) = firstMove s y) ∧
      (firstMove s z ∈ firstMove s y → mul m (trim E s z) y = ∅) := by
  have os := a.ord_at hs
  have oz := (a.shape hs hz).first_ord
  let r := succ (firstMove s z)
  have or' : IsOrdinal r := IsOrdinal.succ
  have sub : r ⊆ s := fun i hi =>
    (mem_succ_iff.mp hi).elim (fun e => e.symm ▸ ht) (os.transitive _ ht i)
  unfold trim
  by_cases rs : r ∈ s
  · rw [ite_eq_left rs]
    have mem := a.initial_mem hs rs
    refine ⟨mem,?_⟩
    intro y hy
    have oy := (a.shape hs hy).first_ord
    have eq := a.first_product hs mem hy (op.2 _ mem _ hy)
    constructor
    · intro h
      rw [eq]
      exact initial_act (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp h))
    intro h
    apply (a.shape hs (op.maps mem hy)).first_top.mp
    have out : firstMove s y ∉ r := fun bad =>
      mem_irrefl _ ((IsOrdinal.subset_iff.mpr (mem_succ_iff.mp bad)) _ h)
    rw [eq,act_proper (initial_raw E r).ne,rootAct_sat (by rwa [initial_len])]
  rw [ite_eq_right rs]
  refine ⟨a.empty hs,?_⟩
  intro y hy
  rw [op.unit (a.empty hs) hy]
  refine ⟨fun _ => rfl,fun h => (a.shape hs hy).first_top.mp ?_⟩
  have eq := (IsOrdinal.subset_iff.mp sub).resolve_right rs
  apply subset_antisymm (a.shape hs hy).first_le
  intro i hi
  rw [← eq] at hi
  have oy := (a.shape hs hy).first_ord
  exact (mem_succ_iff.mp hi).elim (fun e => e.symm ▸ h) (oy.transitive _ h i)

theorem moves (hs : s ∈ I) (op : Operation E (E ‘ s) m) :
    ∃ c, ∃ b : Moves (E ‘ s) ∅ m c, ∀ x ∈ E ‘ s, (b.d x).val = firstMove s x := by
  have os := a.ord_at hs
  let d (x : V) : SetTheory.Ordinal V :=
    if h : IsOrdinal (firstMove s x) then ⟨_,h⟩ else ⊥
  have val (x : V) (hx : x ∈ E ‘ s) : (d x).val = firstMove s x := by
    simp [d,(a.shape hs hx).first_ord]
  have unit := a.empty hs
  have ve : (d ∅).val = s := (val _ unit).trans (firstMove_unit s)
  have fp {x y : V} (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) :
      (d (mul m x y)).val = act s x (firstMove s y) :=
    (val _ (op.maps hx hy)).trans (a.first_product hs hx hy (op.2 _ hx _ hy))
  obtain ⟨c,hc⟩ := trim_graph E s
  refine ⟨c,⟨d,op.closed unit,fun _ hx => op.unit unit hx,
    fun _ hx => (op.2 _ hx _ unit).unique (a.zero hs hx),?_,?_,?_,?_,?_,?_,?_⟩,val⟩
  · intro x hx y hy z hz
    exact (a.ld hs hx hy hz (op.2 _ hx _ hy) (op.2 _ hx _ hz)
      (op.2 _ hy _ hz) (op.2 _ hx _ (op.maps hy hz))).unique
        (op.2 _ (op.maps hx hy) _ (op.maps hx hz))
  · intro x hx
    rw [SetTheory.Ordinal.le_def,val x hx,ve]
    exact (a.shape hs hx).first_le
  · intro x hx eq
    apply (a.shape hs hx).first_top.mp
    rw [← val _ hx,eq,ve]
  · intro x hx y hy z hz h
    rw [SetTheory.Ordinal.le_def,val _ hy,val _ hz] at h
    rw [SetTheory.Ordinal.le_def,fp hx hy,fp hx hz]
    exact (a.shape hs hx).act_mono (a.shape hs hy).first_mem (a.shape hs hz).first_mem h
  · intro x hx y hy h
    rw [SetTheory.Ordinal.lt_def,val _ hy,val _ hx] at h
    apply SetTheory.Ordinal.ext
    rw [fp hx hy,val _ hy]
    exact (a.shape hs hx).act_fix h
  · intro x hx y hy h l
    rw [SetTheory.Ordinal.le_def,val _ hx,val _ hy] at h
    rw [SetTheory.Ordinal.lt_def,val _ hy,ve] at l
    rw [SetTheory.Ordinal.lt_def,val _ hy,fp hx hy]
    exact (a.shape hs hx).act_raise l h
  · intro z hz h
    rw [SetTheory.Ordinal.lt_def,val _ hz,ve] at h
    obtain ⟨mem,eq⟩ := a.trimmed hs hz op h
    rw [hc _ hz]
    refine ⟨mem,?_⟩
    intro y hy
    rw [SetTheory.Ordinal.le_def,SetTheory.Ordinal.lt_def,val _ hy,val _ hz]
    refine ⟨fun h => SetTheory.Ordinal.ext ?_,(eq y hy).2⟩
    rw [val _ (op.maps mem hy),val _ hy]
    exact (eq _ hy).1 h

theorem tracks {i j k l : V} (hs : s ∈ I) (op : Operation E (E ‘ s) m)
    (b : Moves (E ‘ s) ∅ m c) (val : ∀ x ∈ E ‘ s, (b.d x).val = firstMove s x)
    (hx : x ∈ E ‘ s) (r : Runs s x i j k l) : b.Tracks x i j k l := by
  obtain ⟨h₀,h₁,h₂,h₃,_,_,_,hl⟩ := r
  have step (n : ℕ) : firstMove s (orbit m x (n+1)) = act s x (firstMove s (orbit m x n)) := by
    have mem := b.iter_mem hx hx n
    unfold orbit
    rw [Function.iterate_succ_apply']
    exact a.first_product hs hx mem (op.2 _ hx _ mem)
  have p : firstMove s (orbit m x 1) = j := (step 0).trans ((congrArg (act s x) h₀).trans h₁)
  have q : firstMove s (orbit m x 2) = k := (step 1).trans ((congrArg (act s x) p).trans h₂)
  have t : firstMove s (orbit m x 3) = l := (step 2).trans ((congrArg (act s x) q).trans h₃)
  have w := (val _ (b.iter_mem hx hx 3)).trans t
  refine ⟨hx,?_,(val _ hx).trans h₀,(val _ (b.iter_mem hx hx 1)).trans p,
    (val _ (b.iter_mem hx hx 2)).trans q,w⟩
  rw [SetTheory.Ordinal.lt_def,show (b.d (orbit m x 3)).val = l from w,
    val _ (a.empty hs),firstMove_unit]
  exact hl

end Forest
end Cardinals.Triples.Trees
end
