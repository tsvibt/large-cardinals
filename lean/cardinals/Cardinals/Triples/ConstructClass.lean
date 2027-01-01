module

public import Cardinals.Triples.ConstructClosure
public import Cardinals.Triples.ConstructHeredityBasic
public import Cardinals.Triples.ConstructPermuteHeredity

/-! The class of outputs is transitive when the operations preserve
hereditary membership. All classes here are in a first-order ZF model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open OrdinalRun Catalogue

set_option maxHeartbeats 3200000
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Preserves (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (op : Operation) :=
  ∀ {C : V → Prop}, (ℒₛₑₜ-predicate C) → (∀ a b, C a → C b → C (doubleton a b)) →
    ∀ {x y z : V}, Hered C x → Hered C y → C z → (V ⊧/![x,y,z] op.form) → Hered C z

structure ClosedList (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ops : List Operation) : Prop where
  basic : ∀ o ∈ basicOps, o ∈ ops
  perm : ∀ o ∈ permOps, o ∈ ops
  preserve : ∀ o ∈ ops, Preserves V o

def World (C : V → Prop) := {x // C x}

instance worldMem (C : V → Prop) : SetStructure (World C) where
  mem x y := y.val ∈ x.val

variable {ops : List Operation} (h : ClosedList V ops) {x y z : V}

theorem dispatch_cases (ops : List Operation) (g b c d x : V)
    (p : V ⊧/![g,b,c,d,x] (dispatch ops)) :
    x = g ∨ ∃ op ∈ ops, V ⊧/![g ‘ b,g ‘ c,x] op.form := by
  induction ops generalizing d with
  | nil => exact .inl ((dispatch_nil ..).mp p)
  | cons op ops ih =>
    rcases (dispatch_cons ..).mp p with ⟨_,t⟩ | ⟨_,t⟩
    · exact .inr ⟨_,List.mem_cons_self,t⟩
    rcases ih _ t with r | ⟨u,hu,yes⟩
    · exact .inl r
    exact .inr ⟨_,List.mem_cons_of_mem op hu,yes⟩

include h

theorem two (x y : V) (hx : Member ops x) (hy : Member ops y) :
    Member ops (doubleton x y) := by
  exact operate (h.basic _ doubletonOp_mem) hx hy ((doubletonOp_iff ..).mpr rfl)

theorem history_hered {f : V} (hf : Run (step (program ops)) f)
    (values : ∀ a ∈ lh f, Hered (Member ops) (f ‘ a)) (hz : Member ops z)
    (next : Next (program ops) f z) : Hered (Member ops) z := by
  have defC : ℒₛₑₜ-predicate[V] (Member ops) := listed_def _
  rcases next with ⟨a,b,c,d,⟨ha,hb,hc,_,out,_⟩,_⟩ | ⟨_,rfl⟩
  · have hs := seq_before hf.1 ha
    have vals (j) (hj : j ∈ lh (f ↾ a)) : Hered (Member ops) ((f ↾ a) ‘ j) := by
      rw [lh_before hf.1 ha] at hj
      have hj' := (isOrdinal_lh f).transitive _ ha j hj
      rw [value_of_mem hs (kpair_mem_restrict_iff.mpr ⟨value_mem hf.1 hj',hj⟩)]
      exact values _ hj'
    rcases (program_iff ..).mp out with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,p⟩⟩
    · have := Seq.isOrdinal_of_mem_lh ha
      exact Hered.ordinal (fun _ => ordinal ops) (IsOrdinal.of_mem hb)
    · exact Hered.range defC hs hz vals
    rcases dispatch_cases _ _ _ _ _ _ p with rfl | ⟨op,mem,e⟩
    · exact Hered.seq defC (fun _ => ordinal ops) (two h) hs hz vals
    rw [lh_before hf.1 ha] at vals
    exact h.preserve _ mem defC (two h) (vals _ hb) (vals _ hc) hz e
  exact Hered.range defC hf.1 hz values

theorem hereditary (hx : Member ops x) : Hered (Member ops) x := by
  obtain ⟨i,f,hf,hi,rfl⟩ := hx
  have defC : ℒₛₑₜ-predicate[V] (Member ops) := listed_def _
  have defH := Hered.definable defC
  obtain ⟨B,e⟩ := separation_exists (lh f)
    (fun a => ¬Hered (Member ops) (f ‘ a)) (by definability)
  by_contra bad
  have : IsNonempty B := ⟨i,(e i).mpr ⟨hi,bad⟩⟩
  obtain ⟨a,ha,minimal⟩ := foundation B
  obtain ⟨af,no⟩ := (e a).mp ha
  apply no
  refine history_hered h (hf.before af) ?_ ⟨a,f,hf,af,rfl⟩ ((step_iff ..).mp (hf.2 _ af))
  intro j hj
  rw [lh_before hf.1 af] at hj
  have jf := (isOrdinal_lh f).transitive _ af _ hj
  rw [value_of_mem (seq_before hf.1 af) (kpair_mem_restrict_iff.mpr ⟨value_mem hf.1 jf,hj⟩)]
  exact Classical.byContradiction fun fail => minimal _ ((e j).mpr ⟨jf,fail⟩) hj

theorem down (hx : Member ops x) (hy : y ∈ x) : Member ops y :=
  ((hereditary h hx).mem hy).self

end Cardinals.Triples.Construct
end
