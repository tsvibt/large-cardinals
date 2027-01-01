module

public import Cardinals.Triples.ConstructProgram

/-! Closure of the class of outputs, in the middle model of ZF. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open OrdinalRun Catalogue
set_option maxHeartbeats 3600000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {a b c d f x y z : V} {ops : List Operation}

abbrev Member (ops : List Operation) (x : V) := Listed (program ops) x

theorem union_succ (h : IsOrdinal d) : ⋃ˢ (succ d) = d := by
  apply mem_ext_iff.mpr
  intro i
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨j,hj,ij⟩
    rcases mem_succ_iff.mp hj with rfl | jd
    · exact ij
    exact h.transitive _ jd _ ij
  exact fun hi => ⟨d,by simp,hi⟩

theorem nonzero (d : V) : succ d ≠ ∅ := by
  intro h
  have : d ∈ succ d := by simp
  rw [h] at this
  simp at this

/-- Tags are arbitrary ordinals, but each fixed operation has a finite tag. -/
theorem tag {op : Operation} (h : op ∈ ops) :
    ∃ d : V, IsOrdinal d ∧ ∀ g b c x : V, (V ⊧/![g ‘ b,g ‘ c,x] op.form) →
      (V ⊧/![g,b,c,d,x] (dispatch ops)) := by
  induction ops with
  | nil => simp at h
  | cons u ops ih =>
    rcases List.mem_cons.mp h with rfl | e
    · exact ⟨∅,inferInstance,fun _ _ _ _ e => (dispatch_cons ..).mpr (.inl ⟨rfl,e⟩)⟩
    obtain ⟨d,o,t⟩ := ih e
    refine ⟨succ d,inferInstance,fun g b c x h => (dispatch_cons ..).mpr (.inr ⟨nonzero d,?_⟩)⟩
    rw [union_succ o]
    exact t g b c x h

theorem ordinal (ops : List Operation) (o : IsOrdinal a) : Member ops a := by
  obtain ⟨f,h,len⟩ := exists_run (functional (deterministic ops)) (total _)
    (show IsOrdinal (succ a) by infer_instance)
  have ha : a ∈ lh f := by rw [len]; simp
  have e : ∅ ∈ lh f := by
    rw [len,mem_succ_iff]
    exact IsOrdinal.subset_iff.mp (empty_subset a)
  exact closed (deterministic ops) h ha ha e ((program_iff ..).mpr (.inl ⟨rfl,rfl⟩))

theorem operate {op : Operation} (useOp : op ∈ ops) (hx : Member ops x) (hy : Member ops y)
    (out : V ⊧/![x,y,z] op.form) : Member ops z := by
  obtain ⟨d,o,t⟩ := tag (V := V) useOp
  obtain ⟨f,hf,hd,⟨b,hb,rfl⟩,c,hc,rfl⟩ := inputs (deterministic ops) hx hy
    (show IsOrdinal (succ (succ d)) by infer_instance)
  apply closed (deterministic ops) hf hb hc hd
  rw [program_iff,union_succ (show IsOrdinal (succ d) by infer_instance),union_succ o]
  exact .inr ⟨nonzero _,.inr ⟨nonzero _,t _ _ _ _ out⟩⟩

theorem graph_tag (ops : List Operation) :
    ∃ d : V, IsOrdinal d ∧ ∀ g b c : V, V ⊧/![g,b,c,d,g] (dispatch ops) := by
  induction ops with
  | nil => exact ⟨∅,inferInstance,fun _ _ _ => (dispatch_nil ..).mpr rfl⟩
  | cons u ops ih =>
    obtain ⟨d,o,t⟩ := ih
    refine ⟨succ d,inferInstance,fun g b c => (dispatch_cons ..).mpr (.inr ⟨nonzero d,?_⟩)⟩
    rw [union_succ o]
    exact t g b c

/-- One listed history contains every listed member of B, and its range
is itself listed. No condition on B is required. -/
theorem cover (ops : List Operation) (B : V) :
    ∃ f : V, Run (step (program ops)) f ∧ Member ops f ∧ Member ops (range f) ∧
      ∀ x ∈ B, Member ops x → x ∈ range f := by
  obtain ⟨d,o,t⟩ := graph_tag (V := V) ops
  have os : IsOrdinal (succ d) := inferInstance
  obtain ⟨g,hg,len⟩ := exists_run (functional (deterministic ops)) (total _)
    (show IsOrdinal (succ (succ d)) by infer_instance)
  obtain ⟨f,hf,fg,cov⟩ := extend_cover (deterministic ops) hg B
  rw [len] at fg
  refine ⟨f,hf,?_,?_,cov⟩
  · apply closed (deterministic ops) hf fg fg fg
    rw [program_iff,union_succ os,union_succ o]
    exact .inr ⟨nonzero _,.inr ⟨nonzero _,t _ _ _⟩⟩
  have sub : ∅ ⊆ d := empty_subset _
  have e : ∅ ∈ succ d := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp sub)
  have e' : succ (∅ : V) ⊆ succ d := by
    intro i hi
    rcases mem_succ_iff.mp hi with rfl | ne
    · exact e
    simp at ne
  have h1 := (isOrdinal_lh f).transitive _ fg _ (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp e'))
  apply closed (deterministic ops) hf fg fg h1
  rw [program_iff,union_succ (show IsOrdinal (∅ : V) by infer_instance)]
  exact .inr ⟨nonzero _,.inl ⟨rfl,rfl⟩⟩

end Cardinals.Triples.Construct
end
