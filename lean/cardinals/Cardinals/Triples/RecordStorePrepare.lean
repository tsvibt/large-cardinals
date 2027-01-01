module

public import Cardinals.Triples.RecordStore
public import Cardinals.Triples.SelectionRecords

/-!
# Preparing a fresh record

A declaration locates the distinguished pair. Advancing the trial
and writing above the condition retain all the selected tests. The
verification of the new package only uses the original requirements,
the edges and the fresh write.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.RecordStore
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M} {a : Numeric.Extension n}
  {h l w v g i need j pkg : M}

theorem advance_fits (st : Rise.Stable a) (step : Guard.Advance w v)
    (fit : a.backend.trials.fits g w) : a.backend.trials.fits g v := by
  intro p hp
  exact step.dispatch (b := a.backend) (by
    change ∀ i, a.live (core w) i → a.live (core v) i
    rw [st.live]
    exact fun _ hi => step.both_keep hi)
    (fun q => a.keep (fun i => (step.values i).symm) (st.move step q)) p (fit p hp)

theorem advance (st : Rise.Stable a) (mem : ⟪a.tags.decl,i⟫ ∈ g)
    (hr : Ground.Room n h (l+1) w) (fit : a.backend.trials.fits g w) :
    Guard.paired (core w) ∧ ∃ v, Ground.Room n h l v ∧
      a.backend.trials.fits g v ∧ Guard.Advance w v := by
  have alive := (Rise.declaration a w i).mp (fit _ mem)
  rw [st.live] at alive
  obtain ⟨v,hv,step⟩ := Guard.advance hr alive.2
  exact ⟨alive.1,v,hv,advance_fits st step fit,step⟩

/-- The slot j is chosen independently of the trial. Its contents may
depend on both ends of the edge. -/
theorem prepares (st : Rise.Stable a) (loc : Local a.rest) (mem : ⟪a.tags.decl,i⟫ ∈ need)
    (inc : Extends need g) (late : g ≤ j) (k : M)
    (verify : ∀ w v, Ground.Room n k 1 w → Guard.paired (core w) → a.backend.trials.fits need w →
      Guard.Advance w v → ∃ y, ∀ z, Write v z j y → a.backend.trials.fits pkg z) :
    Prepares a.backend.trials g pkg := by
  refine ⟨k,1,?_⟩
  intro h l w hr fit
  obtain ⟨pair,v,hv,ok,step⟩ := advance st (inc _ mem) hr fit
  obtain ⟨y,check⟩ := verify w v (a.backend.trials.shrink le_add_self le_add_self hr)
    pair (fun p hp => fit _ (inc p hp)) step
  obtain ⟨z,hz,old,wr⟩ := preserve st.live loc hv ok late y
  exact ⟨z,a.backend.trials.shrink le_self_add le_rfl hz,old,check z wr⟩

/-- For two full past columns, spend the first edge on O → V
and a second edge on V → T before writing at T. -/
theorem prepares_two (st : Rise.Stable a) (loc : Local a.rest) (mem : ⟪a.tags.decl,i⟫ ∈ need)
    (inc : Extends need g) (late : g ≤ j) (k : M)
    (verify : ∀ w v t, Ground.Room n k (1+1) w → Guard.paired (core w) →
      a.backend.trials.fits need w → Guard.Advance w v → Guard.Advance v t →
      ∃ y, ∀ z, Write t z j y → a.backend.trials.fits pkg z) :
    Prepares a.backend.trials g pkg := by
  refine ⟨k,1+1,?_⟩
  intro h l w hr fit
  have small := a.backend.trials.shrink le_add_self le_add_self hr
  rw [← add_assoc] at hr
  obtain ⟨pair,v,hv,ok,step⟩ := advance st (inc _ mem) hr fit
  obtain ⟨_,t,ht,ok',step'⟩ := advance st (inc _ mem) hv ok
  obtain ⟨y,check⟩ := verify w v t small pair (fun p hp => fit _ (inc p hp)) step step'
  obtain ⟨z,hz,old,wr⟩ := preserve st.live loc ht ok' late y
  exact ⟨z,a.backend.trials.shrink le_self_add le_rfl hz,old,check z wr⟩

end Cardinals.Triples.Selection.Bounded.Store.RecordStore
end
