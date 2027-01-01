module

public import Cardinals.Triples.Rise

/-!
# Fresh record slots in a guarded trial

The last entry Y of the payload ⟪S,x,Y⟫ is a second array. A numerical
update or an advance leaves it fixed. A record write changes only Y and
preserves entries below its index, even for a nonstandard index.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.RecordStore
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def recValue (w i : M) := zget (π₂ (π₂ (Guard.payload w))) i

theorem recValue_def : ℒₒᵣ-function₂[M] recValue := by
  have := tail_def (M := M) 6
  have : ℒₒᵣ-function₂[M] zget := FFL.FirstOrder.Defined.to_definable ⟨zget_defined.df⟩
  unfold recValue Guard.payload
  definability

theorem recValue_pack (H L g e s B U S x Y A i : M) :
    recValue (Guard.pack H L g e s B U ⟪S,x,Y⟫ A) i = zget Y i := by
  simp only [recValue,Guard.payload,Guard.pack,tail,pi₁_pair,pi₂_pair]

theorem recValue_setTail (w A i : M) : recValue (setTail 7 w A) i = recValue w i := by
  simp only [recValue,Guard.payload,setTail,tail,pi₁_pair,pi₂_pair]

theorem recValue_core (w i : M) : recValue (core w) i = recValue w i :=
  recValue_setTail w 0 i

variable {w v n h l g j y : M}

theorem recValue_numerical (e : core w = core v) (i : M) : recValue v i = recValue w i := by
  rw [← recValue_core v,← e,recValue_core]

theorem recValue_advance (step : Guard.Advance w v) (i : M) : recValue v i = recValue w i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ := step
  simp only [recValue,Guard.payload,Guard.pack,tail,pi₁_pair,pi₂_pair]

/-- The two trials have the same table, marks, columns, row and numerical array.
Only the array of records can differ. -/
def Change (w v : M) : Prop :=
  ∃ H L t e s B U S x Y Y' A, Code.Valid false t e s ∧
    w = Guard.pack H L t e s B U ⟪S,x,Y⟫ A ∧
    v = Guard.pack H L t e s B U ⟪S,x,Y'⟫ A

namespace Change

theorem arrays (ch : Change w v) : tail 7 v = tail 7 w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := ch
  simp only [Guard.pack,tail,pi₂_pair]

theorem values (ch : Change w v) (i : M) : value v i = value w i := by
  rw [value,ch.arrays,value]

theorem current (ch : Change w v) : GroundCode.current v = GroundCode.current w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := ch
  simp only [GroundCode.current,Guard.pack,tail,pi₁_pair,pi₂_pair]

theorem paired (ch : Change w v) : Guard.paired (core v) ↔ Guard.paired (core w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [Guard.paired_iff d,Guard.paired_iff d]

theorem live (ch : Change w v) (i : M) : Guard.live (core v) i ↔ Guard.live (core w) i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [Guard.live_iff d,Guard.live_iff d]

theorem both (ch : Change w v) (i : M) : Guard.both (core v) i ↔ Guard.both (core w) i :=
  and_congr ch.paired (ch.live i)

end Change

structure Write (w v j y : M) : Prop where
  change : Change w v
  old : ∀ i < j, recValue v i = recValue w i
  fresh : recValue v j = y

/-- Reuse numerical update on an auxiliary trial with Y in the numerical
slot. Transfer the resulting array back to the record slot. -/
theorem write (hr : Ground.Room n h l w) (j y : M) :
    ∃ v, Ground.Room n h l v ∧ Write w v j y := by
  obtain ⟨H,L,t,e,s,B,b,hH,lL,d,rfl⟩ := hr
  obtain ⟨U,z,A,rfl⟩ : ∃ U z A, b = ⟪⟪U,z⟫,A⟫ :=
    ⟨π₁ (π₁ b),π₂ (π₁ b),π₂ b,by rw [pair_unpair,pair_unpair]⟩
  obtain ⟨S,x,Y,rfl⟩ : ∃ S x Y, z = ⟪S,x,Y⟫ :=
    ⟨π₁ z,π₁ (π₂ z),π₂ (π₂ z),by rw [pair_unpair,pair_unpair]⟩
  have aux : Ground.Room n h l (Guard.pack H L t e s B U ⟪S,x,Y⟫ Y) :=
    ⟨H,L,t,e,s,B,_,hH,lL,d,rfl⟩
  obtain ⟨b,_,_,old,new⟩ := update aux j y
  let Y' := tail 7 b
  refine ⟨Guard.pack H L t e s B U ⟪S,x,Y'⟫ A,⟨H,L,t,e,s,B,_,hH,lL,d,rfl⟩,
    ⟨H,L,t,e,s,B,U,S,x,Y,Y',A,d.1,rfl,rfl⟩,?_,?_⟩
  · intro i hi
    change recValue _ _ = recValue (Guard.pack H L t e s B U ⟪S,x,Y⟫ A) i
    rw [recValue_pack,recValue_pack]
    simpa only [value,Guard.pack,tail,pi₂_pair,Y'] using old i hi
  rw [recValue_pack]
  exact new

/-- A residual test may consult the record slots through its own code. -/
def Local (test : M → M → Prop) :=
  ∀ w v p, Change w v → (∀ i ≤ p, recValue v i = recValue w i) → test w p → test v p

variable {a : Numeric.Extension n}

theorem dispatch_local (live : a.live = Guard.both) (loc : Local a.rest) :
    Local a.backend.dispatch := by
  intro w v p ch old
  unfold Backend.dispatch
  split
  · change declare a.live w p → declare a.live v p
    rw [live,declare,declare,ch.values,ch.both]
    exact id
  split
  · simp only [read,lookup,ch.values,imp_self]
  split
  · simp only [read,lookup,ch.values,imp_self]
  exact a.keep (fun i => (ch.values i).symm) (loc w v p ch old)

theorem Write.fits (wr : Write w v j y) (live : a.live = Guard.both) (loc : Local a.rest)
    (fit : a.backend.trials.fits g w) (late : g ≤ j) : a.backend.trials.fits g v :=
  fun p hp => dispatch_local live loc w v p wr.change
    (fun i hi => wr.old i (hi.trans_lt ((lt_of_mem hp).trans_le late))) (fit p hp)

theorem preserve (live : a.live = Guard.both) (loc : Local a.rest)
    (hr : Ground.Room n h l w) (fit : a.backend.trials.fits g w) (late : g ≤ j) (y : M) :
    ∃ v, Ground.Room n h l v ∧ a.backend.trials.fits g v ∧ Write w v j y := by
  obtain ⟨v,hv,wr⟩ := write hr j y
  exact ⟨v,hv,wr.fits live loc fit late,wr⟩

end Cardinals.Triples.Selection.Bounded.Store.RecordStore
end
