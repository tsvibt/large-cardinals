module

public import Cardinals.Triples.PhysicalCell
public import Cardinals.Triples.RecordStorePast

/-!
# Using the saved columns as an upper cell

A record slot ⟪r,O,V⟫ already contains the positive cell ⟪O,V⟫.
The past test verifies its placement at every sufficiently high trial.
When writing that slot, the boundary O₀ puts every old valid cell
strictly below it. No additional data need to be stored.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language GroundCode RecordStore

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {w v t z c r i j n l g : M}

theorem valid_change (ch : Change w v) (c : M) : valid v c ↔ valid w c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [valid_iff d,valid_iff d]

theorem below_change (ch : Change w v) (c d : M) : below v c d ↔ below w c d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,rfl,rfl⟩ := ch
  rw [below_iff a,below_iff a]

theorem placement_change (ch : Change w v) (c : M) :
    placement v c ↔ placement w c := by
  unfold placement
  rw [valid_change ch]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [eligible_iff d,eligible_iff d]

def saved (w j : M) := π₂ (recValue w j)

theorem saved_def : ℒₒᵣ-function₂[M] saved := by
  have := recValue_def (M := M)
  unfold saved
  definability

theorem saved_core (w j : M) : saved (core w) j = saved w j := by
  rw [saved,recValue_core,saved]

theorem saved_advance (step : Guard.Advance w v) (j : M) : saved v j = saved w j := by
  rw [saved,recValue_advance step,saved]

theorem saved_old {y : M} (wr : Write w v j y) (lt : i < j) : saved v i = saved w i := by
  rw [saved,wr.old i lt,saved]

theorem of_past (hr : Ground.Room n (5+1) l w) (past : Past w r j) :
    placement w (saved w j) := by
  obtain ⟨H,L,D,e,s,B,b,ht,_,d,rfl⟩ := hr
  obtain ⟨U,y,A,rfl⟩ : ∃ U y A, b = ⟪⟪U,y⟫,A⟫ :=
    ⟨π₁ (π₁ b),π₂ (π₁ b),π₂ b,by rw [pair_unpair,pair_unpair]⟩
  obtain ⟨O,V,eq,pre,first,second⟩ := (past_pack d.1).mp past
  change placement (Guard.pack H L D e s B U y A) (saved (Guard.pack H L D e s B U y A) j)
  rw [placement,valid_iff d.1,eligible_iff d.1]
  simp only [saved,eq,pi₁_pair,pi₂_pair]
  have high := lt_iff_succ_le.mpr ht
  exact ⟨⟨pre.gap,first.sep zero_le zero_le,first.target.truncate high.le,
    second.sep high.le zero_le⟩,high,second.at_pos (lt_add_one 5) ht⟩

/-- A single write simultaneously saves the past and provides an
eligible upper cell, even for names that appear in later requests. -/
theorem written (hr : Ground.Room n (5+1) l w) (pr : Guard.paired (core w))
    (first : Guard.Advance w v) (second : Guard.Advance v t)
    (wr : Write t z j ⟪r,current (core w),current (core v)⟫) :
    Past z r j ∧ placement z (saved z j) ∧
      ∀ c, valid w c → below z c (saved z j) := by
  refine ⟨past_of_write hr pr first second wr,?_⟩
  have cur (b : M) : current (core b) = current b := by
    simp only [current,core,setTail,tail,pi₁_pair,pi₂_pair]
  rw [saved,wr.fresh,pi₂_pair,cur,cur,placement_change wr.change]
  obtain ⟨ok,high⟩ := upper hr pr first second
  exact ⟨ok,fun c hc => (below_change wr.change _ _).mpr (high c hc)⟩

variable {a : Numeric.Extension n}

/-- At a fresh index, a record may require that any prescribed set
of earlier names be lower. Its package is checked in the final trial,
with the earlier requirements still in force. -/
theorem prepare (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (mem : ⟪a.tags.decl,i⟫ ∈ g) (late : g ≤ j) (r names pkg : M)
    (old : ∀ k ∈ names, k < j)
    (cells : ∀ w, Ground.Room n (5+1) (1+1) w → a.backend.trials.fits g w →
      ∀ k ∈ names, valid w (saved w k))
    (verify : ∀ z, a.backend.trials.fits g z → Past z r j → placement z (saved z j) →
      (∀ k ∈ names, below z (saved z k) (saved z j)) → a.backend.trials.fits pkg z) :
    Prepares a.backend.trials g pkg := by
  apply prepares_two st loc mem (Extends.refl g) late (5+1)
  intro w v t hr pr fit first second
  refine ⟨⟪r,current (core w),current (core v)⟫,?_⟩
  intro z wr
  obtain ⟨past,placed,up⟩ := written hr pr first second wr
  have kept := advance_fits st second (advance_fits st first fit)
  refine verify z (wr.fits st.live loc kept late) past placed ?_
  intro k hk
  rw [saved_old wr (old k hk),saved_advance second,saved_advance first]
  exact up _ (cells w hr fit k hk)

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
