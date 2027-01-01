module

public import Cardinals.Triples.GuardPair

/-!
# Simultaneous numerical reserve

Suppose advancing the current column preserves the retained tests.
An internal induction buys a margin k over every live numerical value
at once, with no enumeration of those values and no change to the array.
Here k and the retained condition may both be nonstandard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Guard
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def Gain (T : Trials M) (n g h l k : M) : Prop :=
  ∀ w, Ground.Room n h (l+k) w → T.fits g w → paired (core w) →
    ∃ v, Ground.Room n h l v ∧ T.fits g v ∧
      (∀ i, value v i = value w i) ∧ ∀ i, both (core w) i → both (core v) (i+k)

theorem gain_def (T : Trials M) (n g h l : M) : ℒₒᵣ-predicate (Gain T n g h l) := by
  have := Ground.room_def n
  have := core_def (M := M)
  have := paired_def (M := M)
  have := value_def (M := M)
  have := both_def (M := M)
  unfold Gain
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Ground.Room n)
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := T.fits) <;> infer_instance
  apply Definable.imp
  · apply DefinablePred.comp (P := paired)
    apply DefinableFunction₁.comp (F := core); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := Ground.Room n) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := T.fits) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply DefinableRel.comp (P := Eq) <;>
      apply DefinableFunction₂.comp (F := value) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := both)
    · apply DefinableFunction₁.comp (F := core); infer_instance
    infer_instance
  apply DefinableRel.comp (P := both)
  · apply DefinableFunction₁.comp (F := core); infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance

theorem gain (T : Trials M) (n g h l : M)
    (tr : ∀ {w v}, Advance w v → T.fits g w → T.fits g v) :
    ∀ k, Gain T n g h l k := by
  refine Descent.induction (gain_def T n g h l) ?_ ?_
  · intro w room old _
    rw [add_zero] at room
    exact ⟨w,room,old,fun _ => rfl,fun i hi => by rwa [add_zero]⟩
  intro k ih w room old p
  rw [← add_assoc] at room
  obtain ⟨v,rv,m⟩ := advance room (paired_zero room p)
  obtain ⟨z,rz,ok,eq,avail⟩ := ih v rv (tr m old) (m.paired_keep p)
  refine ⟨z,rz,ok,fun i => (eq i).trans (m.values i),fun i hi => ?_⟩
  rw [← add_assoc,add_right_comm]
  exact avail (i+1) (m.both_next hi)

variable {n g i : M} {b : Backend n}

/-- A fixed amount of extra room at every declared name in an
open condition. One declaration suffices to locate the pair. -/
theorem reserve (e : b.live = both)
    (rest : ∀ {w v}, Advance w v → ∀ p, b.rest w p → b.rest v p)
    (op : b.trials.Open g) (mem : ⟪b.tags.decl,i⟫ ∈ g) (h l k : M) :
    ∃ v, Ground.Room n h l v ∧ b.trials.fits g v ∧
      ∀ j, ⟪b.tags.decl,j⟫ ∈ g → both (core v) (value v j + k) := by
  obtain ⟨w,room,ok⟩ := op h (l+k)
  have declared (j : M) (hj : ⟪b.tags.decl,j⟫ ∈ g) : both (core w) (value w j) := by
    have sat : b.dispatch w ⟪b.tags.decl,j⟫ := ok _ hj
    simpa only [Backend.dispatch,pi₁_pair,ite_true,declare,pi₂_pair,e] using sat
  have tr {x y : M} (a : Advance x y) (fit : b.trials.fits g x) : b.trials.fits g y := by
    intro p hp
    exact a.dispatch (b := b) (by rw [e]; exact fun _ hi => a.both_keep hi)
      (rest a) p (fit _ hp)
  obtain ⟨v,cap,fit,eq,all⟩ := gain b.trials n g h l tr k w room ok (declared i mem).1
  refine ⟨v,cap,fit,fun j hj => ?_⟩
  rw [eq]
  exact all _ (declared _ hj)

end Cardinals.Triples.Selection.Bounded.Store.Guard
end
