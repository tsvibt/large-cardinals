module

public import Cardinals.Triples.InternalExtraction
public import Cardinals.Triples.WindowInduction

/-!
# From set-coded windows to the arithmetic table

Request n+3 points, use the n rows as the n marks, and discard the final
three points. This handles even the empty request without a case split.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Internal
open Omega WindowInduction

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
variable {A I E M e m c u G S k l d v w : V} {n : translation.Model V}

theorem addOne (i : translation.Model V) :
    (i+1).val = succ i.val := by
  exact (Omega.Internal.val_add i 1).trans
    (by rw [Omega.Internal.val_one,plus_one (nat i)])

def Through (a : Moves A e m c) (v : V) (p : V → V) (i : V) :=
  a.Tracks (p i) (v ‘ i) (v ‘ (succ i)) (v ‘ (succ (succ i))) (v ‘ (succ (succ (succ i))))

theorem Moves.list (a : Moves A e m c) (g : Hull A e m S G) (small : Small G)
    (s : ∀ x ∈ G, Short m e x) (p : V → V) (dp : ℒₛₑₜ-function₁ p)
    (mem : ∀ i ∈ n.val, p i ∈ G)
    (inc : ∀ i ∈ n.val, ∀ j ∈ n.val, i ∈ j → v ‘ i ∈ v ‘ j)
    (run : ∀ i ∈ n.val, Through a v p i) :
    ∃ b, Nonempty (Listed b n) := by
  let f : Code.Idx n → Member G := fun i => ⟨p i.val.val,mem _ i.property⟩
  have move (i : Code.Idx n) : (a.d (f i).val).val = v ‘ i.val.val :=
    (run _ i.property).2.2.1
  have rise (i j : Code.Idx n) (h : i < j) : a.d (f i).val < a.d (f j).val := by
    rw [SetTheory.Ordinal.lt_def,move,move]
    exact inc _ i.property _ j.property h
  refine number (m := m) small (a.table g s) (fun _ _ => rfl) f p dp (fun _ => rfl) ⟨?_,?_⟩ ?_
  · intro i
    apply a.lt g s
    obtain ⟨hi,ht,_⟩ := run _ i.property
    exact (a.extensive hi hi).trans_lt ((a.extensive hi (a.iter_mem hi hi 1)).trans_lt
      ((a.extensive hi (a.iter_mem hi hi 2)).trans_lt ht))
  · exact fun i j h => a.lt g s _ _ (rise i j h)
  intro i j t r ij jt tr
  obtain ⟨_,_,_,p₁,p₂,p₃⟩ := run _ i.property
  refine ⟨f i,⟨a.tie g s _ _ rfl,a.tie g s _ _ ?_,a.tie g s _ _ ?_⟩,a.tie g s _ _ ?_⟩
  · apply SetTheory.Ordinal.ext
    rw [move,ij,addOne]
    exact p₁
  · apply SetTheory.Ordinal.ext
    rw [move,jt,addOne,ij,addOne]
    exact p₂
  · apply SetTheory.Ordinal.ext
    rw [move,tr,addOne,jt,addOne,ij,addOne]
    exact p₃

/-- What is required of the defining formula for uncut rows at this width. -/
def ReadsRow (Row : SetTheorySemisentence 6) (d : V) (a : Moves A e m c) : Prop :=
  ∀ x b₀ b₁ b₂ b₃ : V, (V ⊧/![d,x,b₀,b₁,b₂,b₃] Row) → a.Tracks x b₀ b₁ b₂ b₃

theorem Family.extract (f : Family I E M e) (hu : u ∈ I)
    (a : Moves (E ‘ u) e (M ‘ u) c) {Row : SetTheorySemisentence 6}
    (reads : ReadsRow Row d a) (h : Graphs Row n.val k l d v w) :
    ∃ b, Nonempty (Listed b n) := by
  obtain ⟨_,_,_,strict,_,_,_,row⟩ := h
  let mark := fun i => clip (M ‘ u) c (w ‘ i)
  have defMark : ℒₛₑₜ-function₁ mark := by unfold mark; definability
  have good (i : V) (hi : i ∈ n.val) : mark i ∈ E ‘ u ∧ Short (M ‘ u) e (mark i) ∧
      Through a v mark i :=
    Moves.Tracks.clip a (reads _ _ _ _ _ (row _ hi))
  obtain ⟨S,small,im⟩ := (Small.of_nat (nat n)).map mark defMark
  have sub : S ⊆ E ‘ u := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (im x).mp hx
    exact (good i hi).1
  obtain ⟨G,g,finite⟩ := f.generate hu sub small
  have all : ∀ x ∈ G, Short (M ‘ u) e x := by
    apply a.short_hull g
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (im x).mp hx
    exact (good i hi).2.1
  have extend (i : V) (hi : i ∈ n.val) : i ∈ succ (succ (succ n.val)) :=
    mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr hi)))))
  exact a.list g finite all mark defMark
    (fun i hi => g.seeds _ ((im _).mpr ⟨i,hi,rfl⟩))
    (fun i hi j hj => strict i (extend i hi) j (extend j hj))
    (fun i hi => (good i hi).2.2)

end Cardinals.Triples.Internal
end

