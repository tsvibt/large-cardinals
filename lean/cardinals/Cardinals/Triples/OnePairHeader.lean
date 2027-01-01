module

public import Cardinals.Triples.OnePairStorage

/-!
# Making a stored test into an arithmetical rank-zero field

The header contains the earlier data of a record. Its spine is the
column of cell coordinates, which moves with the source. The boundary
of the cell is an additional field and is not used by the storage rule.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language IsMapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s T W A a i k r : V} {t : Valid q g e s}
    {b x y : Labels s} {L : Slots t b} {P : RankTest L r}

def rawBit (P : RankTest L r) (i A x a : V) :=
  ∃ n w U u, Allowed t b n w ∧
    (∀ j < n, cmp q g e (coord t A 0) (zget w j)) ∧
    (∀ j ≤ i, ties q g e (run n g w (coord t A j)) (coord t U j)) ∧
    Column t i U ∧ (¬cmp q g e x (coord t U i)) ∧ L.valid (coord t U 0) u ∧
    a = L.send 0 0 (coord t U 0) x u ∧ P.holds U u

theorem rawBit_iff : rawBit P i A x a ↔ Stored P i A x a := by
  constructor
  · rintro ⟨n,w,U,u,hw,fix,move,col,lt,hu,eq,yes⟩
    let f : Action t b := ⟨n,w,hw⟩
    exact ⟨f,U,u,act_fix t hw.1 fix,
      fun j ji => (t.rep.tied (f.fn (point t A j)) (point t U j)).mp (move j ji),
      col,fun le => lt ((t.rep.le x (point t U i)).mpr le),hu,eq,yes⟩
  rintro ⟨f,U,u,fix,move,col,lt,hu,eq,yes⟩
  exact ⟨f.length,f.code,U,u,f.allowed,(act_fix_iff t f.allowed.1 (point t A 0)).mp fix,
    fun j ji => (t.rep.tied (f.fn (point t A j)) (point t U j)).mpr (move j ji),
    col,fun le => lt ((t.rep.le x (point t U i)).mp le),hu,eq,yes⟩

set_option maxHeartbeats 800000 in
theorem rawBit_arith (P : RankTest L r) (i : V) : ℒₒᵣ-relation₃ (rawBit P i) := by
  have dv := L.defined
  have ds := L.send_defined
  have dp := P.defined
  unfold rawBit
  iterate 4 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp q)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := ties q)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Column t) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₄.comp (P := cmp q)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := L.valid)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₅.comp (F := L.send)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel.comp (P := P.holds) <;> infer_instance

structure Header (L : Slots t b) (k : V) where
  spine : V → V
  arith : ℒₒᵣ-function₁ spine
  above : ∀ ⦃x : Labels s⦄ ⦃a⦄, L.valid x a → t.table.lt b (point t (spine a) 0)
  move : ∀ ⦃x y : Labels s⦄ ⦃a⦄, L.valid x a → ∀ f : Action t b,
    t.table.le (f.fn x) y → y ≠ t.table.e → f.Sends k (spine a) (spine (L.push f x y a))
  same : ∀ ⦃x y : Labels s⦄ ⦃a⦄, L.valid x a → t.table.le x y → y ≠ t.table.e →
    spine (L.extend x y a) = spine a

namespace Header
variable (d : Header L k)

def bit (P : RankTest L r) (rk : r ≤ k) : RankTest L 0 where
  holds T a := Stored P k (d.spine a) (point t T 0) a
  defined := by
    have ds := d.arith
    have db := rawBit_arith P k
    have f : ℒₒᵣ-relation[V] (fun T a => rawBit P k (d.spine a) (coord t T 0) a) := by
      apply DefinableRel₃.comp (P := rawBit P k)
      · apply DefinableFunction₁.comp (F := d.spine); infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
    exact f.of_iff fun _ => rawBit_iff.symm
  image src dst ha f send st :=
    st.image rk (d.above ha) src.start f (d.move ha f (send 0 zero_le).1 dst.start)
      (send 0 zero_le).1 dst.start
  grow src dst ha up st := by
    have le := up.mono zero_le
    rw [d.same ha le dst.start]
    exact st.grow src.start le dst.start

theorem write (rk : r ≤ k) (eligible : Position t (d.spine a) T k (k+1))
    (step : Edge t i T W) (high : k ≤ i)
    (ha : L.valid (point t T 0) a) (yes : P.holds T a) :
    (d.bit P rk).holds W (L.extend (point t T 0) (point t W 0) a) := by
  change Stored P k _ _ _
  rw [d.same ha (t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start]
  exact Stored.next (d.above ha) eligible high step ha yes

end Header
end Cardinals.Triples.Code.Internal.OnePair
end