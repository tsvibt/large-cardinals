module
public import Replay.RelayTabulate

@[expose] public section

/-! Encode a table as the free bits of an issuable word. A slot is
twice the successor of an existing table address, so no enumeration
of the columns is needed. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

def slot (R : Probe X) (i : X) : X := Low.dbl R (R.ops.next i)

def payload (B : Binary R) (j : X) (xs : List X) : Prop :=
  R.digit (xs.getD 0 R.ops.base) j = true ∧
    ∃ i, i ≤ j ∧ slot R (B.index i xs.tail) = j

private theorem tail_map {A C : Type} (f : A → C) (xs : List A) :
    (xs.map f).tail = xs.tail.map f := by cases xs <;> rfl

def programLabel (B : Binary R) (h : R.Laws) (d : ℕ) : Label B d where
  read := payload B
  causal := by
    intro t xs ys hx hy e
    have eq (i) (hi : i ≤ t) : B.index i xs.tail = B.index i ys.tail := by
      have eq' : xs.map (fun w => B.key w (R.ops.next i)) =
          ys.map (fun w => B.key w (R.ops.next i)) := by
        apply List.ext_getElem (by simp [hx,hy])
        intro l hl hl'
        simp only [List.length_map] at hl hl'
        simp only [List.getElem_map]
        apply B.key_eq
        intro j hj
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,
          List.getElem?_eq_getElem hl',Option.getD_some] using e l j ((below_next h).mp hj |>.trans hi)
      simp only [Binary.index,← tail_map,eq']
    unfold payload
    rw [e 0 t le_rfl]
    exact and_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => by rw [eq i hi])
  form := by
    intro W _ t xs ht hx
    simp only [payload,tail_map,← not_lt]
    apply Form.conj (.bit true (B.getD_term xs hx 0) ht)
    apply Form.ex
    apply Form.conj (.neg (.lt ht.lift .top))
    have terms : ∀ f ∈ liftList xs.tail, B.Term f :=
      liftList_terms (fun g hg => hx g (List.mem_of_mem_tail hg))
    have hi := B.index_term (V := X × W) _ _ .top terms
    simp only [liftList_map] at hi
    exact .eq (.add hi.next hi.next) ht.lift

variable (h : R.Laws) (ind : Arith.Scheme B)

include h ind in
theorem slot_strict [Countable X] : StrictMono (slot R) := by
  intro x y lt
  have s : R.ops.next x < R.ops.next y :=
    (below_next h).mpr ((h.basic.next_le _ _).mpr lt)
  exact (current h _).trans (Low.dbl_lt ind.induction h _ _ s)

include h ind in
theorem slot_late (i : X) : i < slot R i := by
  apply (h.basic.next_le _ _).mp
  exact (h.basic.add_zero (R.ops.next i)).symm.le.trans
    (Diagonal.add_mono h ind _ (h.basic.least _))

variable [Countable X]
include h ind

theorem program {N : X} (hn : R.ops.base < N) (p : X) :
    ∃ u, Issue R N u ∧ R.digit u R.ops.base = true ∧
      ∀ i, slot R i < N → (R.digit u (slot R i) = true ↔ R.digit p i = true) := by
  let D := fun j => j ≠ R.ops.base → R.digit j R.ops.base = false →
    ∀ i, slot R i = j → R.digit p i = true
  have form : ∀ {W : Type} [Frame X W] {j : W → X}, B.Term j → B.Form (fun w => D (j w)) := by
    intro W _ j hj
    unfold D
    apply Form.imp (.neg (.eq hj (.const _)))
    apply Form.imp (.bit false hj (.const _))
    apply Form.all
    exact .imp (.eq (.add (.next .top) (.next .top)) hj.lift) (.bit true (.const p) .top)
  obtain ⟨u,hu⟩ := B.word_of_form ind.induction h D form N
  refine ⟨u,fun j hj odd => (hu j hj).mpr (fun _ e => by rw [odd] at e; contradiction),
    (hu _ hn).mpr (fun he => (he rfl).elim),?_⟩
  intro i hi
  rw [hu _ hi]
  have pos := (h.basic.least i).trans_lt (slot_late h ind i)
  refine ⟨fun e => e (ne_of_gt pos) (h.basic.parity _).1 i rfl,?_⟩
  intro hit _ _ l he
  rwa [(slot_strict h ind).injective he]

end Replay.Host.Relay
