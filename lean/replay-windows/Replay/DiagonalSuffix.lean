module
public import Replay.DiagonalReach
public import Replay.DiagonalPad

@[expose] public section

/-! Completing the invisible suffix without external recursion on the
physical depth. A single bitset of nodes witnesses the whole tail.
Induction in the host gives a terminal node and preserves all saves
made during the visible part. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
open Uniform Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R} {U : Spec X}

def extend (B : Binary R) (N : X) (zs : List X) (Z : X) : X :=
  glue R (zs.map (fun z => B.key z N)) Z

def size (R : Probe X) (zs : List X) (i : X) : X :=
  R.ops.plus (Format.num R zs.length) i

variable (h : R.Laws) (ind : Arith.Scheme B) (hc : closed B U)
include h ind

theorem size_cons (zs : List X) (x i : X) :
    size R (x :: zs) i = R.ops.next (size R zs i) :=
  add_next h ind _ _

theorem le_size (zs : List X) (i : X) : i ≤ size R zs i := by
  induction zs with
  | nil => exact (add_base h ind i).symm.le
  | cons x xs ih =>
    rw [size_cons h ind]
    exact ih.trans (current h _).le

include hc

theorem extend_add {i Z w Y : X} (zs : List X)
    (lo : size R zs i < U.D) (ha : add B U i Z w Y) :
    add B U (size R zs i) (extend B U.N zs Z) w (extend B U.N zs Y) := by
  induction zs with
  | nil =>
    rw [show size R [] i = i from add_base h ind _]
    exact ha
  | cons x xs ih =>
    rw [size_cons h ind] at lo ⊢
    have lt := (current h _).trans lo
    exact (hc.2.2.2 _ _ x lt).2.1 w _ (ih lt)

theorem extend_view {i Z j Y : X} (zs : List X)
    (lo : size R zs i ≤ U.D) (hv : view B U i Z j Y) :
    view B U (size R zs i) (extend B U.N zs Z) j (extend B (R.ops.next j) zs Y) := by
  induction zs with
  | nil =>
    rw [show size R [] i = i from add_base h ind _]
    exact hv
  | cons x xs ih =>
    rw [size_cons h ind] at lo ⊢
    have lt := (h.basic.next_le _ _).mp lo
    exact (hc.2.2.2 _ _ x lt).2.2 j _ (ih lt.le)

variable [Countable X] {p a w S C : X} {leaf : X → X → Prop}

/-- Existence of a node, with the real prefix consisting of zs
followed by an internally generated suffix of length i. -/
def stage (B : Binary R) (U : Spec X) (C S : X) (zs : List X) (i : X) : Prop :=
  ∃ Z T, Reach B U i Z ∧ Format.old R S T ∧
    node R C (size R zs i) (extend B U.N zs Z) T

omit h ind hc [Countable X] in
theorem stage_form (U : Spec X) (C S : X) (zs : List X) :
    B.Form (stage B U C S zs) := by
  unfold stage
  apply Form.ex
  apply Form.ex
  apply Form.conj (reach_form U (.lift (.lift .input)) (.lift .top))
  apply Form.conj (Format.old_form (.const S) .top)
  have t : B.Term (fun z : X × X × X => size R zs z.2.2) :=
    .add (.const _) (.lift (.lift .input))
  have u : B.Term (fun z : X × X × X => extend B U.N zs z.2.1) :=
    glue_term _ (.lift .top)
  exact .bit true (.const C) (t.pair (u.pair (Term.pair .top (.const R.ops.base))))

theorem stages (zs : List X)
    (start : node R C (Format.num R zs.length) (code B U.N zs) S)
    (run : ∀ l Y T, node R C l Y T → Play.checkAt B U p a w leaf C l Y T)
    (i : X) (hi : size R zs i ≤ U.D) : stage B U C S zs i := by
  let goal := fun j => size R zs j ≤ U.D → stage B U C S zs j
  have form : B.Form goal := by
    unfold goal
    simp only [← not_lt]
    exact .imp (.neg (.lt (.const U.D) (.add (.const _) .input))) (stage_form U C S zs)
  refine ind.induction goal form ?_ ?_ i hi
  · intro _
    refine ⟨_,S,nil hc,fun _ => id,?_⟩
    rw [show size R zs R.ops.base = Format.num R zs.length from h.basic.add_zero _]
    exact start
  intro j ih hj
  have en : size R zs (R.ops.next j) = R.ops.next (size R zs j) := h.basic.add_next _ _
  rw [en] at hj
  have lt := (h.basic.next_le _ _).mp hj
  obtain ⟨Z,T,hr,ht,hn⟩ := ih lt.le
  obtain ⟨W,ho,_,one,all⟩ := (run _ _ _ hn).2 lt
  have choose : ∃ x, ∀ Y, add B U (size R zs j) (extend B U.N zs Z) x Y →
      node R C (R.ops.next (size R zs j)) Y W := by
    by_cases e : R.digit a R.ops.base = R.digit (size R zs j) R.ops.base
    · exact ⟨R.ops.base,all e _⟩
    exact one e
  obtain ⟨x,hx⟩ := choose
  obtain ⟨Y,ha,hy⟩ := reach_append hc h ind hr ((le_size h ind zs j).trans_lt lt) x
  refine ⟨Y,W,hy,fun u hu => ho u (ht u hu),?_⟩
  rw [en]
  exact hx _ (extend_add h ind hc zs lt ha)

theorem terminal_at {H : X} (hc₀ : closed B {U with H := H})
    (zs : List X) (hd : Format.num R zs.length ≤ U.D)
    (ht : Play.replay B U p a w leaf (Format.num R zs.length) (code B U.N zs) S) :
    ∃ Z T, (∀ j, j < U.N → ∃ Y, Y ≤ H ∧ view B U U.D Z j (extend B (R.ops.next j) zs Y)) ∧
      Format.old R S T ∧ leaf Z T := by
  obtain ⟨C,root,run⟩ := ht
  obtain ⟨b,m⟩ := PA.reduct h ind
  obtain ⟨i,he⟩ := PA.Algebra.exists_add b m hd
  change U.D = size R zs i at he
  obtain ⟨Z,T,hr,ho,hn⟩ := stages h ind hc zs root run i he.ge
  refine ⟨_,T,?_,ho,(run _ _ _ hn).1 he.symm⟩
  intro j hj
  obtain ⟨Y,hv,hy⟩ := shared_view hc h ind hc₀ hr hj
  exact ⟨Y,hy,he.symm ▸ extend_view h ind hc zs he.ge hv⟩


theorem terminal {V k P A : X} {s : Record X} (zs : List X) (hd : Format.num R zs.length ≤ U.D)
    (ht : tail B U V k s P A p a w (Format.num R zs.length) (code B U.N zs) S) :
    ∃ Z T, (∀ j, j < U.N → ∃ Y, Y ≤ U.H ∧ view B U U.D Z j (extend B (R.ops.next j) zs Y)) ∧
      Format.old R S T ∧ finish B U V k s P A p a w Z T :=
  terminal_at (leaf := finish B U V k s P A p a w) h ind hc hc zs hd ht

end Replay.Host.Diagonal
