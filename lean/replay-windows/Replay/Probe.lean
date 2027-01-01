module
public import Replay.HostCompiler

@[expose] public section

/-! Prefix observations in a possibly nonstandard host. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

structure Probe (X : Type) where
  ops : Operations X
  exp : X → X
  digit : X → X → Bool
  dec : X → X → X

namespace Probe
variable {X : Type} [LinearOrder X] (R : Probe X)

/-- The current time is inclusive. A missing slot supplies the zero word.
An out-of-range bit probe returns false. -/
def observe (t : X) (a : Logic.Relation) (xs : List X) : Prop :=
  let w := fun j => xs.getD j R.ops.base
  let v := fun j => R.dec (w j) t
  match a with
  | .isZero => v 0 = R.ops.base
  | .succ => R.ops.next (v 0) = v 1
  | .plus => R.ops.plus (v 0) (v 1) = v 2
  | .times => R.ops.times (v 0) (v 1) = v 2
  | .power => R.exp (v 0) = v 1
  | .bit => R.digit (v 0) (v 1) = true
  | .eq => v 0 = v 1
  | .lt => v 0 < v 1
  | .mem => v 0 ≤ t ∧ R.digit (w 1) (v 0) = true
  | .has => ∃ j ≤ t, R.digit (w 0) j = true
  | .after => R.ops.next (v 0) ≤ t ∧ R.digit (w 1) (R.ops.next (v 0)) = true

structure Agreement {I : X → Prop} {S : Type} (M : Model (Subtype I) S)
    (trace : X → S) (decode : S → Subtype I) : Prop where
  base : M.ops.base.val = R.ops.base
  next : ∀ x, (M.ops.next x).val = R.ops.next x.val
  plus : ∀ x y, (M.ops.plus x y).val = R.ops.plus x.val y.val
  times : ∀ x y, (M.ops.times x y).val = R.ops.times x.val y.val
  exp : ∀ x, (M.exp x).val = R.exp x.val
  digit : ∀ x y, M.digit x y = R.digit x.val y.val
  empty : trace R.ops.base = M.empty
  mem : ∀ w i, M.mem (trace w) i = R.digit w i.val
  down : ∀ x y, I x → y ≤ x → I y
  dec : ∀ w, ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
    R.dec w t.val = (decode (trace w)).val

variable {I : X → Prop} {S : Type} {M : Model (Subtype I) S}
    {trace : X → S} {decode : S → Subtype I}

theorem has_stable (h : R.Agreement M trace decode) (w : X) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      ((∃ j ≤ t.val, R.digit w j = true) ↔ ∃ j, M.mem (trace w) j = true) := by
  have fwd (t : Subtype I) : (∃ j ≤ t.val, R.digit w j = true) →
      ∃ j, M.mem (trace w) j = true := by
    rintro ⟨j,hj,he⟩
    exact ⟨⟨j,h.down _ _ t.property hj⟩,(h.mem _ _).trans he⟩
  by_cases e : ∃ j, M.mem (trace w) j = true
  · obtain ⟨b,hb⟩ := e
    exact ⟨b,fun t ht => ⟨fwd t,fun _ => ⟨b.val,ht,(h.mem _ _).symm.trans hb⟩⟩⟩
  · exact ⟨M.ops.base,fun t _ => ⟨fwd t,fun he => (e he).elim⟩⟩

/-- Every observation is eventually correct. For the digit tests on
words, the bound covers the decoded index and its successor, both in
the cut. For existence of a mark, a false positive below a cut time
would itself belong to the cut by downward closure. -/
theorem atom_stable (h : R.Agreement M trace decode) (a : Logic.Relation) (xs : List X) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      (R.observe t.val a xs ↔ M.meaning decode a (xs.map trace)) := by
  let w := fun j => xs.getD j R.ops.base
  let v := fun j => decode (trace (w j))
  have slots (j : ℕ) : (xs.map trace).getD j M.empty = trace (w j) := by
    rw [← h.empty]
    exact getD_map trace xs j R.ops.base
  obtain ⟨b0,h0⟩ := h.dec (w 0)
  obtain ⟨b1,h1⟩ := h.dec (w 1)
  obtain ⟨b2,h2⟩ := h.dec (w 2)
  obtain ⟨b3,h3⟩ := R.has_stable h (w 0)
  refine ⟨max (max b0 b1) (max (max b2 b3) (max (v 0) (M.ops.next (v 0)))),fun t ht => ?_⟩
  simp only [max_le_iff] at ht
  obtain ⟨⟨h0t,h1t⟩,⟨h2t,h3t⟩,hv,hn⟩ := ht
  specialize h0 t h0t
  specialize h1 t h1t
  specialize h2 t h2t
  specialize h3 t h3t
  have hv' : (v 0).val ≤ t.val := hv
  have hn' : (M.ops.next (v 0)).val ≤ t.val := hn
  dsimp only [v,w] at h0 h1 h2 h3 hv' hn' slots
  cases a with
  | has => simpa only [observe,Model.meaning,slots] using h3
  | mem =>
    simp only [observe,Model.meaning,slots,h0,hv',true_and,h.mem]
  | after =>
    simp only [observe,Model.meaning,slots,h0,← h.next,hn',true_and,h.mem]
  | lt =>
    simp only [observe,Model.meaning,slots,h0,h1]
    rfl
  | isZero | succ | plus | times | power | bit | eq =>
    simp only [observe,Model.meaning,slots,h0,h1,h2,Subtype.ext_iff,h.base,
      h.next,h.plus,h.times,h.exp,h.digit]

/-- The bound depends on the fixed tuple of host words, and may be
nonstandard. There is no induction over positions of a word. -/
theorem stable (h : R.Agreement M trace decode) (T : TestMatrix) (xs : List X) :
    ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t →
      (T.eval (R.observe t.val) R.ops.base xs ↔ T.eval (M.meaning decode) M.empty (xs.map trace)) := by
  induction T with
  | atom a args =>
    have slots (j : ℕ) : (xs.map trace).getD j M.empty = trace (xs.getD j R.ops.base) := by
      rw [← h.empty,getD_map]
    simpa only [Matrix.eval,slots,List.map_map,Function.comp_def] using
      R.atom_stable h a (args.map fun j => xs.getD j R.ops.base)
  | neg p ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b,fun t ht => not_congr (hb t ht)⟩
  | conj p q ih jh =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := jh
    exact ⟨max b c,fun t ht => and_congr (hb t (le_trans (le_max_left _ _) ht))
      (hc t (le_trans (le_max_right _ _) ht))⟩

end Probe
end Replay.Host
