module
public import Replay.DiagonalSuffix
public import Replay.DiagonalUnfold
public import Replay.HostDomination

@[expose] public section

/-! Extract every standard depth from one physical depth in a binary
arithmetic host. Only the visible moves are unfolded externally.
The hidden suffix is discharged by first-order induction. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
open Uniform Logic Product.Family
variable {X : Type} [LinearOrder X] [Countable X] {R : Probe X} {B : Binary R}
  {U : Spec X} {K V k P A p a w S : X} {s : Record X} {zs : List X} {d : ℕ}
  {f : X → X} (h : R.Laws) (ind : Arith.Scheme B)
  (hc : closed B U) (hd : Format.num R d ≤ U.D)
  (padRead : ∀ p t, t < U.N → ∀ xs : List X, xs.length = d+2 → ∀ Y, Y ≤ U.H →
    R.digit (f p) (glue R (t :: xs.map (fun x => B.key x (R.ops.next t))) Y) =
      R.digit p (B.index t xs))

include h ind hc hd padRead
theorem finish_compressed (hz : zs.length = d)
    (ht : tail B U V k s (f P) A (f p) a w (Format.num R zs.length) (code B U.N zs) S) :
    ∃ T, Format.old R S T ∧
      (Format.mk (B := B) U.N U.cap d).finish V k s (f P) A p a w zs T := by
  obtain ⟨Z,T,hv,ho,hf⟩ := terminal h ind hc zs (by rw [hz]; exact hd) ht
  refine ⟨T,ho,fun v u out => hf v u ⟨out.1,?_⟩⟩
  intro j hj
  obtain ⟨Y,hy,hview⟩ := hv j hj
  let b := R.digit a R.ops.base
  let xs := (if b then v else w) :: (if b then w else v) :: zs
  exact ⟨_,hview,(out.2 j hj).trans (padRead p j hj xs (by simp [xs,hz]) Y hy).symm⟩

theorem compress_tail {m : ℕ} (hl : m + zs.length = d)
    (ht : tail B U V k s (f P) A (f p) a w (Format.num R zs.length) (code B U.N zs) S) :
    fight (Format.mk (B := B) U.N U.cap d) f V k s P A p a w m (Format.turnAt zs.length) zs S := by
  induction m generalizing zs S with
  | zero =>
    rw [Nat.zero_add] at hl
    exact finish_compressed h ind hc hd padRead hl ht
  | succ m ih =>
    obtain ⟨C,hm,run⟩ := ht
    have lt : zs.length < d := by omega
    obtain ⟨T,old,save,one,all⟩ := (run _ _ _ hm).2 ((num_lt h lt).trans_le hd)
    have child (x : X) (ha : ∀ Z', add B U (Format.num R zs.length) (code B U.N zs) x Z' →
        node R C (R.ops.next (Format.num R zs.length)) Z' T) :
        fight (Format.mk (B := B) U.N U.cap d) f V k s P A p a w m
          (!(Format.turnAt zs.length)) (zs ++ [x]) T := by
      have next := ha _ ((prefix_closed h hc hd zs lt.le).2 x)
      have ht' : tail B U V k s (f P) A (f p) a w (Format.num R (zs ++ [x]).length)
          (code B U.N (zs ++ [x])) T := by
        rw [List.length_append,List.length_singleton]
        exact ⟨C,next,run⟩
      simpa only [List.length_append,List.length_singleton,Format.turnAt] using
        ih (by simp; omega) ht'
    have bit : R.digit (Format.num R zs.length) R.ops.base = zs.length.testBit 0 := by
      rw [num_eq h]
      exact h.numeral_digit zs.length 0
    rw [bit] at one all
    rw [fight]
    refine ⟨T,old,save,?_,?_⟩
    · intro own
      rw [turn] at own
      obtain ⟨x,hx⟩ := one (by rw [own]; simp)
      exact ⟨x,child x hx⟩
    · intro other x
      rw [turn,ne_eq,Bool.eq_not_iff] at other
      exact child x (all (of_not_not other) x)

theorem compression : Compress B U V d f := by
  intro k s P A p a w zs S hz ht
  exact compress_tail h ind hc hd padRead (Nat.sub_add_cancel hz) ht

omit hc padRead
theorem project (big : h.fuel.Large K) (hv : valid B U K V) :
    InternalWin (B.launch ind.induction h U.N d) R.digit R.exp U.N K := by
  obtain ⟨g,read⟩ := pad h ind.induction U.N U.H (d+2)
  exact internal h ind.induction big hv hd (compression h ind hv.1 hd read)

theorem cut (big : h.fuel.Large K) (hv : valid B U K V) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < U.N) ∧
      ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  let _ : Nonempty X := ⟨K⟩
  exact internal_model h ind.induction
    (B.matrix_table ind.induction h (B.pairing ind.induction h) U.N d)
    (project h ind hd big hv)

end Replay.Host.Diagonal
