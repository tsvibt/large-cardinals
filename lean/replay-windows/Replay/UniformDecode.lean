module
public import Replay.Uniform
public import Replay.StandardIso

@[expose] public section

/-! Specialize the variable-depth verifier at a standard numeral in
an arbitrary host. No bound on the clock, budget or codes is used.
Only forward closure of the prefix tables is needed in this direction. -/
set_option autoImplicit false
namespace Replay.Host.Uniform

theorem turn (i : ℕ) : Format.turnAt i = !(i.testBit 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Format.turnAt,ih]
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · rw [Nat.mod_two_eq_zero_iff_testBit_zero.mp he,
        Nat.mod_two_eq_one_iff_testBit_zero.mp (show (i+1)%2=1 by omega)]
      rfl
    rw [Nat.mod_two_eq_one_iff_testBit_zero.mp ho,
      Nat.mod_two_eq_zero_iff_testBit_zero.mp (show (i+1)%2=0 by omega)]
    rfl

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R} {U : Spec X}
  {d : ℕ} (h : R.Laws)

theorem num_eq (i : ℕ) : Format.num R i = h.fuel.numeral i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg R.ops.next ih

include h in
theorem num_lt {i j : ℕ} (hlt : i < j) : Format.num R i < Format.num R j := by
  rw [num_eq h,num_eq h]
  exact h.fuel.numeral_strict hlt

variable (hc : closed B U) (hd : U.D = Format.num R d)
include h hc hd

/-- Extra marks in any table can only impose more obligations on this
construction. Each index actually needed has a forward derivation. -/
theorem closure (zs : List X) (hz : zs.length ≤ d) :
    rep B U (Format.num R zs.length) (code B U.N zs) ∧
    (∀ w, add B U (Format.num R zs.length) (code B U.N zs) w (code B U.N (zs ++ [w]))) ∧
    ∀ j, j < U.N → view B U (Format.num R zs.length) (code B U.N zs) j
      (code B (R.ops.next j) zs) := by
  induction zs with
  | nil => exact ⟨hc.1,hc.2.1,hc.2.2.1⟩
  | cons x xs ih =>
    have lt : xs.length < d := hz
    obtain ⟨hl,ha,hv⟩ := ih lt.le
    obtain ⟨l,a,v⟩ := hc.2.2.2 (Format.num R xs.length) (code B U.N xs) x
      (hd.symm ▸ num_lt h lt)
    exact ⟨l hl,fun w => a w _ (ha w),fun j hj => v j _ (hv j hj)⟩

variable {V k : X} {s : Record X} {P A p a w S : X} {zs : List X}

theorem output_of_format {v u : X} (hz : zs.length = d)
    (ho : (Format.mk (B := B) U.N U.cap d).output p a w zs v u) :
    output B U p a w (code B U.N zs) v u := by
  refine ⟨ho.1,fun j hj => ⟨code B (R.ops.next j) zs,?_,ho.2 j hj⟩⟩
  rw [hd,← hz]
  exact (closure h hc hd zs hz.le).2.2 j hj

theorem to_finish (hz : zs.length = d)
    (hf : finish B U V k s P A p a w (code B U.N zs) S) :
    (Format.mk (B := B) U.N U.cap d).finish V k s P A p a w zs S :=
  fun v u ho => hf v u (output_of_format h hc hd hz ho)

/-! Registration and feedback differ at the leaves. Both have the same
successor rule on lists of words and the same local rule on coded nodes. -/
namespace Play

def more (B : Binary R) (U : Spec X) (p a w : X)
    (F : ℕ → Bool → List X → X → Prop) (m : ℕ) (b : Bool) (zs : List X) (S : X) : Prop :=
  ∃ T, Format.old R S T ∧ (Format.mk (B := B) U.N U.cap 0).saved T p a w zs ∧
    ((R.digit a R.ops.base = b → ∃ x, F m (!b) (zs ++ [x]) T) ∧
     (R.digit a R.ops.base ≠ b → ∀ x, F m (!b) (zs ++ [x]) T))

def checkAt (B : Binary R) (U : Spec X) (p a w : X) (leaf : X → X → Prop) (C i Z S : X) : Prop :=
  (i = U.D → leaf Z S) ∧
  (i < U.D → ∃ T, Format.old R S T ∧ saved B U T p a w i Z ∧
    ((R.digit a R.ops.base ≠ R.digit i R.ops.base →
      ∃ x, ∀ Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T) ∧
     (R.digit a R.ops.base = R.digit i R.ops.base →
      ∀ x Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T)))

def replay (B : Binary R) (U : Spec X) (p a w : X) (leaf : X → X → Prop) (i Z S : X) : Prop :=
  ∃ C, node R C i Z S ∧ ∀ l Y T, node R C l Y T → checkAt B U p a w leaf C l Y T

theorem decode {m : ℕ} (p a w : X) (leaf : X → X → Prop) (F : ℕ → Bool → List X → X → Prop)
    (endRule : ∀ xs T, xs.length = d → leaf (code B U.N xs) T → F 0 (Format.turnAt xs.length) xs T)
    (stepRule : ∀ n b xs T, more B U p a w F n b xs T → F (n+1) b xs T)
    (hl : m + zs.length = d)
    (ht : replay B U p a w leaf (Format.num R zs.length) (code B U.N zs) S) :
    F m (Format.turnAt zs.length) zs S := by
  induction m generalizing zs S with
  | zero =>
    obtain ⟨C,hm,hc'⟩ := ht
    rw [Nat.zero_add] at hl
    exact endRule zs S hl ((hc' _ _ _ hm).1 (by rw [hl,hd]))
  | succ m ih =>
    obtain ⟨C,hm,hc'⟩ := ht
    have lt : zs.length < d := by omega
    obtain ⟨T,old,save,one,all⟩ := (hc' _ _ _ hm).2 (by rw [hd]; exact num_lt h lt)
    have child (x : X) (ha : ∀ Z', add B U (Format.num R zs.length) (code B U.N zs) x Z' →
        node R C (R.ops.next (Format.num R zs.length)) Z' T) :
        F m (!(Format.turnAt zs.length)) (zs ++ [x]) T := by
      have next := ha _ ((closure h hc hd zs lt.le).2.1 x)
      have ht' : replay B U p a w leaf (Format.num R (zs ++ [x]).length)
          (code B U.N (zs ++ [x])) T := by
        rw [List.length_append,List.length_singleton]
        exact ⟨C,next,hc'⟩
      simpa only [List.length_append,List.length_singleton,Format.turnAt] using
        ih (by simp; omega) ht'
    have bit : R.digit (Format.num R zs.length) R.ops.base = zs.length.testBit 0 := by
      rw [num_eq h]
      exact h.numeral_digit zs.length 0
    rw [bit] at one all
    apply stepRule
    refine ⟨T,old,save,?_,?_⟩
    · intro own
      rw [turn] at own
      obtain ⟨x,hx⟩ := one (by rw [own]; simp)
      exact ⟨x,child x hx⟩
    · intro other x
      rw [turn] at other
      apply child x
      apply all
      cases hb : zs.length.testBit 0 <;> cases ha : R.digit a R.ops.base <;>
        simp_all only [Bool.not_true,Bool.not_false,ne_eq,not_true_eq_false]

end Play

theorem fight_of_tail {m : ℕ} (hl : m + zs.length = d)
    (ht : tail B U V k s P A p a w (Format.num R zs.length) (code B U.N zs) S) :
    (Format.mk (B := B) U.N U.cap d).fight V k s P A p a w m (Format.turnAt zs.length) zs S :=
  Play.decode h hc hd p a w (finish B U V k s P A p a w)
    ((Format.mk (B := B) U.N U.cap d).fight V k s P A p a w)
    (fun _ _ hz hf => to_finish h hc hd hz hf) (fun _ _ _ _ hx => hx) hl ht

theorem to_step (hs : step B U V k s) :
    (Format.mk (B := B) U.N U.cap d).step V k s := by
  intro P
  obtain ⟨A,fresh,older,resume⟩ := hs P
  refine ⟨A,fun w => fight_of_tail h hc hd (zs := []) rfl (fresh w),
    fun p a w ticket => fight_of_tail h hc hd (zs := []) rfl (older p a w ticket),?_⟩
  intro p a w zs hz hs'
  change zs.length < d at hz
  exact fight_of_tail h hc hd (Nat.sub_add_cancel hz.le)
    (resume p a w _ _ (by rw [hd]; exact num_lt h hz) (closure h hc hd zs hz.le).1 hs')

omit hc in
theorem to_valid {K : X} (hv : valid B U K V) :
    (Format.mk (B := B) U.N U.cap d).valid K V :=
  ⟨hv.2.1,fun k t b S r hm => to_step h hv.1 hd (hv.2.2 k t b S r hm)⟩

end Replay.Host.Uniform
