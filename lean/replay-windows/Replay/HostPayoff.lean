module
public import Replay.InternalWords
public import Replay.HostDecode
public import Replay.HostStrategy
public import Replay.HostBudget

@[expose] public section

/-! Recover payoffs from a single countable host. All times and numerical
word codes live in the host. Only formula depth and the number of remaining
whole-word choices are external natural numbers. -/
set_option autoImplicit false
namespace Replay.Host
open Lower Logic Product.Family
variable {X P : Type} [LinearOrder X] {R : Probe X} {d : ℕ} {I : X → Prop}
  {B : Binary R} {N : X} {L : Launch P X X}

def Binary.HasTests (B : Binary R) (L : Launch P X X) (N : X) (d : ℕ) : Prop :=
  ∀ (T : TestMatrix) (ps : List X), ∃ p, ∀ a w,
    let b := R.digit a R.ops.base
    let J := L p a w
    J.left = d ∧ J.turn = true ∧ J.side = b ∧ ∃ v,
    (∀ j, j < N → R.digit v j = B.move b a w j) ∧
    ∀ zs : List X, zs.length = d → ∀ j, j < N →
      (R.digit (J.out zs) j = true ↔ T.eval (R.observe j) R.ops.base
        (zs ++ (if b then v else w) :: (if b then w else v) :: ps))

namespace Probe.Cut
variable (C : R.Cut I)

theorem recurrent_test (ind : B.Induction) (T : TestMatrix) (xs : List X) (u : X)
    (he : ∀ j, I j → (R.digit u j = true ↔ T.eval (R.observe j) R.ops.base xs)) :
    Recurrent I R.digit u ↔ T.eval (C.model.meaning C.decode) C.model.empty
      (xs.map (R.trace I)) := by
  obtain ⟨b,hb⟩ := R.stable (C.agreement B (Binary.first_one ind C.laws)) T xs
  constructor
  · intro hr
    obtain ⟨j,hj,hb',ht⟩ := hr _ b.property
    exact (hb ⟨j,hj⟩ hb').mp ((he j hj).mp ht)
  · intro ht j hj
    let k := max b (⟨j,hj⟩ : Subtype I)
    exact ⟨k.val,k.property,show (⟨j,hj⟩ : Subtype I) ≤ k from le_max_right _ _,
      (he _ k.property).mpr ((hb k (le_max_left _ _)).mpr ht)⟩

def Compiled (d : ℕ) (D : R.Domain I → R.Domain I → Prop) : Prop :=
  ∃ T : TestMatrix, ∃ ps : List (R.Domain I), ∀ x y,
    Alt d true (fun zs => T.eval (C.model.meaning C.decode) C.model.empty
      (zs ++ x :: y :: ps)) ↔ D x y


theorem winner (ind : B.Induction) (hn : ∀ j, I j → j < N)
    (tables : B.HasTests L N d) (det : DeterminedOn L R.digit I)
    {D : R.Domain I → R.Domain I → Prop} (compiled : C.Compiled d D) :
    ∃ b c, C.model.TapeWins D b c := by
  obtain ⟨T,ps,ok⟩ := compiled
  obtain ⟨ps,rfl⟩ := C.onto.list_map ps
  obtain ⟨p,hp⟩ := tables T ps
  obtain ⟨a,ha⟩ := det p
  let b := R.digit a R.ops.base
  refine ⟨b,R.trace I a,rfl,?_⟩
  intro x y hy
  obtain ⟨w,rfl⟩ := C.onto x
  obtain ⟨hl,ht,hb,v,hv,hout⟩ := hp a w
  have ey : y = R.trace I v := by
    apply C.model.ext
    funext j
    exact ((C.reads_iff B _ _ _ _).mp hy).2 j |>.trans (hv _ (hn _ j.property)).symm
  let u := if b then v else w
  let z := if b then w else v
  have e : D (R.trace I u) (R.trace I z) ↔ b = true := by
    have hw := ha w
    dsimp only at hw
    rw [hl,ht,hb,Holds] at hw
    rw [← ok,← hw]
    symm
    let q := fun ws => T.eval (C.model.meaning C.decode) C.model.empty
      (ws ++ R.trace I u :: R.trace I z :: ps.map (R.trace I))
    refine (alt_congr (Q := fun zs => q (zs.map (R.trace I))) ?_).trans
      (alt_map C.onto d true _ q (fun _ => Iff.rfl))
    intro zs hz
    simpa only [q,List.map_append,List.map_cons] using
      C.recurrent_test ind T (zs ++ u :: z :: ps) ((L p a w).out zs)
        (fun j hj => hout zs hz j (hn j hj))
  rw [ey]
  unfold u z at e
  by_cases ht : b = true <;> simpa only [ht,Bool.false_eq_true,↓reduceIte] using e

end Probe.Cut
end Replay.Host
