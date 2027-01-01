module

public import Cardinals.Triples.LabelTimes

/-!
# Why the array laws follow from the source laws

A fresh label uses the unique indices of the images strictly later in
time. An image at the current level keeps the source. These two cases
give composition, including when a composite has multiple word codes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Source

variable (P : Source V) (d : Filter V) {w x y z a f g h k : V}

def Built (d : Filter V) (w x h a : V) :=
  present a = P.view x h ∧
  Stores w x a (fun f y => P.index d w y (P.move f h)) ∧
  ∀ f y, Live w f x y → (¬leq w y x) → ∃ c, P.good d w y (P.move f h) c

theorem answer (u : P.Built d w x h a) (l : Live w f x y) (high : ¬leq w y x) :
    jump w f x y a = P.index d w y (P.move f h) := u.2.1.get l high

theorem future (u : P.Built d w x h a) (l : Live w f x y) (high : ¬leq w y x) :
    P.good d w y (P.move f h) (jump w f x y a) := by
  rw [P.answer d u l high]
  exact P.chosen d (u.2.2 _ _ l high)

theorem legal (r : P.Laws w) (ok : P.ok x h) (u : P.Built d w x h a) :
    Legal w (key ⟪x,a⟫) := by
  have eq := congrArg pi₁ u.1
  simp only [present,pi₁_pair] at eq
  simp only [Legal,key,pi₁_pair,pi₂_pair,eq]
  exact r.legal ok

variable (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)
include t hb

theorem peer (r : P.Laws w) (ok : P.ok x h) (u : P.Built d w x h a)
    (hy : y ∈ carrier w) (eq : level w x y) : P.Built d w y h a := by
  have hx := (r.legal ok).1
  have high (z : V) (hz : z ∈ carrier w) : (¬leq w z x) ↔ (¬leq w z y) :=
    not_congr ⟨fun l => before_trans t hz hx hy l eq.1,
      fun l => before_trans t hz hy hx l eq.2⟩
  refine ⟨u.1.trans (r.peer ok hy eq).2.symm,?_,?_⟩
  · intro p
    rw [u.2.1 p]
    apply exists_congr
    intro f
    apply exists_congr
    intro z
    constructor
    · rintro ⟨l,k,e⟩
      exact ⟨live_shift t hb hy hx eq.2 l,(high z l.2.1).mp k,e⟩
    rintro ⟨l,k,e⟩
    exact ⟨live_shift t hb hx hy eq.1 l,(high z l.2.1).mpr k,e⟩
  intro f z l k
  exact u.2.2 _ _ (live_shift t hb hx hy eq.1 l) ((high z l.2.1).mpr k)

theorem realization (r : P.Laws w) (ok : P.ok x h) (u : P.Built d w x h a) :
    P.represents w x h a := by
  refine ⟨u.1,?_⟩
  intro f y l
  by_cases high : leq w y x
  · rw [jump,ite_eq_left high,r.still ok l high]
    exact u.1.trans (r.peer ok l.2.1 ⟨live_le t hb (r.legal ok).1 l,high⟩).2.symm
  exact (P.future d u l high).2.1

theorem composition (r : P.Laws w) (ok : P.ok x h) (u : P.Built d w x h a)
    (l : Live w f x y) (m : Live w g y z) (act : k ∈ actions w) (c : Composite w f g k) :
    jump w g y z (jump w f x y a) = jump w k x z a := by
  have hx := (r.legal ok).1
  have endp := comp_live t hb hx l m act c
  have law := r.compose ok l m act c
  by_cases yx : leq w y x
  · have xy := live_le t hb hx l
    have uy := P.peer d t hb r ok u l.2.1 ⟨xy,yx⟩
    have eq : jump w f x y a = a := by rw [jump,ite_eq_left yx]
    rw [eq]
    rw [r.still ok l yx] at law
    by_cases zx : leq w z x
    · have zy := before_trans t m.2.1 hx l.2.1 zx xy
      rw [jump,jump,ite_eq_left zy,ite_eq_left zx]
    have zy : ¬leq w z y := fun h => zx (before_trans t m.2.1 l.2.1 hx h yx)
    rw [P.answer d uy m zy,P.answer d u endp zx,law]
  have zx : ¬leq w z x := fun h =>
    yx (before_trans t l.2.1 m.2.1 hx (live_le t hb l.2.1 m) h)
  have step := P.good_jump d t hb r (r.image ok l) (P.future d u l yx) m
  rw [law] at step
  exact P.unique d t hb step (P.future d u endp zx)

theorem safe (r : P.Laws w) (ok : P.ok x h) (u : P.Built d w x h a) :
    Safe w (d.prior w x a) x a := by
  refine ⟨?_,?_,?_,fun _ _ _ _ _ => P.composition d t hb r ok u⟩
  · intro f y l high
    have lt : Earlier w (key ⟪y,jump w f x y a⟫) (key ⟪x,a⟫) := by
      left
      simpa only [key,pi₁_pair] using high
    exact (d.prior_iff t (P.legal d r ok u) lt).mpr (P.future d u l high).1
  · intro p
    rw [u.2.1 p]
    apply exists_congr
    intro f
    apply exists_congr
    intro y
    apply and_congr_right
    intro l
    apply and_congr_right
    intro high
    rw [P.answer d u l high]
  intro f y l fix
  by_cases high : leq w y x
  · rw [jump,jump,ite_eq_left high,ite_eq_left high]
  have id := live_unit t hb (r.legal ok).1 l
  rw [P.answer d u l high,P.answer d u id high,r.fixed ok l fix]

end Source

end Cardinals.Triples.Code.Internal.LabelsPA
end
