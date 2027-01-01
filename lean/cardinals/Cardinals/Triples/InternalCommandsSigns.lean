module

public import Cardinals.Triples.InternalCommandsBottom

/-!
# Signed command constructors

These are the two reversals in each logical constructor of the
two-copies argument. The comparison on labels must persist at slots.
Atomic readings must have the stated monotonicity. No complementarity
or eventual decision of the readings is assumed by these proofs.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l i j k r S U W D X B n w a : V}
    {t : Valid q g e s} {b x y z : Labels s}

variable {L K : Slots t b}

/-- A comparison of admitted tuple codes which is preserved at every
common slot. Only persistence, without reflexivity or transitivity, is
needed for the two-reversal calculation. -/
structure Comparison (L : Slots t b) where
  rel : V → V → V → Prop
  move : ∀ (f : Action t b) (x y : Labels s) (a d : V),
    L.valid x a → L.valid x d → rel x a d → t.table.le (f.fn x) y → y ≠ t.table.e →
      rel y (L.push f x y a) (L.push f x y d)

namespace Comparison

def reverse (R : Comparison L) : Comparison L where
  rel x a d := R.rel x d a
  move f x y a d ha hd rel xy vy := R.move f x y d a hd ha rel xy vy

/-- Hold the newly bound tuple fixed when comparing free arguments. -/
def lift (R : Comparison L) (K : Slots t b) : Comparison (L.prod K) where
  rel x a d := R.rel x (π₁ a) (π₁ d) ∧ π₂ a = π₂ d
  move f x y a d ha hd rel xy vy := by
    simp only [Slots.push,Slots.prod,pi₁_pair,pi₂_pair,rel.2,and_true]
    exact R.move f x y _ _ ha.1 hd.1 rel.1 xy vy

end Comparison

variable {R : Comparison L}

def RankTest.Increasing (A : RankTest L r) (R : Comparison L) : Prop :=
  ∀ ⦃S a d⦄, Column t r S → L.valid (point t S 0) a → L.valid (point t S 0) d →
    R.rel (point t S 0) a d → A.holds S a → A.holds S d

def Premises.Increasing (P : Premises L r) (R : Comparison L) : Prop :=
  ∀ ⦃S a d z⦄, Column t r S → L.valid (point t S 0) a → L.valid (point t S 0) d →
    R.rel (point t S 0) a d → P.sat S a z → P.sat S d z

theorem Premises.Increasing.command {P : Premises L r} (h : P.Increasing R) :
    P.command.Increasing R.reverse := by
  intro S a d _ ha hd rel yes bad
  obtain ⟨f,U,z,c,move,sat⟩ := bad
  have xy := (move 0 zero_le).1
  have r' := R.move f (point t S 0) (point t U 0) d a hd ha rel xy c.start
  exact yes ⟨f,U,z,c,move,h (c.truncate (lt_add_one r).le)
    (L.push_valid f hd xy c.start) (L.push_valid f ha xy c.start) r' sat⟩

namespace RankTest.Increasing

variable {A C : RankTest L r}

theorem both (h : A.Increasing R) (k : C.Increasing R) : (A.both C).Increasing R :=
  fun _ _ _ c ha hd rel yes => ⟨h c ha hd rel yes.1,k c ha hd rel yes.2⟩

theorem raise (h : A.Increasing R) (ri : r ≤ i) : (A.raise ri).Increasing R :=
  fun _ _ _ c ha hd rel yes => h (c.truncate ri) ha hd rel yes

theorem reject (h : A.Increasing R) : A.K.Increasing R.reverse := by
  apply Premises.Increasing.command
  intro S a d _ c ha hd rel yes
  exact h c ha hd rel yes

theorem bind {A : RankTest (L.prod K) r} (h : A.Increasing (R.lift K)) :
    (Premises.bind A).Increasing R := by
  intro S a d z c ha hd rel sat
  refine ⟨sat.1,h c ((L.prod_valid K _ a z).mpr ⟨ha,sat.1⟩)
    ((L.prod_valid K _ d z).mpr ⟨hd,sat.1⟩) ?_ sat.2⟩
  exact ⟨by simpa only [pi₁_pair] using rel, by simp only [pi₂_pair]⟩

theorem bind_reverse {A : RankTest (L.prod K) r}
    (h : A.Increasing (R.lift K).reverse) : (Premises.bind A).Increasing R.reverse := by
  intro S a d z c ha hd rel sat
  refine ⟨sat.1,h c ((L.prod_valid K _ a z).mpr ⟨ha,sat.1⟩)
    ((L.prod_valid K _ d z).mpr ⟨hd,sat.1⟩) ?_ sat.2⟩
  exact ⟨by simpa only [pi₁_pair,Comparison.reverse] using rel, by simp only [pi₂_pair]⟩

end RankTest.Increasing

/-- Two rank tests attached to a formula. They need not be complementary
at each column. -/
structure Signs (L : Slots t b) (r : V) where
  pos : RankTest L r
  neg : RankTest L r

namespace Signs

def Increasing (A : Signs L r) (R : Comparison L) : Prop :=
  A.pos.Increasing R ∧ A.neg.Increasing R

def flip (A : Signs L r) : Signs L r := ⟨A.neg,A.pos⟩

def raise (A : Signs L r) (ri : r ≤ i) : Signs L i :=
  ⟨A.pos.raise ri,A.neg.raise ri⟩

/-- Positive conjunction uses double rejection of the joint premises.
The negative sign denies simultaneous rejections of the opposite signs. -/
def conj (A C : Signs L r) : Signs L (r+1+1) :=
  ⟨(A.pos.both C.pos).K.K, (A.neg.K.both C.neg.K).K⟩

/-- The qualification test is evaluated on the enlarged environment. -/
def existential (A : Signs (L.prod K) r) (G : RankTest (L.prod K) r) : Signs L (r+1+1) :=
  ⟨(Premises.bind (G.both A.pos)).command.K,
    (Premises.bind ((G.raise (lt_add_one r).le).both A.neg.K)).command⟩

/-- Guard by the eligibility of the input cells. -/
def guarded (A : Signs L r) (E : RankTest L r) : Signs L (r+1+1) :=
  ⟨(E.both A.pos).K.K, ((E.raise (lt_add_one r).le).both A.neg.K).K⟩

namespace Increasing
variable {A C : Signs L r}

theorem flip (h : A.Increasing R) : A.flip.Increasing R := ⟨h.2,h.1⟩

theorem raise (h : A.Increasing R) (ri : r ≤ i) : (A.raise ri).Increasing R :=
  ⟨h.1.raise ri,h.2.raise ri⟩

theorem conj (h : A.Increasing R) (k : C.Increasing R) : (A.conj C).Increasing R :=
  ⟨(h.1.both k.1).reject.reject,(h.2.reject.both k.2.reject).reject⟩

theorem existential {A : Signs (L.prod K) r} {G : RankTest (L.prod K) r}
    (h : A.Increasing (R.lift K)) (g : G.Increasing (R.lift K))
    (back : G.Increasing (R.lift K).reverse) : (A.existential G).Increasing R :=
  ⟨(g.both h.1).bind.command.reject,
    ((back.raise (lt_add_one r).le).both h.2.reject).bind_reverse.command⟩

theorem guarded {E : RankTest L r} (h : A.Increasing R) (e : E.Increasing R)
    (back : E.Increasing R.reverse) : (A.guarded E).Increasing R :=
  ⟨(e.both h.1).reject.reject,((back.raise (lt_add_one r).le).both h.2.reject).reject⟩

end Increasing
end Signs

end Cardinals.Triples.Code.Internal
end
