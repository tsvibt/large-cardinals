module

public import Cardinals.Triples.SignRecords
public import Cardinals.Triples.SelectionLogic

/-!
# Local instructions for a sign computation

An instruction is checked against earlier entries. Tuple domains and
qualifications may vary, so a quantified body can be checked on a product
domain. Rejection uses the rank of the corresponding test, including
any deliberate padding. All costs are internal PA values.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Signs
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h i r m k T W a : V} {t : Valid q g e s}
    {L K : Slots t (point t B H)} {D X : RankTest L h}
    {A C : Signs L r} {P : RankTest L r} {N : RankTest L (r+1)}

/-- Data read from one line of the finite computation. -/
structure Entry (t : Valid q g e s) (B H h : V) where
  domain : Slots t (point t B H)
  context : RankTest domain h
  rank : V
  answer : Signs domain rank
  cost : V

def entry (D : RankTest L h) (A : Signs L r) (m : V) : Entry t B H h :=
  ⟨L,D,r,A,m⟩

def Entry.correct (u : Entry t B H h) := Safe u.context u.answer u.cost

/-- These are local equalities of tests, never assumptions of
correctness of an earlier line. The two exceptional leaf checks are
exactly the local filters on a signed reading. -/
inductive Instruction (earlier : Entry t B H h → Prop) : Entry t B H h → Prop where
  | atom {L : Slots t (point t B H)} {D : RankTest L h} {r : V} {A : Signs L r}
      (rh : r < h)
      (answers : ∀ ⦃U u⦄, Available t H h B U → L.valid (point t U 0) u →
        D.holds U u → (A.neg.holds U u ↔ ¬A.pos.holds U u)) :
      Instruction earlier (entry D A 0)
  | reading {L : Slots t (point t B H)} {D : RankTest L h} {r : V} {A : Signs L r}
      (hit : Stops D (A.pos.both A.neg) (0+1))
      (miss : Stops D (A.pos.K.both A.neg.K) 0) :
      Instruction earlier (entry D A (0+1))
  | swap {L : Slots t (point t B H)} {D : RankTest L h} {r m : V} {A : Signs L r}
      (prev : earlier (entry D A m)) : Instruction earlier (entry D A.flip m)
  | budget {L : Slots t (point t B H)} {D : RankTest L h} {r m k : V} {A : Signs L r}
      (prev : earlier (entry D A m)) (enough : m ≤ k) :
      Instruction earlier (entry D A k)
  | pad {L : Slots t (point t B H)} {D : RankTest L h} {r i m : V} {A : Signs L r}
      (prev : earlier (entry D A m)) (ri : r ≤ i) (ih : i < h) :
      Instruction earlier (entry D (A.raise ri) (0+1+m))
  | join {L : Slots t (point t B H)} {D : RankTest L h} {r m : V} {A C : Signs L r}
      (left : earlier (entry D A m)) (right : earlier (entry D C m)) (high : r+1+1 < h) :
      Instruction earlier (entry D (A.conj C) (binary m))
  | guard {L : Slots t (point t B H)} {D : RankTest L h} {r m : V}
      {A : Signs L r} {G : RankTest L r} (high : r+1+1 < h)
      (prev : earlier (entry (D.both (G.raise ((lt_add_one r).le.trans
        ((lt_add_one (r+1)).le.trans high.le)))) A m)) :
      Instruction earlier (entry D (A.guarded G) (unary m))
  | bind {L K : Slots t (point t B H)} {D : RankTest L h} {r m : V}
      {A : Signs (L.prod K) r} {G : RankTest (L.prod K) r} (high : r+1+1 < h)
      (prev : earlier (entry ((D.left K).both (G.raise ((lt_add_one r).le.trans
        ((lt_add_one (r+1)).le.trans high.le)))) A m)) :
      Instruction earlier (entry D (A.existential G) (unary m))

theorem Instruction.check {earlier : Entry t B H h → Prop} {u : Entry t B H h}
    (row : Instruction earlier u) (base : Column t H B)
    (ih : ∀ {v}, earlier v → v.correct) : u.correct := by
  cases row with
  | atom rh answers => exact literal rh answers
  | reading hit miss => exact of_filters hit miss
  | swap prev => exact Safe.flip (ih prev)
  | @budget L D r m k A prev enough =>
    exact Safe.weaken (D := D) (A := A) (m := m) (k := k) (ih prev) enough
  | pad prev ri hi => exact Safe.pad (ih prev) base ri hi
  | join left right high => exact Safe.conj (ih left) (ih right) base high
  | guard high prev => exact Safe.guarded base high (ih prev)
  | bind high prev => exact Safe.existential base high (ih prev)

end Cardinals.Triples.Code.Internal.Signs
end
