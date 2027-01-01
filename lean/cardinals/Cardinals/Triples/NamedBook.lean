module

public import Cardinals.Triples.NamedTokens

/-!
# Matching arithmetic requirements to persistent named signs
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

def refs (ok : Legal N s x) : Args V s (π₁ (π₂ x)) :=
  ⟨fun _ => π₂ (π₂ x),fun _ i _ => ok.2.2 i⟩

open Classical in
def side (z : V) : Bool := if z = 0 then true else false

def demand (m : V) (ok : Legal N s x) (z : V) :=
  sign m (π₁ x) (refs ok) (side z)

def book (N m s S : V) : Condition V m s where
  holds A D b F₀ := ∀ p ∈ S, ∃ ok : Legal N s (π₁ p), (demand m ok (π₂ p)).holds A D b F₀
  carry := by
    intro M D b F₀ F₁ g go all p hp
    obtain ⟨ok,hit⟩ := all p hp
    exact ⟨ok,(demand m ok (π₂ p)).carry go hit⟩

theorem demand_iff (run : Realizes R N C A D b F₀) (ok : Legal N s x) (z : V) :
    (demand m ok z).holds A D b F₀ ↔
      ∃ q, assignment D F₀.names x q ∧ accepts b F₀.col x z q := by
  constructor
  · rintro ⟨q,sel⟩
    have hit := sel.bit run.av.edge.target
    refine ⟨q,⟨sel.ready.1.1,sel.uses⟩,?_⟩
    by_cases eq : z = 0
    · left
      exact ⟨eq,by simpa only [side,ite_eq_left eq,ite_true] using hit⟩
    right
    exact ⟨eq,by simpa only [side,ite_eq_right eq,Bool.false_eq_true,ite_false] using hit⟩
  rintro ⟨q,⟨last,used⟩,hit⟩
  have good (i) (hi : i < width D (π₁ (π₂ x))) : usable A F₀.col (item q i) := by
    rw [used i hi]
    exact run.names _ (ok.2.2 i)
  have ready : readyAt A D F₀.col (π₁ (π₂ x)) q :=
    ⟨⟨last,fun i hi => (good i hi).1⟩,fun i hi => (good i hi).2⟩
  have fit : Fit b (π₁ x) (π₁ (π₂ x)) := ok.1.trans run.bank.1.2.1.ge
  have small : rankAt b (π₁ x) < A.h :=
    (run.bank.1.2.2.2.2.1.high fit.code).trans_eq run.bank.1.2.2.1
  obtain ⟨⟨Y,out,_⟩,_⟩ := run.bank.1.2.2.2.2.2.2 _ _ ok.1 ok.2.1
  have col := run.av.edge.target.truncate small.le
  refine ⟨q,ready,used,small,Y,out,?_⟩
  rcases hit with ⟨eq,pos⟩ | ⟨ne,neg⟩
  · simp only [bitAt,pi₁_pair,pi₂_pair] at pos
    rw [side,ite_eq_left eq]
    exact (out.1.2.2.2 col ready.1).mp pos
  simp only [bitAt,pi₁_pair,pi₂_pair] at neg
  rw [side,ite_eq_right ne]
  exact (out.2.2.2.2 col ready.1).mp neg

theorem book_iff (run : Realizes R N C A D b F₀) (S : V) :
    (book N m s S).holds A D b F₀ ↔ ∀ p ∈ S, sat N s (frame D b F₀.col F₀.names) p := by
  constructor
  · intro all p hp
    obtain ⟨ok,hit⟩ := all p hp
    exact (sat_frame _ _ _ _ _ _ _).mpr ⟨ok,(demand_iff run ok _).mp hit⟩
  intro all p hp
  obtain ⟨ok,hit⟩ := (sat_frame _ _ _ _ _ _ _).mp (all p hp)
  exact ⟨ok,(demand_iff run ok _).mpr hit⟩

theorem extend (op : Open R N (C.both (book N m s S))) (ok : Legal N s x) :
    ∃ z, (z = 0 ∨ z = 1) ∧ Open R N (C.both (book N m s (insert ⟪x,z⟫ S))) := by
  obtain ⟨yes,sel⟩ := op.select_sign ok.1 ok.2.1 (refs ok)
  have tag : ∃ z : V, (z = 0 ∨ z = 1) ∧ side z = yes := by
    cases yes with
    | true => exact ⟨0,.inl rfl,by simp [side]⟩
    | false => exact ⟨1,.inr rfl,by simp [side]⟩
  obtain ⟨z,hz,rfl⟩ := tag
  refine ⟨z,hz,?_⟩
  intro h k
  obtain ⟨M,D,b,F₀,Y,run,high,path⟩ := sel h k
  refine ⟨M,D,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,
    run.names,run.seen.1.1,?_⟩,high,path⟩
  intro p hp
  rcases mem_bitInsert_iff.mp hp with rfl | old
  · rw [pi₁_pair,pi₂_pair]
    exact ⟨ok,run.seen.2⟩
  exact run.seen.1.2 p old

/-- At a common realization the two arithmetic answers cannot both
hold. The estimate only needs a future path of length at least A.h. -/
theorem incompatible (run : Realizes R N C A D b F₀) (ok : Legal N s x)
    (path : Chain A.t A.h l F₀.col Y) (long : A.h ≤ l)
    (pos : sat N s (frame D b F₀.col F₀.names) ⟪x,0⟫)
    (neg : sat N s (frame D b F₀.col F₀.names) ⟪x,1⟫) : False := by
  rw [sat_frame,pi₁_pair,pi₂_pair] at pos neg
  obtain ⟨q,L⟩ := (demand_iff run ok 0).mpr pos.2
  obtain ⟨p,H⟩ := (demand_iff run ok 1).mpr neg.2
  have same : p = q := unique _ _ _ H.ready.1.1 L.ready.1.1
    (fun i hi => (H.uses i hi).trans (L.uses i hi).symm)
  subst p
  have yes := L.bit path.source
  have no := H.bit path.source
  have fit : Fit b (π₁ x) (π₁ (π₂ x)) := ok.1.trans run.bank.1.2.1.ge
  have cheap : charge (allow b (π₁ x)) < A.h :=
    (run.bank.1.2.2.2.2.1 _ fit.code).1.trans_eq run.bank.1.2.2.1
  obtain ⟨Z,front,_⟩ := path.split_at (cheap.le.trans long)
  have law := run.bank.1.2.2.2.2.2.2 _ _ ok.1 ok.2.1
  have conflict := (law.2 _ _ q run.av front L.ready.1 L.ready.2).1
  rw [show side (0 : V) = true by simp [side]] at yes
  rw [show side (1 : V) = false by simp [side]] at no
  exact conflict ⟨yes,no⟩

end Tokens

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
