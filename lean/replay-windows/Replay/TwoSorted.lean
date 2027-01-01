module
public import Replay.Prenex
public import Replay.Atoms

@[expose] public section

/-! Lowering a two-sorted relational language to the single word sort.
Number variables and set variables have separate de Bruijn indices.
A number is the least marked position of a word, with default zero.
All numerical parameters admit singleton representatives, including
nonstandard parameters. A number binder may range over every word since
its body uses only the decoded number. -/
set_option autoImplicit false
namespace Replay.Logic

inductive Two where
  | isZero (x : ℕ)
  | succ (x y : ℕ)
  | plus (x y z : ℕ)
  | times (x y z : ℕ)
  | power (x y : ℕ)
  | bit (x y : ℕ)
  | eq (x y : ℕ)
  | lt (x y : ℕ)
  | mem (x X : ℕ)
  | neg (p : Two)
  | conj (p q : Two)
  | exNum (p : Two)
  | exSet (p : Two)

namespace Two
open Replay.Product Replay.Product.Family
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

/-- Number equalities are equalities in the cut. Set membership reads
the corresponding bit. Out-of-range free variables use zero or the
empty set, so arbitrary finite parameter lists are allowed. -/
def eval (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) : Prop :=
  let u := fun i => nums.getD i (beginning hc)
  let v := fun i => sets.getD i (silent I)
  match f with
  | .isZero x => u x = beginning hc
  | .succ x y => nextTime h.toRich hc (u x) = u y
  | .plus x y z => addTime h hc (u x) (u y) = u z
  | .times x y z => mulTime h hc (u x) (u y) = u z
  | .power x y => powTime hc (u x) = u y
  | .bit x y => numBit (u x).val (u y).val = true
  | .eq x y => u x = u y
  | .lt x y => u x < u y
  | .mem x X => (v X).val (u x) = true
  | .neg p => ¬ p.eval h hc nums sets
  | .conj p q => p.eval h hc nums sets ∧ q.eval h hc nums sets
  | .exNum p => ∃ x, p.eval h hc (x :: nums) sets
  | .exSet p => ∃ X, p.eval h hc nums (X :: sets)

def imp (p q : Two) : Two := (p.conj q.neg).neg
def both (p q : Two) : Two := (p.imp q).conj (q.imp p)
def allNum (p : Two) : Two := p.neg.exNum.neg
def allSet (p : Two) : Two := p.neg.exSet.neg

/-- Extensional set equality is a derived formula. -/
def setEq (X Y : ℕ) : Two := allNum ((mem 0 X).both (mem 0 Y))

theorem setEq_eval (X Y : ℕ) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) :
    (setEq X Y).eval h hc nums sets ↔ sets.getD X (silent I) = sets.getD Y (silent I) := by
  simp only [setEq,allNum,both,imp,eval,List.getD_cons_zero,not_exists,not_not]
  simp only [not_and,not_not]
  constructor
  · intro he
    apply Subtype.ext
    funext n
    exact Bool.eq_iff_iff.mpr ⟨(he n).1,(he n).2⟩
  · intro he
    rw [he]
    exact fun n => ⟨id,id⟩

/-- Push a variable from the other sort past a fresh word binder. -/
def bump (ρ : ℕ → ℕ) (i : ℕ) := ρ i + 1

def lowerWith : Two → (ℕ → ℕ) → (ℕ → ℕ) → Formula Relation
  | .isZero x, ρ, _ => .atom .isZero [ρ x]
  | .succ x y, ρ, _ => .atom .succ [ρ x,ρ y]
  | .plus x y z, ρ, _ => .atom .plus [ρ x,ρ y,ρ z]
  | .times x y z, ρ, _ => .atom .times [ρ x,ρ y,ρ z]
  | .power x y, ρ, _ => .atom .power [ρ x,ρ y]
  | .bit x y, ρ, _ => .atom .bit [ρ x,ρ y]
  | .eq x y, ρ, _ => .atom .eq [ρ x,ρ y]
  | .lt x y, ρ, _ => .atom .lt [ρ x,ρ y]
  | .mem x X, ρ, σ => .atom .mem [ρ x,σ X]
  | .neg p, ρ, σ => .neg (p.lowerWith ρ σ)
  | .conj p q, ρ, σ => .conj (p.lowerWith ρ σ) (q.lowerWith ρ σ)
  | .exNum p, ρ, σ => .ex (p.lowerWith (Formula.liftIndex ρ) (bump σ))
  | .exSet p, ρ, σ => .ex (p.lowerWith (bump ρ) (Formula.liftIndex σ))

/-- Variable placement may be arbitrary, provided it decodes correctly. -/
theorem lowerWith_eval (f : Two) (ρ σ : ℕ → ℕ) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets env : List (Domain I))
    (hn : ∀ i, decode h.toRich hc (env.getD (ρ i) (silent I)) = nums.getD i (beginning hc))
    (hs : ∀ i, env.getD (σ i) (silent I) = sets.getD i (silent I)) :
    (f.lowerWith ρ σ).eval (meaning h hc) (silent I) env ↔ f.eval h hc nums sets := by
  induction f generalizing ρ σ nums sets env with
  | isZero | succ | plus | times | power | bit | eq | lt | mem =>
    simp only [lowerWith,Formula.eval,eval,meaning,List.map_cons,List.map_nil,
      List.getD_cons_zero,List.getD_cons_succ,hn,hs]
  | neg p ih => exact not_congr (ih _ _ _ _ _ hn hs)
  | conj p q ih jh => exact and_congr (ih _ _ _ _ _ hn hs) (jh _ _ _ _ _ hn hs)
  | exNum p ih =>
    have aux (v : Domain I) :
        (p.lowerWith (Formula.liftIndex ρ) (bump σ)).eval (meaning h hc) (silent I) (v :: env) ↔
          p.eval h hc (decode h.toRich hc v :: nums) sets := by
      apply ih
      · intro i
        cases i with
        | zero => rfl
        | succ i => exact hn i
      · exact hs
    rw [lowerWith,Formula.eval,eval]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨_,(aux v).mp hv⟩
    · rintro ⟨x,hx⟩
      exact ⟨ask x,(aux _).mpr (by rwa [decode_ask])⟩
  | exSet p ih =>
    rw [lowerWith,Formula.eval,eval]
    apply exists_congr
    intro v
    apply ih
    · exact hn
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact hs i

/-- Place parameter pairs at consecutive positions. Fill missing partners
with the silent word, which represents both zero and the empty set. -/
def pack (I : G.Tick → Prop) : List (Subtype I) → List (Domain I) → List (Domain I)
  | [], [] => []
  | x :: xs, [] => ask x :: silent I :: pack I xs []
  | [], y :: ys => silent I :: y :: pack I [] ys
  | x :: xs, y :: ys => ask x :: y :: pack I xs ys
termination_by nums sets => nums.length + sets.length

def numSlot (i : ℕ) := 2*i
def setSlot (i : ℕ) := 2*i+1

theorem pack_eval (h : Arithmetic G) (hc : G.Cut I) (nums : List (Subtype I))
    (sets : List (Domain I)) (i : ℕ) :
    decode h.toRich hc ((pack I nums sets).getD (numSlot i) (silent I)) =
      nums.getD i (beginning hc) ∧
    (pack I nums sets).getD (setSlot i) (silent I) = sets.getD i (silent I) := by
  have hz : decode h.toRich hc (silent I) = beginning hc :=
    decode_empty h.toRich hc (by simp [silent_spec])
  induction i generalizing nums sets with
  | zero =>
    cases nums <;> cases sets <;>
      simp [numSlot,setSlot,pack,decode_ask,hz]
  | succ i ih =>
    have hn : numSlot (i+1) = numSlot i + 2 := by unfold numSlot; omega
    have hs : setSlot (i+1) = setSlot i + 2 := by unfold setSlot; omega
    rw [hn,hs]
    cases nums <;> cases sets <;>
      simp only [pack,List.getD_cons_succ,List.getD_nil,hz, and_self] <;>
      exact ih _ _

def lower (f : Two) := f.lowerWith numSlot setSlot

def payoff (f : Two) :=
  f.lowerWith (bump (bump numSlot)) (Formula.liftIndex (Formula.liftIndex setSlot))

def unary (f : Two) := f.lowerWith (Formula.liftIndex numSlot) (bump setSlot)

theorem lower_eval (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) :
    f.lower.eval (meaning h hc) (silent I) (pack I nums sets) ↔ f.eval h hc nums sets :=
  f.lowerWith_eval _ _ h hc nums sets _ (fun i => (pack_eval h hc nums sets i).1)
    (fun i => (pack_eval h hc nums sets i).2)

theorem payoff_eval (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) (x y : Domain I) :
    f.payoff.eval (meaning h hc) (silent I) (x :: y :: pack I nums sets) ↔
    f.eval h hc nums (x :: y :: sets) := by
  apply f.lowerWith_eval
  · exact fun i => (pack_eval h hc nums sets i).1
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 => exact (pack_eval h hc nums sets i).2

theorem unary_eval (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) (x : Subtype I) :
    f.unary.eval (meaning h hc) (silent I) (ask x :: pack I nums sets) ↔
    f.eval h hc (x :: nums) sets := by
  apply f.lowerWith_eval
  · intro i
    cases i with
    | zero => exact decode_ask h.toRich hc x
    | succ i => exact (pack_eval h hc nums sets i).1
  · exact fun i => (pack_eval h hc nums sets i).2

/-- The depth estimate is independent of the placement of the free
variables, of their parameter values, and of the resulting cut. -/
def depth : Two → ℕ
  | .neg p => p.depth
  | .conj p q => p.depth + q.depth
  | .exNum p | .exSet p => p.depth + 2
  | _ => 0

@[simp] theorem depth_lowerWith (f : Two) (ρ σ : ℕ → ℕ) :
    (f.lowerWith ρ σ).depth = f.depth := by
  induction f generalizing ρ σ <;> simp_all [depth,lowerWith,Formula.depth]

@[simp] theorem depth_lower (f : Two) : f.lower.depth = f.depth := depth_lowerWith _ _ _
@[simp] theorem depth_payoff (f : Two) : f.payoff.depth = f.depth := depth_lowerWith _ _ _
@[simp] theorem depth_unary (f : Two) : f.unary.depth = f.depth := depth_lowerWith _ _ _

end
end Two
end Replay.Logic
