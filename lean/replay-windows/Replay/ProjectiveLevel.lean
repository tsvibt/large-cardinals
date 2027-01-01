module
public import Replay.Homogeneous
public import Replay.Upper

@[expose] public section

/-! Count the real quantifiers without adding a level for a change of
winner. Move the first player to the second seat with one dummy bit. -/
set_option autoImplicit false
namespace Replay.Hom

def dropBit (x : Stream) : Stream := fun n => x (n+1)
def padBit (y : Stream) : Stream
  | 0 => false
  | n+1 => y n

def dual (D : Stream → Stream → Prop) : Stream → Stream → Prop :=
  fun x y => ¬D y (dropBit x)

theorem determines_of_dual {D : Stream → Stream → Prop}
    (h : Determines (dual D)) : Determines D := by
  apply (determines_iff D).mpr
  rcases (determines_iff _).mp h with ⟨r,hc,hw⟩|⟨r,hc,hw⟩
  · right
    exact ⟨fun x => dropBit (r x),fun x y n he => hc x y (n+1) he,hw⟩
  left
  refine ⟨fun y => r (padBit y),?_,fun y => Classical.byContradiction (hw (padBit y))⟩
  intro x y n he
  apply hc
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact he i (Nat.lt_of_succ_lt_succ hi)

/-- Applying the delay to a cylinder costs at most one bit on every
track. In particular it does not cost a word quantifier. -/
def front (n : ℕ) (w : Word (n+1)) : Word n :=
  fun i => w ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩

def back (n : ℕ) (w : Word (n+1)) : Word n :=
  fun i => w ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩

theorem delayed_base {P : Predicate} (h : BorelBase P) :
    BorelBase (fun x y zs => P y (dropBit x) zs) := by
  induction h with
  | cylinder n B =>
    let C := fun (x y : Word (n+1)) (ws : List (Word (n+1))) =>
      B (front n y) (back n x) (ws.map (front n))
    have e (zs : List Stream) :
        (zs.map (fun z => initial z (n+1))).map (front n) =
          zs.map (fun z => initial z n) := by
      exact List.map_map
    have eq : (fun (x y : Stream) (zs : List Stream) =>
        B (initial y n) (initial (dropBit x) n) (zs.map (fun z => initial z n))) =
        (fun x y zs => C (initial x (n+1)) (initial y (n+1))
          (zs.map (fun z => initial z (n+1)))) := by
      funext x y zs
      exact congrArg (B (initial y n) (initial (dropBit x) n)) (e zs).symm
    exact (congrArg BorelBase eq).mpr (BorelBase.cylinder (n+1) C)
  | neg _ ih => exact .neg ih
  | union F _ ih => exact .union (fun i x y zs => F i y (dropBit x) zs) ih

/-- Π-level counting, with Borel at level zero. A step complements a
single real projection. The extra tracks are a fixed finite tuple at
each use, so no coding of a variable-length tuple in the payoff is needed. -/
def coProj (P : Predicate) : Predicate := fun x y zs => ¬∃ z, P x y (zs ++ [z])

inductive PiLevel : ℕ → Predicate → Prop
  | base {P : Predicate} : BorelBase P → PiLevel 0 P
  | step {P : Predicate} {n : ℕ} : PiLevel n P → PiLevel (n+1) (coProj P)

def signed (l : ℕ) (t : Bool) (P : Predicate) : Predicate :=
  fun x y zs => (Alt l t (fun us => P x y (zs ++ us)) ↔ t = false)

theorem signed_step (l : ℕ) (t : Bool) (P : Predicate) :
    signed (l+1) t P = coProj (signed l (!t) P) := by
  funext x y zs
  apply propext
  cases t <;> simp [signed,coProj,Alt,List.append_assoc]

theorem level {P : Predicate} (h : BorelBase P) (l : ℕ) (t : Bool) :
    PiLevel l (signed l t P) := by
  induction l generalizing t with
  | zero =>
    cases t
    · have e : signed 0 false P = P := by
        funext x y zs
        simp [signed,Alt]
      rw [e]
      exact .base h
    · have e : signed 0 true P = (fun x y zs => ¬P x y zs) := by
        funext x y zs
        simp [signed,Alt]
      rw [e]
      exact .base h.neg
  | succ l ih =>
    rw [signed_step]
    exact .step (ih _)

theorem dual_level {d : ℕ} (P : InfiniteTable d) :
    ∃ F, PiLevel d F ∧ (fun x y => F x y []) = dual (payoff P) := by
  refine ⟨_,level (delayed_base (borel_flash P)) d true,?_⟩
  funext x y
  simp [signed,dual,payoff]


/-- The representation conclusion of Martin's Theorem 8.2.9, restricted
to the bit tree. No strategy or determinacy predicate in this input. -/
def TreesAt (d : ℕ) : Prop :=
  ∀ F, PiLevel d F → Represented (fun x y => F x y [])

theorem det_of_trees {d : ℕ} (h : TreesAt d) : Det d := by
  intro P
  obtain ⟨F,hF,e⟩ := dual_level P
  apply determines_of_dual
  rw [← e]
  exact (h F hF).determined

theorem fixed_of_trees {d : ℕ} (h : TreesAt d) : Qd d ∧ RWd d :=
  fixed_upper (det_of_trees h)

theorem diagonal_of_trees (h : ∀ n, TreesAt (n+1)) : Q ∧ RW := by
  have q : Q := by
    intro k hk
    cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ n => exact (fixed_of_trees (h n)).1 (n+1) hk
  exact ⟨q,RW_of_Q q⟩

end Replay.Hom
