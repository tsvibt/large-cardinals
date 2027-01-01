module
public import Replay.Game

@[expose] public section

/-! The determinacy input and the game played after the public bits. -/
set_option autoImplicit false
namespace Replay

/-- Truth in A's polarity. `turn` is the owner of the next word. -/
def Alt {W : Type} : ℕ → Bool → (List W → Prop) → Prop
  | 0, _, P => P []
  | l+1, t, P => if t then ∃ z, Alt l (!t) (fun zs => P (z :: zs))
                 else ∀ z, Alt l (!t) (fun zs => P (z :: zs))

def Holds {W : Type} (l : ℕ) (t a : Bool) (P : List W → Prop) : Prop :=
  Alt l t P ↔ a = true

theorem holds_step {W : Type} {l : ℕ} {t a : Bool} {P : List W → Prop} :
    Holds (l+1) t a P ↔
      if t = a then ∃ z, Holds l (!t) a (fun zs => P (z :: zs))
      else ∀ z, Holds l (!t) a (fun zs => P (z :: zs)) := by
  cases t <;> cases a <;> simp [Holds, Alt]

/-- Change the domain of word quantification by a surjection. -/
theorem alt_map {W V : Type} {f : W → V} (hf : Function.Surjective f)
    (l : ℕ) (t : Bool) (P : List W → Prop) (D : List V → Prop)
    (h : ∀ zs, P zs ↔ D (zs.map f)) : Alt l t P ↔ Alt l t D := by
  induction l generalizing t P D with
  | zero => exact h []
  | succ l ih =>
    have step (z : W) : Alt l (!t) (fun zs => P (z :: zs)) ↔
        Alt l (!t) (fun zs => D (f z :: zs)) :=
      ih _ _ _ fun zs => h (z :: zs)
    rw [Alt, Alt]
    split
    · constructor
      · rintro ⟨z,hz⟩
        exact ⟨f z, (step z).mp hz⟩
      · rintro ⟨v,hv⟩
        obtain ⟨z,rfl⟩ := hf v
        exact ⟨z, (step z).mpr hv⟩
    · constructor
      · intro hall v
        obtain ⟨z,rfl⟩ := hf v
        exact (step z).mp (hall z)
      · exact fun hall z => (step z).mpr (hall _)

structure Strategy where
  side : Bool
  act : (j : ℕ) → Word (obs side j) → Bool

def initial (w : Stream) (l : ℕ) : Word l := fun i => w i.val

def Strategy.reply (p : Strategy) (w : Stream) : Stream :=
  fun j => p.act j (initial w _)

def Strategy.restrict (p : Strategy) (n : ℕ) : Policy n :=
  ⟨p.side, fun j => p.act j.val⟩

def Recurs (w : Stream) : Prop := ∀ a, ∃ j, a ≤ j ∧ w j = true

abbrev InfiniteTable (d : ℕ) := (j : ℕ) → Label d (j+1)

def readTable {d : ℕ} (P : InfiniteTable d) (x y : Stream) (zs : List Stream) :
    Stream := fun j => P j (initial x _) (initial y _)
      (fun i => initial (zs.getD i.val (fun _ => false)) _)

def payoff {d : ℕ} (P : InfiniteTable d) (x y : Stream) : Prop :=
  Alt d true fun zs => Recurs (readTable P x y zs)

def Determines (D : Stream → Stream → Prop) : Prop :=
  ∃ p : Strategy, ∀ w,
    (if p.side then D (p.reply w) w else D w (p.reply w)) ↔ p.side = true

/-- The only external game assumption used in the upper bound at depth d. -/
def Det (d : ℕ) : Prop := ∀ P : InfiniteTable d, Determines (payoff P)

/-- Projective pointclass on public pairs with a finite environment of
extra real tracks. Basic tests can read a common finite prefix of each track.
The environment has fixed length along each application of projection. -/
abbrev Predicate := Stream → Stream → List Stream → Prop

inductive BorelBase : Predicate → Prop
  | cylinder (l : ℕ) (B : Word l → Word l → List (Word l) → Prop) :
      BorelBase (fun x y zs => B (initial x l) (initial y l)
        (zs.map fun z => initial z l))
  | neg {P : Predicate} : BorelBase P → BorelBase (fun x y zs => ¬ P x y zs)
  | union (P : ℕ → Predicate) (h : ∀ i, BorelBase (P i)) :
      BorelBase (fun x y zs => ∃ i, P i x y zs)

inductive Projective : Predicate → Prop
  | base {P : Predicate} : BorelBase P → Projective P
  | neg {P : Predicate} : Projective P → Projective (fun x y zs => ¬ P x y zs)
  | proj {P : Predicate} :
      Projective P → Projective (fun x y zs => ∃ z, P x y (zs ++ [z]))

def PD : Prop := ∀ P : Predicate, Projective P → Determines (fun x y => P x y [])

theorem getD_map {X Y : Type} (f : X → Y) (xs : List X) (i : ℕ) (x : X) :
    (xs.map f).getD i (f x) = f (xs.getD i x) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem borel_flash {d : ℕ} (P : InfiniteTable d) :
    BorelBase (fun x y zs => Recurs (readTable P x y zs)) := by
  let E : ℕ → ℕ → Predicate := fun a j x y zs => a ≤ j ∧ readTable P x y zs j = true
  have single (a j : ℕ) : BorelBase (E a j) := by
    let B := fun (x y : Word (j+1)) (zs : List (Word (j+1))) =>
      a ≤ j ∧ P j x y (fun i => zs.getD i.val (initial (fun _ => false) (j+1))) = true
    have eq : E a j = fun x y zs => B (initial x _) (initial y _)
        (zs.map fun z => initial z (j+1)) := by
      funext x y zs
      simp only [B, E, readTable, getD_map (fun z => initial z (j+1))]
    rw [eq]
    exact .cylinder _ B
  have h := BorelBase.neg (BorelBase.union _ (fun a =>
    BorelBase.neg (BorelBase.union (E a) (single a))))
  simpa only [E, Recurs, not_exists, not_forall, not_not] using h

theorem projective_alt (P : Predicate) (h : Projective P) (l : ℕ) (t : Bool) :
    Projective (fun x y zs => Alt l t (fun us => P x y (zs ++ us))) := by
  induction l generalizing t with
  | zero => simpa only [Alt, List.append_nil] using h
  | succ l ih =>
    cases t
    · have h' := (ih true).neg.proj.neg
      simpa only [Alt, Bool.not_false, Bool.false_eq_true, ↓reduceIte, not_exists,
        not_not, List.append_assoc, List.cons_append, List.nil_append] using h'
    · have h' := (ih false).proj
      simpa only [Alt, Bool.not_true, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append] using h'

theorem det_of_PD (pd : PD) (d : ℕ) : Det d := by
  intro P
  exact pd _ (projective_alt _ (.base (borel_flash P)) d true)

end Replay
