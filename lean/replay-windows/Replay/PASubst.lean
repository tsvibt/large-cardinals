module
public import Replay.ArithmeticBase

@[expose] public section

/-! The ordinary arithmetic sublanguage and simultaneous substitution.
Under either binder the newly bound index stays fixed and all terms
substituted for old indices are shifted to prevent capture. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

def PureTm : Tm Empty → Prop
  | .var _ | .zero => True
  | .next a => PureTm a
  | .add a b | .mul a b => PureTm a ∧ PureTm b
  | .param _ | .power _ | .key _ _ | .dec _ _ => False

def Pure : Fm Empty → Prop
  | .lt a b | .eq a b => PureTm a ∧ PureTm b
  | .bit .. | .same .. => False
  | .neg p | .all p | .ex p => Pure p
  | .conj p q | .imp p q => Pure p ∧ Pure q

def subTm (σ : ℕ → Tm Empty) : Tm Empty → Tm Empty
  | .var i => σ i
  | .param p => .param p
  | .zero => .zero
  | .next t => .next (subTm σ t)
  | .add t u => .add (subTm σ t) (subTm σ u)
  | .mul t u => .mul (subTm σ t) (subTm σ u)
  | .power t => .power (subTm σ t)
  | .key t u => .key (subTm σ t) (subTm σ u)
  | .dec t u => .dec (subTm σ t) (subTm σ u)

def under (σ : ℕ → Tm Empty) : ℕ → Tm Empty
  | 0 => .var 0
  | i+1 => (σ i).up

def sub (σ : ℕ → Tm Empty) : Fm Empty → Fm Empty
  | .lt a b => .lt (subTm σ a) (subTm σ b)
  | .eq a b => .eq (subTm σ a) (subTm σ b)
  | .bit b w i => .bit b (subTm σ w) (subTm σ i)
  | .same w v i j => .same (subTm σ w) (subTm σ v) (subTm σ i) (subTm σ j)
  | .neg p => .neg (sub σ p)
  | .conj p q => .conj (sub σ p) (sub σ q)
  | .imp p q => .imp (sub σ p) (sub σ q)
  | .all p => .all (sub (under σ) p)
  | .ex p => .ex (sub (under σ) p)

def rename (f : ℕ → ℕ) (p : Fm Empty) : Fm Empty := sub (fun i => .var (f i)) p

variable {t : Tm Empty} {p : Fm Empty} {σ : ℕ → Tm Empty}

theorem PureTm.up (ht : PureTm t) : PureTm t.up := by
  induction t <;> simp_all only [PureTm,Tm.up,and_self]

theorem PureTm.sub (ht : PureTm t) (hs : ∀ i, PureTm (σ i)) : PureTm (subTm σ t) := by
  induction t <;> simp_all only [PureTm,subTm,and_self]

theorem pure_under (hs : ∀ i, PureTm (σ i)) : ∀ i, PureTm (under σ i)
  | 0 => trivial
  | i+1 => (hs i).up

theorem Pure.sub (hp : Pure p) (hs : ∀ i, PureTm (σ i)) : Pure (PA.sub σ p) := by
  induction p generalizing σ with
  | lt | eq => exact ⟨hp.1.sub hs,hp.2.sub hs⟩
  | bit | same => exact hp.elim
  | neg _ ih => exact ih hp hs
  | conj _ _ ih jh | imp _ _ ih jh => exact ⟨ih hp.1 hs,jh hp.2 hs⟩
  | all _ ih | ex _ ih => exact ih hp (pure_under hs)

theorem Pure.rename (hp : Pure p) (f : ℕ → ℕ) : Pure (PA.rename f p) :=
  hp.sub (fun _ => trivial)

variable {X : Type} (A : Probe X) (a : X → X → X) (ρ : ℕ → X)

theorem raw_up (x : X) (t : Tm Empty) :
    t.up.raw A a (push x ρ) = t.raw A a ρ := by
  induction t <;> simp_all only [Tm.raw,Tm.up,push]

theorem raw_subTm (σ : ℕ → Tm Empty) (t : Tm Empty) :
    Tm.raw A a ρ (subTm σ t) = Tm.raw A a (fun i => Tm.raw A a ρ (σ i)) t := by
  induction t <;> simp_all only [subTm,Tm.raw]

theorem raw_under (σ : ℕ → Tm Empty) (x : X) :
    (fun i => Tm.raw A a (push x ρ) (under σ i)) =
      push x (fun i => Tm.raw A a ρ (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact raw_up A a ρ x (σ i)

variable [LinearOrder X]

theorem raw_sub (σ : ℕ → Tm Empty) (p : Fm Empty) :
    Fm.raw A a ρ (sub σ p) ↔ Fm.raw A a (fun i => Tm.raw A a ρ (σ i)) p := by
  induction p generalizing σ ρ with
  | all p ih | ex p ih => simp only [sub,Fm.raw,ih,raw_under]
  | _ => simp_all only [sub,Fm.raw,raw_subTm]

theorem raw_rename (f : ℕ → ℕ) (p : Fm Empty) :
    Fm.raw A a ρ (rename f p) ↔ Fm.raw A a (ρ ∘ f) p :=
  raw_sub A a ρ (fun i => .var (f i)) p

end Replay.Host.PA
