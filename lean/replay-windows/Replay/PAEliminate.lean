module
public import Replay.PASubst

@[expose] public section

/-! Replace the extra symbols of binary arithmetic by ordinary arithmetic
graphs. Every new witness is bound by an existential, with earlier
indices shifted away from the new binders. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

structure Graphs where
  power : Fm Empty
  key : Fm Empty
  dec : Fm Empty
  bit : Fm Empty
  purePower : Pure power
  pureKey : Pure key
  pureDec : Pure dec
  pureBit : Pure bit

namespace Graphs
variable {X : Type} [LinearOrder X] {R : Probe X}

structure Interprets (g : Graphs) (A : Probe X) (a : X → X → X) (B : Binary R) : Prop where
  same : A.ops = R.ops
  power : ∀ ρ, Fm.raw A a ρ g.power ↔ R.exp (ρ 0) = ρ 1
  key : ∀ ρ, Fm.raw A a ρ g.key ↔ B.key (ρ 0) (ρ 1) = ρ 2
  dec : ∀ ρ, Fm.raw A a ρ g.dec ↔ R.dec (ρ 0) (ρ 1) = ρ 2
  bit : ∀ ρ, Fm.raw A a ρ g.bit ↔ R.digit (ρ 0) (ρ 1) = true

/-- The first slot is the new value. In its defining graph skip the
first d old slots, but let the continuation see every slot. -/
def bind (d : ℕ) (p k : Fm Empty) : Fm Empty :=
  .ex (.conj (rename (push 0 (fun i => i+d+1)) p) k)

def bind₂ (d : ℕ) (p q k : Fm Empty) : Fm Empty :=
  bind d q (bind (d+1) p k)

theorem pure_bind {p k : Fm Empty} (d : ℕ) (hp : Pure p) (hk : Pure k) :
    Pure (bind d p k) := ⟨hp.rename _,hk⟩

theorem pure_bind₂ {p q k : Fm Empty} (d : ℕ) (hp : Pure p) (hq : Pure q) (hk : Pure k) :
    Pure (bind₂ d p q k) := pure_bind d hq (pure_bind (d+1) hp hk)

variable {A : Probe X} {a : X → X → X} {B : Binary R} {g : Graphs}

theorem raw_bind (ρ : ℕ → X) (d : ℕ) {p : Fm Empty} {x : X}
    (hp : ∀ y, Fm.raw A a (push y (fun i => ρ (i+d))) p ↔ y = x) (k : Fm Empty) :
    Fm.raw A a ρ (bind d p k) ↔ Fm.raw A a (push x ρ) k := by
  have e (y : X) : push y ρ ∘ push 0 (fun i => i+d+1) = push y (fun i => ρ (i+d)) := by
    funext i
    cases i <;> rfl
  simp only [bind,Fm.raw,raw_rename,e,hp,exists_eq_left]

theorem raw_bind₂ (ρ : ℕ → X) (d : ℕ) {p q : Fm Empty} {x y : X}
    (hp : ∀ z, Fm.raw A a (push z (fun i => ρ (i+d))) p ↔ z = x)
    (hq : ∀ z, Fm.raw A a (push z (fun i => ρ (i+d))) q ↔ z = y) (k : Fm Empty) :
    Fm.raw A a ρ (bind₂ d p q k) ↔ Fm.raw A a (push x (push y ρ)) k :=
  (raw_bind ρ d hq _).trans (raw_bind (push y ρ) (d+1) hp k)

/-- The result is at index zero, followed by the arguments to t. -/
def value (g : Graphs) : Tm Empty → Fm Empty
  | .var i => .eq (.var 0) (.var (i+1))
  | .param p => p.elim
  | .zero => .eq (.var 0) .zero
  | .next t => bind 1 (value g t) (.eq (.var 1) (.next (.var 0)))
  | .add t u => bind₂ 1 (value g t) (value g u) (.eq (.var 2) (.add (.var 0) (.var 1)))
  | .mul t u => bind₂ 1 (value g t) (value g u) (.eq (.var 2) (.mul (.var 0) (.var 1)))
  | .power t => bind 1 (value g t) g.power
  | .key t u => bind₂ 1 (value g t) (value g u) g.key
  | .dec t u => bind₂ 1 (value g t) (value g u) g.dec

theorem pure_value (g : Graphs) (t : Tm Empty) : Pure (g.value t) := by
  induction t with
  | var | zero => exact ⟨trivial,trivial⟩
  | param e => exact e.elim
  | next _ ih => exact pure_bind 1 ih ⟨trivial,trivial⟩
  | add _ _ ih jh | mul _ _ ih jh =>
    exact pure_bind₂ 1 ih jh ⟨trivial,trivial,trivial⟩
  | power _ ih => exact pure_bind 1 ih g.purePower
  | key _ _ ih jh => exact pure_bind₂ 1 ih jh g.pureKey
  | dec _ _ ih jh => exact pure_bind₂ 1 ih jh g.pureDec

theorem Interprets.eval_value (h : g.Interprets A a B) (ρ : ℕ → X) (t : Tm Empty) (x : X) :
    Fm.raw A a (push x ρ) (g.value t) ↔ x = Tm.eval B Empty.elim ρ t := by
  induction t generalizing x with
  | var => rfl
  | param e => exact e.elim
  | zero => simp only [value,Fm.raw,Tm.raw,Tm.eval,push,h.same]
  | next t ih =>
    rw [value,raw_bind (push x ρ) 1 ih]
    simp only [Fm.raw,Tm.raw,Tm.eval,push,h.same]
  | add t u ih jh | mul t u ih jh =>
    rw [value,raw_bind₂ (push x ρ) 1 ih jh]
    simp only [Fm.raw,Tm.raw,Tm.eval,push,h.same]
  | power t ih =>
    rw [value,raw_bind (push x ρ) 1 ih,h.power]
    exact eq_comm
  | key t u ih jh =>
    rw [value,raw_bind₂ (push x ρ) 1 ih jh,h.key]
    exact eq_comm
  | dec t u ih jh =>
    rw [value,raw_bind₂ (push x ρ) 1 ih jh,h.dec]
    exact eq_comm

def digit (g : Graphs) (w i : Tm Empty) : Fm Empty := bind₂ 0 (g.value w) (g.value i) g.bit

theorem pure_digit (g : Graphs) (w i : Tm Empty) : Pure (g.digit w i) :=
  pure_bind₂ 0 (g.pure_value w) (g.pure_value i) g.pureBit

theorem Interprets.eval_digit (h : g.Interprets A a B) (ρ : ℕ → X) (w i : Tm Empty) :
    Fm.raw A a ρ (g.digit w i) ↔
      R.digit (Tm.eval B Empty.elim ρ w) (Tm.eval B Empty.elim ρ i) = true := by
  rw [digit,raw_bind₂ ρ 0 (h.eval_value ρ w) (h.eval_value ρ i),h.bit]
  rfl

def translate (g : Graphs) : Fm Empty → Fm Empty
  | .lt t u => bind₂ 0 (g.value t) (g.value u) (.lt (.var 0) (.var 1))
  | .eq t u => bind₂ 0 (g.value t) (g.value u) (.eq (.var 0) (.var 1))
  | .bit true w i => g.digit w i
  | .bit false w i => .neg (g.digit w i)
  | .same w v i j => Arith.Axioms.both (g.digit w i) (g.digit v j)
  | .neg p => .neg (translate g p)
  | .conj p q => .conj (translate g p) (translate g q)
  | .imp p q => .imp (translate g p) (translate g q)
  | .all p => .all (translate g p)
  | .ex p => .ex (translate g p)

theorem pure_translate (g : Graphs) (p : Fm Empty) : Pure (g.translate p) := by
  induction p with
  | lt t u | eq t u =>
    exact pure_bind₂ 0 (g.pure_value t) (g.pure_value u) ⟨trivial,trivial⟩
  | bit b w i => cases b <;> exact g.pure_digit w i
  | same w v i j =>
    exact ⟨⟨g.pure_digit w i,g.pure_digit v j⟩,g.pure_digit v j,g.pure_digit w i⟩
  | neg _ ih | all _ ih | ex _ ih => exact ih
  | conj _ _ ih jh | imp _ _ ih jh => exact ⟨ih,jh⟩

theorem Interprets.eval (h : g.Interprets A a B) (ρ : ℕ → X) (p : Fm Empty) :
    Fm.raw A a ρ (g.translate p) ↔ Fm.eval B Empty.elim ρ p := by
  induction p generalizing ρ with
  | lt t u | eq t u =>
    rw [translate,raw_bind₂ ρ 0 (h.eval_value ρ t) (h.eval_value ρ u)]
    rfl
  | bit b w i =>
    cases b with
    | true => exact h.eval_digit ρ w i
    | false =>
      rw [translate,Fm.raw,h.eval_digit,Fm.eval]
      exact iff_of_eq (Bool.not_eq_true _)
  | same w v i j =>
    simp only [translate,Arith.Axioms.both,Fm.raw,h.eval_digit,Fm.eval,
      ← iff_iff_implies_and_implies]
    exact Bool.eq_iff_iff.symm
  | neg _ ih => exact not_congr (ih ρ)
  | conj _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | imp _ _ ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all _ ih => exact forall_congr' fun x => ih (push x ρ)
  | ex _ ih => exact exists_congr fun x => ih (push x ρ)

end Graphs
end Replay.Host.PA
