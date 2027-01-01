module
public import Replay.PAPure
public import Replay.GroundRules

@[expose] public section

/-! Project a derivation of an ordinary arithmetic goal to ground rules
that use only ordinary arithmetic. The restriction includes formulas
inside witness terms and every name on a parameter stack. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Ground

mutual
  def PureG : G → Prop
    | .zero | .name _ => True
    | .next x => PureG x
    | .add x y | .mul x y => PureG x ∧ PureG y
    | .pick p xs | .fail p xs | .bad p xs => Pure p ∧ PureArgs xs
    | .power _ | .key .. | .dec .. => False
  def PureArgs : List G → Prop
    | [] => True
    | x :: xs => PureG x ∧ PureArgs xs
end

def PureAtom : Ground.Atom → Prop
  | .le x y => PureG x ∧ PureG y
  | .bit .. => False
  | .sat p xs => Pure p ∧ PureArgs xs

def PureClause : Clause → Prop
  | .atom a => PureAtom a
  | .neg p => PureClause p
  | .conj p q | .imp p q | .iff p q => PureClause p ∧ PureClause q

namespace Erase

/-- Send the three extra function symbols to the constant zero
function. The extra digit relation is always false. -/
def term : Tm Empty → Tm Empty
  | .var i => .var i
  | .param _ | .zero | .power _ | .key .. | .dec .. => .zero
  | .next t => .next (term t)
  | .add t u => .add (term t) (term u)
  | .mul t u => .mul (term t) (term u)

def form : Fm Empty → Fm Empty
  | .eq t u => .eq (term t) (term u)
  | .lt t u => .lt (term t) (term u)
  | .bit true _ _ => .lt .zero .zero
  | .bit false _ _ | .same .. => .eq .zero .zero
  | .neg p => .neg (form p)
  | .conj p q => .conj (form p) (form q)
  | .imp p q => .imp (form p) (form q)
  | .all p => .all (form p)
  | .ex p => .ex (form p)

mutual
  def name : G → G
    | .zero | .power _ | .key .. | .dec .. => .zero
    | .name n => .name n
    | .next x => .next (name x)
    | .add x y => .add (name x) (name y)
    | .mul x y => .mul (name x) (name y)
    | .pick p xs => .pick (form p) (args xs)
    | .fail p xs => .fail (form p) (args xs)
    | .bad p xs => .bad (form p) (args xs)
  def args : List G → List G
    | [] => []
    | x :: xs => name x :: args xs
end

theorem pure_term (t : Tm Empty) : PureTm (term t) := by
  induction t <;> simp_all only [term,PureTm,and_self]

theorem pure_form (p : Fm Empty) : Pure (form p) := by
  induction p with
  | bit b _ _ => cases b <;> exact ⟨trivial,trivial⟩
  | _ => simp_all only [form,Pure,PureTm,pure_term,and_self]

theorem term_id {t : Tm Empty} (ht : PureTm t) : term t = t := by
  induction t <;> simp_all only [term,PureTm]

theorem form_id {p : Fm Empty} (hp : Pure p) : form p = p := by
  induction p with
  | eq | lt => rw [form,term_id hp.1,term_id hp.2]
  | _ => simp_all only [form,Pure]

mutual
  theorem pure_name (x : G) : PureG (name x) := by
    cases x with
    | zero | power | key | dec | name => trivial
    | next x => exact pure_name x
    | add x y | mul x y => exact ⟨pure_name x,pure_name y⟩
    | pick p xs | fail p xs | bad p xs => exact ⟨pure_form p,pure_args xs⟩
  theorem pure_args (xs : List G) : PureArgs (args xs) := by
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨pure_name x,pure_args xs⟩
end

theorem getD (xs : List G) (i : ℕ) :
    name (xs.getD i .zero) = (args xs).getD i .zero := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem subst_term (t : Tm Empty) (xs : List G) :
    name (Ground.subst xs t) = Ground.subst (args xs) (term t) := by
  induction t with
  | var i => exact getD xs i
  | param e => exact e.elim
  | _ => simp_all only [name,Ground.subst,term]

theorem pure_subst (t : Tm Empty) (xs : List G) :
    PureG (Ground.subst (args xs) (term t)) := by
  rw [← subst_term]
  exact pure_name _

def extend (v : Ground.Atom → Prop) : Ground.Atom → Prop
  | .le x y => v (.le (name x) (name y))
  | .bit .. => False
  | .sat p xs => v (.sat (form p) (args xs))

variable {v : Ground.Atom → Prop}
  (h : ∀ c, Rule c → PureClause c → c.eval v)

include h

theorem sat_zero (xs : List G) : v (.sat (.eq .zero .zero) (args xs)) := by
  have hz : v (.le .zero .zero) := h _ (.refl .zero) ⟨trivial,trivial⟩
  have he : v (.sat (.eq .zero .zero) (args xs)) ↔
      v (.le .zero .zero) ∧ v (.le .zero .zero) :=
    h _ (.eq .zero .zero (args xs))
      (by simp [PureClause,sat,eqv,Ground.le,PureAtom,Pure,PureTm,pure_args,Ground.subst,PureG])
  exact he.mpr ⟨hz,hz⟩

theorem no_lt_zero (xs : List G) : ¬v (.sat (.lt .zero .zero) (args xs)) := by
  have hz : v (.le .zero .zero) := h _ (.refl .zero) ⟨trivial,trivial⟩
  have he : v (.sat (.lt .zero .zero) (args xs)) ↔ ¬v (.le .zero .zero) :=
    h _ (.lt .zero .zero (args xs))
      (by simp [PureClause,sat,Ground.le,PureAtom,Pure,PureTm,pure_args,Ground.subst,PureG])
  exact fun e => he.mp e hz

attribute [local simp] PureClause PureAtom PureArgs PureG Pure Ground.le eqv sat
  pure_name pure_form pure_args

theorem valid : Valid (extend v) := by
  intro c hc
  have hz : v (.le .zero .zero) := h _ (.refl .zero) ⟨trivial,trivial⟩
  cases hc with
  | power => exact fun _ => ⟨hz,hz⟩
  | key | dec => exact fun _ _ => ⟨hz,hz⟩
  | digits => exact fun _ _ => Iff.rfl
  | digit b _ _ xs =>
    cases b
    · exact iff_of_true (sat_zero h xs) id
    · exact iff_of_false (no_lt_zero h xs) id
  | same _ _ _ _ xs => exact iff_of_true (sat_zero h xs) Iff.rfl
  | lt t u xs | eq t u xs =>
    simp only [PropForm.eval,sat,eqv,Ground.le,extend,form,subst_term]
    first
      | exact h _ (.lt (term t) (term u) (args xs)) (by
          simp [PureClause,sat,Ground.le,PureAtom,Pure,pure_term,pure_args,pure_subst])
      | exact h _ (.eq (term t) (term u) (args xs)) (by
          simp [PureClause,sat,eqv,Ground.le,PureAtom,Pure,pure_term,pure_args,pure_subst])
  | refl x => exact h _ (.refl (name x)) (by simp)
  | trans x y z => exact h _ (.trans (name x) (name y) (name z)) (by simp)
  | total x y => exact h _ (.total (name x) (name y)) (by simp)
  | next x y => exact h _ (.next (name x) (name y)) (by simp)
  | add x y u w => exact h _ (.add (name x) (name y) (name u) (name w)) (by simp)
  | mul x y u w => exact h _ (.mul (name x) (name y) (name u) (name w)) (by simp)
  | neg p xs => exact h _ (.neg (form p) (args xs)) (by simp)
  | conj p q xs => exact h _ (.conj (form p) (form q) (args xs)) (by simp)
  | imp p q xs => exact h _ (.imp (form p) (form q) (args xs)) (by simp)
  | inst p xs t => exact h _ (.inst (form p) (args xs) (name t)) (by simp)
  | fail p xs => exact h _ (.fail (form p) (args xs)) (by simp)
  | intro p xs t => exact h _ (.intro (form p) (args xs) (name t)) (by simp)
  | pick p xs => exact h _ (.pick (form p) (args xs)) (by simp)
  | induction p xs t => exact h _ (.induction (form p) (args xs) (name t)) (by simp)

end Erase

theorem project_proof {p : Fm Empty} (hp : Pure p) (h : Proves Rule (sat p [])) :
    Proves (fun c => Rule c ∧ PureClause c) (sat p []) := by
  apply finite_proof
  intro v hv
  have he : Valid (Erase.extend v) := Erase.valid (fun c r hc => hv c ⟨r,hc⟩)
  have e : v (.sat (Erase.form p) []) := h.sound _ he
  rw [Erase.form_id hp] at e
  exact e

theorem forget_purity {c : Clause} (h : Proves (fun p => Rule p ∧ PureClause p) c) :
    Proves Rule c := by
  obtain ⟨ps,hs,hp⟩ := h
  exact ⟨ps,fun p h => (hs p h).1,hp⟩

end Replay.Host.PA
