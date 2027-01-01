module
public import Replay.GroundRules
public import Replay.ArithmeticBase
public import Replay.Parameters

@[expose] public section

/-! A countervaluation to a ground proof generates a countable ordered
structure. Equal names are identified before interpreting the arithmetic
axioms. The truth lemma covers arbitrary stacks of parameters. -/
set_option autoImplicit false
namespace Replay.Host.Ground.Valid
open Arith
noncomputable section

variable {v : Atom → Prop} (h : Valid v)

def rel : Setoid G where
  r x y := v (.le x y) ∧ v (.le y x)
  iseqv := ⟨fun x => ⟨h _ (.refl x),h _ (.refl x)⟩,fun e => e.symm,
    fun {x y z} e g => ⟨(show v (.le x y) → v (.le y z) → v (.le x z)
      from h _ (.trans x y z)) e.1 g.1,(show v (.le z y) → v (.le y x) → v (.le z x)
      from h _ (.trans z y x)) g.2 e.2⟩⟩

def Node := Quotient h.rel
def name (x : G) : h.Node := Quotient.mk _ x

theorem onto : Function.Surjective h.name := Quotient.mk_surjective

instance : Countable h.Node := h.onto.countable

theorem same (x y : G) : h.name x = h.name y ↔ v (.le x y) ∧ v (.le y x) :=
  ⟨Quotient.exact,fun e => Quotient.sound e⟩

include h in
theorem trans {x y z : G} : v (.le x y) → v (.le y z) → v (.le x z) :=
  h _ (.trans x y z)

def order : h.Node → h.Node → Prop :=
  Quotient.lift₂ (fun x y => v (.le x y)) (by
    intro x y u w e g
    exact propext ⟨fun t => h.trans e.2 (h.trans t g.1),fun t => h.trans e.1 (h.trans t g.2)⟩)

instance : LinearOrder h.Node where
  le := h.order
  le_refl x := by
    obtain ⟨x,rfl⟩ := h.onto x
    exact h _ (.refl x)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := h.onto x
    obtain ⟨y,rfl⟩ := h.onto y
    obtain ⟨z,rfl⟩ := h.onto z
    exact h.trans (x := x) (y := y) (z := z)
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := h.onto x
    obtain ⟨y,rfl⟩ := h.onto y
    exact fun e g => (h.same x y).mpr ⟨e,g⟩
  le_total x y := by
    obtain ⟨x,rfl⟩ := h.onto x
    obtain ⟨y,rfl⟩ := h.onto y
    exact or_iff_not_imp_left.mpr (h _ (.total x y))
  toDecidableLE := Classical.decRel _

def unary (f : G → G) (hf : ∀ x u, Rule (.imp (eqv x u) (eqv (f x) (f u)))) :
    h.Node → h.Node :=
  Quotient.lift (fun x => h.name (f x)) fun x u e => Quotient.sound
    ((show h.rel.r x u → h.rel.r (f x) (f u) from h _ (hf x u)) e)

def binary (f : G → G → G)
    (hf : ∀ x y u w, Rule (.imp (eqv x u) (.imp (eqv y w) (eqv (f x y) (f u w))))) :
    h.Node → h.Node → h.Node :=
  Quotient.lift₂ (fun x y => h.name (f x y)) fun x y u w e g => Quotient.sound
    ((show h.rel.r x u → h.rel.r y w → h.rel.r (f x y) (f u w)
      from h _ (hf x y u w)) e g)

open Classical in
def digit : h.Node → h.Node → Bool :=
  Quotient.lift₂ (fun x y => decide (v (.bit x y))) (by
    intro x y u w e g
    have he : h.rel.r x u → h.rel.r y w → (v (.bit x y) ↔ v (.bit u w)) :=
      h _ (.digits x y u w)
    simp only [propext (he e g)])

def host : Probe h.Node where
  ops := ⟨h.name .zero,h.unary .next .next,h.binary .add .add,h.binary .mul .mul⟩
  exp := h.unary .power .power
  digit := h.digit
  dec := h.binary .dec .dec

def key : h.Node → h.Node → h.Node := h.binary .key .key

theorem digit_iff (w i : G) :
    h.host.digit (h.name w) (h.name i) = true ↔ v (.bit w i) := by
  classical
  exact decide_eq_true_iff

def stack (xs : List G) : ℕ → h.Node := fun i => (xs.map h.name).getD i h.host.ops.base

theorem stack_cons (x : G) (xs : List G) :
    h.stack (x :: xs) = push (h.name x) (h.stack xs) := by
  funext i
  cases i <;> rfl

theorem term (xs : List G) (t : Tm Empty) :
    t.raw h.host h.key (h.stack xs) = h.name (subst xs t) := by
  induction t with
  | var i =>
    exact (getD_map h.name xs i .zero)
  | param p => exact p.elim
  | zero => rfl
  | next t ih | power t ih =>
    rw [Tm.raw,subst,ih]
    rfl
  | add t u ih jh | mul t u ih jh | dec t u ih jh | key t u ih jh =>
    rw [Tm.raw,subst,ih,jh]
    rfl

theorem truth (p : Fm Empty) (xs : List G) :
    v (.sat p xs) ↔ p.raw h.host h.key (h.stack xs) := by
  induction p generalizing xs with
  | lt t u =>
    rw [Fm.raw,h.term,h.term,← not_le]
    exact h _ (.lt t u xs)
  | eq t u =>
    rw [Fm.raw,h.term,h.term,h.same]
    exact h _ (.eq t u xs)
  | bit b t u =>
    rw [Fm.raw,h.term,h.term]
    cases b with
    | true =>
      rw [h.digit_iff]
      exact h _ (.digit true t u xs)
    | false =>
      rw [Bool.eq_false_iff,Ne,h.digit_iff]
      exact h _ (.digit false t u xs)
  | same t u i j =>
    rw [Fm.raw,h.term,h.term,h.term,h.term,Bool.eq_iff_iff,h.digit_iff,h.digit_iff]
    exact h _ (.same t u i j xs)
  | neg p ih =>
    rw [Fm.raw,← ih]
    exact h _ (.neg p xs)
  | conj p q ih jh =>
    rw [Fm.raw,← ih,← jh]
    exact h _ (.conj p q xs)
  | imp p q ih jh =>
    rw [Fm.raw,← ih,← jh]
    exact h _ (.imp p q xs)
  | all p ih =>
    rw [Fm.raw,h.onto.forall]
    simp only [← h.stack_cons,← ih]
    constructor
    · intro a t
      exact (show v (.sat (.all p) xs) → v (.sat p (t :: xs)) from h _ (.inst p xs t)) a
    · intro a
      exact (show v (.sat p (.fail p xs :: xs)) → v (.sat (.all p) xs)
        from h _ (.fail p xs)) (a _)
  | ex p ih =>
    rw [Fm.raw,h.onto.exists]
    simp only [← h.stack_cons,← ih]
    constructor
    · intro a
      exact ⟨_,(show v (.sat (.ex p) xs) → v (.sat p (.pick p xs :: xs))
        from h _ (.pick p xs)) a⟩
    · rintro ⟨t,a⟩
      exact (show v (.sat p (t :: xs)) → v (.sat (.ex p) xs) from h _ (.intro p xs t)) a

theorem scheme (B : Binary h.host) (he : B.key = h.key) : Arith.Scheme B := by
  apply scheme_of_lists B h.name h.onto
  intro p xs
  have ev (x : G) : v (.sat p (x :: xs)) ↔
      Fm.eval B Empty.elim (push (h.name x) (h.stack xs)) p := by
    rw [h.truth,h.stack_cons,← he,Fm.raw_eval]
  intro _ hz hs y
  obtain ⟨t,rfl⟩ := h.onto y
  let u := G.bad p xs
  have rule : v (.sat p (.zero :: xs)) →
      (v (.sat p (u :: xs)) → v (.sat p (.next u :: xs))) → v (.sat p (t :: xs)) :=
    h _ (.induction p xs t)
  exact (ev t).mp (rule ((ev .zero).mpr hz)
    (fun hu => (ev (.next u)).mpr (hs _ ((ev u).mp hu))))

end
end Replay.Host.Ground.Valid
