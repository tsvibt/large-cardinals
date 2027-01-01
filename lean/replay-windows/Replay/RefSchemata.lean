module
public import Replay.RefPattern
public import Replay.RefDecode
public import Replay.RefComposition

@[expose] public section

/-! Five axiom schemes can be checked directly on raw formula codes.
In the source proof they are consequences of the truth clauses, with
no need to assume their validity as additional axioms of the model. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family Host Logic

inductive Extend (A : Form → Prop) : Form → Prop where
  | base {f} (hf : A f) : Extend A f
  | k (a b) : Extend A (.imp a (.imp b a))
  | s (a b c) : Extend A
      (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | classical (a) : Extend A (.imp (.imp (.imp a .bot) .bot) a)
  | specialize (i a) : Extend A (.imp (.all i a) a)
  | distribute (i a b) : Extend A
      (.imp (.all i (.imp a b)) (.imp (.all i a) (.all i b)))

namespace Templates
def k : Pattern := .imp (.hole 0) (.imp (.hole 1) (.hole 0))
def s : Pattern :=
  let a := Pattern.hole 0
  let b := Pattern.hole 1
  let c := Pattern.hole 2
  .imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))
def classical : Pattern := .imp (.imp (.imp (.hole 0) .bot) .bot) (.hole 0)
def specialize : Pattern := .imp (.all 0 (.hole 1)) (.hole 1)
def distribute : Pattern :=
  let a := Pattern.hole 1
  let b := Pattern.hole 2
  .imp (.all 0 (.imp a b)) (.imp (.all 0 a) (.all 0 b))
end Templates

open Templates
def extend (ax : ArForm) : ArForm :=
  disj ax (disj k.test (disj s.test (disj Templates.classical.test
    (disj specialize.test distribute.test))))

private def slots (a b c : ℕ) (i : Fin 3) : ℕ :=
  match i.val with | 0 => a | 1 => b | _ => c

variable {ax : ArForm} {A : Form → Prop}

theorem Adequate.extend_iff (h : Adequate ax A) : Adequate (extend ax) (Extend A) := by
  constructor
  · intro f hf
    simp only [extend,disj_sat]
    cases hf with
    | base ha => exact .inl (h.1 _ ha)
    | k a b => exact .inr (.inl (k.accept (slots a.code b.code 0)))
    | s a b c => exact .inr (.inr (.inl (s.accept (slots a.code b.code c.code))))
    | classical a =>
      exact .inr (.inr (.inr (.inl (Templates.classical.accept (slots a.code 0 0)))))
    | specialize i a =>
      exact .inr (.inr (.inr (.inr (.inl (specialize.accept (slots i a.code 0))))))
    | distribute i a b =>
      exact .inr (.inr (.inr (.inr (.inr (distribute.accept (slots i a.code b.code))))))
  intro x hx
  simp only [extend,disj_sat,Pattern.test_nat] at hx
  rcases hx with base|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · exact .base (h.2 _ base)
  all_goals simp only [k,s,Templates.classical,specialize,distribute,Pattern.number,
    decode_imp,decode_gen,show natOps.next natOps.base = 1 from rfl,decode_one]
  · exact .k _ _
  · exact .s _ _ _
  · exact .classical _
  · exact .specialize _ _
  · exact .distribute _ _ _

theorem Truth.extend_valid {X S : Type} [LinearOrder X] {M : Model X S} {v e : S}
    (h : Truth M v e ax) (a : X) (ha : (extend ax).sat M.ops [a]) (w : X) :
    truth M v a w := by
  simp only [extend,disj_sat,Pattern.test_sat] at ha
  rcases ha with base|⟨u,_,rfl⟩|⟨u,_,rfl⟩|⟨u,_,rfl⟩|⟨u,_,rfl⟩|⟨u,_,rfl⟩
  · exact h.axioms _ base w
  all_goals simp only [k,s,Templates.classical,specialize,distribute,Pattern.number,h.impl,h.all]
  · exact fun x _ => x
  · exact fun f g x => f x (g x)
  · intro hn
    by_contra bad
    exact h.reject w (hn (fun x => (bad x).elim))
  · exact fun f => f w (h.refl _ _)
  · exact fun f g z hz => (f z hz) (g z hz)

theorem extend_supported (hp : Two.Provable Theory (compositional ax)) :
    Supported (localRule (extend ax)) :=
  supported_of_truth hp (fun h => h.extend_valid)

theorem extend_transfer (h : Adequate ax A) (hp : Two.Provable Theory (compositional ax)) :
    (∀ ρ, Arith.Fm.raw standard standardBinary.key ρ (Con (extend ax)) ↔
      ¬ Proof (Extend A) Infer .bot) ∧
    PA.Derivable (.imp PA.feedback (Con (extend ax))) ∧
    PA.Derivable (.imp PA.feedbackOften (Con (extend ax))) := by
  refine ⟨fun ρ => ?_,(extend_supported hp).lower,(extend_supported hp).cofinal⟩
  exact (consistency_standard _ ρ).trans (not_congr (adequate_iff h.extend_iff))

end Replay.Refutation.Hilbert
