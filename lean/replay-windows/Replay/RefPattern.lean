module
public import Replay.RefHilbert

@[expose] public section

/-! A bounded arithmetic test for Hilbert axiom templates. A slot can
supply a variable name or a formula code. Its repeated occurrences
always receive the same number. Holes are purely numerical here. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family

inductive Pattern where
  | bot
  | hole (i : Fin 3)
  | eq (i j : Fin 3)
  | mem (i j : Fin 3)
  | imp (p q : Pattern)
  | all (i : Fin 3) (p : Pattern)

namespace Pattern

def number (p : Pattern) {X : Type} (o : Operations X) (v : Fin 3 → X) : X :=
  match p with
  | .bot => o.next o.base
  | .hole i => v i
  | .eq i j => pack o (pack o (v i) (v j)) (o.next o.base)
  | .mem i j => pack o (pack o (v i) (v j)) (o.next (o.next o.base))
  | .imp a b => impCode o (number a o v) (number b o v)
  | .all i a => genCode o (v i) (number a o v)

/-- Interpret the same polynomial in arithmetic syntax. -/
def term (p : Pattern) : ArTerm :=
  p.number ⟨.zero,ArTerm.succ,ArTerm.add,ArTerm.mul⟩ (fun i => ArTerm.var i.val)

theorem eval_term (p : Pattern) {X : Type} (o : Operations X) (vs : List X) :
    p.term.eval o vs = p.number o (fun i => vs.getD i.val o.base) := by
  unfold term
  induction p with
  | bot | hole | eq | mem => rfl
  | imp a b ih jh =>
    simp only [number,impCode,pack,three,ArTerm.eval]
    rw [ih,jh]
  | all i a ih =>
    simp only [number,genCode,pack,three,ArTerm.eval]
    rw [ih]

/-- The innermost environment contains the three slots followed by z. -/
def test (p : Pattern) : ArForm :=
  .bex (.var 0) (.bex (.var 1) (.bex (.var 2) (.eq (.var 3) p.term)))

private theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem test_sat (p : Pattern) {X : Type} [LinearOrder X] (o : Operations X) (z : X) :
    p.test.sat o [z] ↔ ∃ v : Fin 3 → X, (∀ i, v i ≤ z) ∧ z = p.number o v := by
  simp only [test,ArForm.sat,eval_term,ArTerm.eval,List.getD_cons_succ,List.getD_cons_zero]
  constructor
  · rintro ⟨c,hc,b,hb,a,ha,hz⟩
    refine ⟨_,?_,hz⟩
    intro i
    rcases cases3 i with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  rintro ⟨v,hv,hz⟩
  refine ⟨_,hv 2,_,hv 1,_,hv 0,hz.trans (congrArg (number p o) ?_)⟩
  funext i
  rcases cases3 i with rfl | rfl | rfl <;> rfl

private theorem parts (x y t : ℕ) :
    x ≤ pack natOps (pack natOps x y) t ∧ y ≤ pack natOps (pack natOps x y) t :=
  ⟨(pack_bounds x y).1.trans (pack_bounds _ t).1,
   (pack_bounds x y).2.trans (pack_bounds _ t).1⟩

/-- Slots that exceed the encoded value cannot have been read. -/
theorem number_congr (p : Pattern) {v w : Fin 3 → ℕ}
    (h : ∀ i, v i ≤ p.number natOps v → w i = v i) :
    p.number natOps w = p.number natOps v := by
  induction p with
  | bot => rfl
  | hole i => exact h i le_rfl
  | eq i j =>
    have b := parts (v i) (v j) 1
    rw [number,number,h i b.1,h j b.2]
  | mem i j =>
    have b := parts (v i) (v j) 2
    rw [number,number,h i b.1,h j b.2]
  | imp p q ih jh =>
    have b := parts (p.number natOps v) (q.number natOps v) 3
    rw [number,number,ih (fun i hi => h i (hi.trans b.1)),
      jh (fun i hi => h i (hi.trans b.2))]
  | all i p ih =>
    have b := parts (v i) (p.number natOps v) 4
    rw [number,number,h i b.1,ih (fun j hj => h j (hj.trans b.2))]

theorem accept (p : Pattern) (v : Fin 3 → ℕ) :
    p.test.sat natOps [p.number natOps v] := by
  apply (p.test_sat natOps _).mpr
  refine ⟨fun i => min (v i) (p.number natOps v),fun _ => min_le_right _ _,?_⟩
  exact (p.number_congr (fun _ hi => min_eq_left hi)).symm

theorem test_nat (p : Pattern) (z : ℕ) :
    p.test.sat natOps [z] ↔ ∃ v : Fin 3 → ℕ, z = p.number natOps v := by
  constructor
  · intro h
    obtain ⟨v,_,e⟩ := (p.test_sat natOps z).mp h
    exact ⟨v,e⟩
  rintro ⟨v,rfl⟩
  exact p.accept v

end Pattern
end Replay.Refutation.Hilbert
