module
public import Replay.RefTemplate

@[expose] public section

/-! A witness for the hole is shared across occurrences, including
ones nested at different depths. Bounded tests on raw numbers can
accept a noncanonical hole. Total decoding maps it to a single
ordinary formula and commutes with constructing the instance. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Template
open Product.Family

/-- i is the address to inspect and j is the shared argument. -/
def matchesAt (i j : ℕ) : Template → ArForm
  | .hole => .eq (.var i) (.var j)
  | .bot => .eq (.var i) (.succ .zero)
  | .eq x y => .eq (.var i) (Code.pair (Code.pair (binary x) (binary y)) (.succ .zero))
  | .mem x y => .eq (.var i) (Code.pair (Code.pair (binary x) (binary y)) (.succ (.succ .zero)))
  | .imp a b =>
    .bex (.var i) (.bex (.var (i+1))
      (.conj (.eq (.var (i+2)) (Code.pair (Code.pair (.var 1) (.var 0)) tag))
        (.conj (a.matchesAt 1 (j+2)) (b.matchesAt 0 (j+2)))))
  | .all k a =>
    .bex (.var i) (.conj (.eq (.var (i+1))
      (Code.pair (Code.pair (binary k) (.var 0)) (.succ tag))) (a.matchesAt 0 (j+1)))

private theorem tag_eq (vs : List ℕ) : tag.eval natOps vs = 3 := rfl
private theorem pair_eq (p q : ArTerm) (vs : List ℕ) :
    (Code.pair p q).eval natOps vs = pack natOps (p.eval natOps vs) (q.eval natOps vs) := rfl

theorem matchesAt_iff (t : Template) (i j : ℕ) (vs : List ℕ) :
    (t.matchesAt i j).sat natOps vs ↔ vs.getD i 0 = t.number (vs.getD j 0) := by
  induction t generalizing i j vs with
  | hole | bot => rfl
  | eq | mem =>
    simp only [matchesAt,ArForm.sat,pair_eq,binary_eval,ArTerm.eval]
    rfl
  | imp a b ia ib =>
    simp only [matchesAt,ArForm.sat,pair_eq,tag_eq,ArTerm.eval,List.getD_cons_zero,
      List.getD_cons_succ,ia,ib,number]
    let l := a.number (vs.getD j 0)
    let r := b.number (vs.getD j 0)
    change (∃ x, x ≤ vs.getD i 0 ∧ ∃ y, y ≤ vs.getD i 0 ∧
      vs.getD i 0 = impCode natOps x y ∧ x = l ∧ y = r) ↔ _
    constructor
    · rintro ⟨_,_,_,_,e,rfl,rfl⟩
      exact e
    intro eq
    have h := (pack_bounds (pack natOps l r) 3).1
    refine ⟨l,?_,r,?_,eq,rfl,rfl⟩
    · rw [eq]
      exact (pack_bounds l r).1.trans h
    rw [eq]
    exact (pack_bounds l r).2.trans h
  | all k a ih =>
    simp only [matchesAt,ArForm.sat,pair_eq,binary_eval,tag_eq,ArTerm.eval,List.getD_cons_zero,
      List.getD_cons_succ,ih,number]
    let q := a.number (vs.getD j 0)
    change (∃ x, x ≤ vs.getD i 0 ∧ vs.getD i 0 = genCode natOps k x ∧ x = q) ↔ _
    constructor
    · rintro ⟨_,_,e,rfl⟩
      exact e
    intro eq
    refine ⟨q,?_,eq,rfl⟩
    rw [eq]
    exact (pack_bounds k q).2.trans (pack_bounds _ 4).1

/-- If the hole is not used, its value may be reduced to zero. -/
theorem small (t : Template) (x : ℕ) :
    (x ≤ t.number x) ∨ (∀ z, t.number z = t.number x) := by
  induction t with
  | hole => exact Or.inl le_rfl
  | eq | mem | bot => exact Or.inr (fun _ => rfl)
  | imp a b ia ib =>
    have l := pack_bounds (a.number x) (b.number x)
    have h := (pack_bounds (pack natOps (a.number x) (b.number x)) 3).1
    rcases ia with ha|ha
    · exact .inl (ha.trans (l.1.trans h))
    rcases ib with hb|hb
    · exact .inl (hb.trans (l.2.trans h))
    exact .inr (fun z => by rw [number,number,ha z,hb z])
  | all i a ih =>
    rcases ih with h|h
    · exact .inl (h.trans ((pack_bounds i _).2.trans (pack_bounds _ 4).1))
    exact .inr (fun z => by rw [number,number,h z])

def test (t : Template) : ArForm := .bex (.var 0) (t.matchesAt 1 0)

theorem test_iff (t : Template) (z : ℕ) :
    t.test.sat natOps [z] ↔ ∃ x, z = t.number x := by
  simp only [test,ArForm.sat,matchesAt_iff,ArTerm.eval,List.getD_cons_zero,List.getD_cons_succ]
  constructor
  · exact fun ⟨x,_,e⟩ => ⟨x,e⟩
  rintro ⟨x,rfl⟩
  rcases t.small x with h|h
  · exact ⟨x,h,rfl⟩
  exact ⟨0,Nat.zero_le _,(h 0).symm⟩

def Instance (t : Template) (f : Form) : Prop := ∃ p, f = t.fill p

theorem adequate (t : Template) : Adequate t.test t.Instance := by
  constructor
  · rintro _ ⟨p,rfl⟩
    exact (t.test_iff _).mpr ⟨_,t.encode p⟩
  intro z h
  obtain ⟨x,rfl⟩ := (t.test_iff _).mp h
  exact ⟨_,t.decode_number x⟩

end Replay.Refutation.Hilbert.Template
