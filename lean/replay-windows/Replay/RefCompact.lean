module
public import Replay.RefFinite
public import Replay.RefDepth

@[expose] public section

/-! A structural alternative to building a numeral for a whole axiom.
Nested pairing can make even its bit length exponential in depth.
Only variable names are converted to binary numerals here. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family Host

def Form.matchAt (i : ℕ) : Form → ArForm
  | .bot => .eq (.var i) (.succ .zero)
  | .eq x y => .eq (.var i) (Code.pair (Code.pair (binary x) (binary y)) (.succ .zero))
  | .mem x y => .eq (.var i) (Code.pair (Code.pair (binary x) (binary y)) (.succ (.succ .zero)))
  | .imp a b =>
    .bex (.var i) (.bex (.var (i+1))
      (.conj (.eq (.var (i+2)) (Code.pair (Code.pair (.var 1) (.var 0)) tag))
        (.conj (a.matchAt 1) (b.matchAt 0))))
  | .all j a =>
    .bex (.var i) (.conj (.eq (.var (i+1))
      (Code.pair (Code.pair (binary j) (.var 0)) (.succ tag))) (a.matchAt 0))

variable {X : Type} [LinearOrder X] {o : Operations X} (e : InitialMap natOps o)

private theorem liftBinary (n : ℕ) (xs : List X) :
    (binary n).eval o xs = e.embed n := by
  rw [binary_closed]
  simpa only [binary_eval,List.map_nil] using (e.terms (binary n) []).symm

private theorem liftPack (x y : ℕ) :
    pack o (e.embed x) (e.embed y) = e.embed (pack natOps x y) := by
  simp only [pack,e.plus,e.times,e.next]

omit [LinearOrder X] in
private theorem liftTag (x y : ArTerm) (vs : List X) :
    (Code.pair x y).eval o vs = pack o (x.eval o vs) (y.eval o vs) := rfl

theorem Form.matchAt_iff (f : Form) (i : ℕ) (vs : List X) :
    (f.matchAt i).sat o vs ↔ vs.getD i o.base = e.embed f.code := by
  have one : o.next o.base = e.embed 1 := (congrArg o.next e.base.symm).trans (e.next 0).symm
  have two : o.next (o.next o.base) = e.embed 2 := (congrArg o.next one).trans (e.next 1).symm
  have three : tag.eval o vs = e.embed 3 := (congrArg o.next two).trans (e.next 2).symm
  have three' : ∀ xs, tag.eval o xs = e.embed 3 := fun _ => three
  clear three
  have next1 : o.next (e.embed 1) = e.embed 2 := (e.next 1).symm
  have next3 : o.next (e.embed 3) = e.embed 4 := (e.next 3).symm
  induction f generalizing i vs with
  | bot => rw [matchAt,ArForm.sat,ArTerm.eval,ArTerm.eval,ArTerm.eval,one]; rfl
  | eq | mem =>
    simp only [matchAt,ArForm.sat,liftTag,liftBinary e,ArTerm.eval,next1,one,liftPack e,code]
  | imp a b ia ib =>
    simp only [matchAt,ArForm.sat,liftTag,three',ArTerm.eval,List.getD_cons_zero,
      List.getD_cons_succ,ia,ib,code]
    constructor
    · rintro ⟨x,_,y,_,eq,rfl,rfl⟩
      rwa [liftPack e,liftPack e] at eq
    intro eq
    have le := pack_bounds a.code b.code
    have bound := (pack_bounds (pack natOps a.code b.code) 3).1
    rw [eq]
    exact ⟨_,(e.order _ _).mpr (le.1.trans bound),_,(e.order _ _).mpr (le.2.trans bound),
      by rw [liftPack e,liftPack e],rfl,rfl⟩
  | all j a ih =>
    simp only [matchAt,ArForm.sat,liftTag,three',next3,liftBinary e,ArTerm.eval,List.getD_cons_zero,
      List.getD_cons_succ,ih,code]
    constructor
    · rintro ⟨x,_,eq,rfl⟩
      rwa [liftPack e,liftPack e] at eq
    intro eq
    rw [eq]
    exact ⟨_,(e.order _ _).mpr ((pack_bounds j a.code).2.trans (pack_bounds _ 4).1),
      by rw [liftPack e,liftPack e],rfl⟩


def catalog : List Form → ArForm
  | [] => .neg (.eq .zero .zero)
  | f :: fs => disj (f.matchAt 0) (catalog fs)

theorem catalog_initial (fs : List Form) (z : X) :
    (catalog fs).sat o [z] ↔ ∃ f ∈ fs, z = e.embed f.code := by
  induction fs with
  | nil => simp [catalog,ArForm.sat]
  | cons f fs ih =>
    rw [catalog,disj_sat,Form.matchAt_iff e,ih]
    simp only [List.getD_cons_zero,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem catalog_equiv (fs : List Form) (z : X) (initial : InitialMap natOps o) :
    (catalog fs).sat o [z] ↔ (listed fs).sat o [z] :=
  (catalog_initial initial fs z).trans (listed_initial fs initial z).symm

theorem catalog_recognizes (fs : List Form) :
    Recognizes (catalog fs) (fun f => f ∈ fs) := by
  let idMap : InitialMap natOps natOps :=
    ⟨id,Function.injective_id,fun _ _ => Iff.rfl,fun y _ _ => ⟨y,rfl⟩,
      rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro z
  exact (catalog_equiv fs z idMap).trans (listed_recognizes fs z)

/-- Finite axioms can be added to an arbitrary adequate presentation
before or after adjoining the logical schemes. -/
theorem Adequate.add {ax : ArForm} {A : Form → Prop} (h : Adequate ax A) (fs : List Form) :
    Adequate (disj ax (catalog fs)) (fun f => A f ∨ f ∈ fs) := by
  have c := (catalog_recognizes fs).adequate
  constructor
  · intro f hf
    exact (disj_sat _ _ _ _).mpr (hf.imp (h.1 _) (c.1 _))
  intro x hx
  exact ((disj_sat _ _ _ _).mp hx).imp (h.2 _) (c.2 _)

open Logic

theorem catalog_transfer (fs : List Form) {d : ℕ}
    (hp : Two.Provable (TheoryAt d) (compositional (catalog fs))) :
    (∀ ρ, Arith.Fm.raw standard standardBinary.key ρ (Con (extend (catalog fs))) ↔
      ¬ Proof (Extend (fun f => f ∈ fs)) Infer .bot) ∧
    (∀ fixed, PA.Derivable (.imp (PA.feedbackAt fixed (max d 50))
      (Con (extend (catalog fs))))) ∧
    (∀ fixed ρ, Arith.Fm.raw standard standardBinary.key ρ
      (PA.feedbackAt fixed (max d 50)) ↔ RWd (max d 50)) :=
  fixed_transfer (catalog_recognizes fs).adequate hp

end Replay.Refutation.Hilbert
