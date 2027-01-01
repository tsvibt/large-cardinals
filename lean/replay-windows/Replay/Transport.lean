module
public import Replay.Countermodel

@[expose] public section

/-! Numerical certificates are invariant under arithmetic isomorphism.
All quantified host numbers are transported, including every word at
each possible replay boundary. -/
set_option autoImplicit false
namespace Replay.Host
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
  {R : Probe X} {S : Probe Y}

/-- Only the operations used in the numerical verifier occur here. -/
structure CodingIso (A : Binary R) (B : Binary S) where
  e : X ≃o Y
  zero : S.ops.base = e R.ops.base
  next : ∀ i, S.ops.next (e i) = e (R.ops.next i)
  pair : ∀ i j, S.pair (e i) (e j) = e (R.pair i j)
  key : ∀ i j, B.key (e i) (e j) = e (A.key i j)
  bit : ∀ i j, S.digit (e i) (e j) = R.digit i j

namespace CodingIso
variable {A : Binary R} {B : Binary S} (g : CodingIso A B) (F : Format A)

def fmt : Format B := ⟨g.e F.N,g.e F.cap,F.d⟩
def recode (s : Record X) : Record Y := ⟨g.e s.time,g.e s.book,g.e s.saves,g.e s.rows⟩

theorem all (p : Y → Prop) : (∀ y, p y) ↔ ∀ x, p (g.e x) := g.e.surjective.forall
theorem ex (p : Y → Prop) : (∃ y, p y) ↔ ∃ x, p (g.e x) := g.e.surjective.exists
theorem lists (p : List Y → Prop) :
    (∀ ys, p ys) ↔ ∀ xs : List X, p (xs.map g.e) := (g.e.surjective.list_map).forall

theorem num (n : ℕ) : Format.num S n = g.e (Format.num R n) := by
  induction n with
  | zero => exact g.zero
  | succ n ih => rw [Format.num,Format.num,ih,g.next]

theorem pack (xs : List X) : S.pack (xs.map g.e) = g.e (R.pack xs) := by
  induction xs with
  | nil => exact g.zero
  | cons x xs ih =>
    simp only [Probe.pack,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih,g.pair]

theorem keys (n : X) (xs : List X) :
    (xs.map g.e).map (fun y => B.key y (g.e n)) =
    (xs.map (fun x => A.key x n)).map g.e := by
  simp [Function.comp_def,g.key]

theorem idx (t : X) (xs : List X) :
    B.index (g.e t) (xs.map g.e) = g.e (A.index t xs) := by
  rw [Binary.index,Binary.index,g.next,g.keys,← List.map_cons,g.pack]

theorem old (x y : X) : Format.old S (g.e x) (g.e y) ↔ Format.old R x y := by
  simp only [Format.old,g.all,g.bit]

theorem ticket (b p a : X) :
    (g.fmt F).ticket (g.e b) (g.e p) (g.e a) ↔ F.ticket b p a := by
  simp only [Format.ticket,fmt,g.key,g.pair,g.bit]

theorem saved (s p a w : X) (zs : List X) :
    (g.fmt F).saved (g.e s) (g.e p) (g.e a) (g.e w) (zs.map g.e) ↔ F.saved s p a w zs := by
  simp only [Format.saved,fmt,List.length_map,g.num,g.key,g.keys,← List.map_cons,g.pack,g.bit]

theorem row (s a u : X) :
    (g.fmt F).row (g.e s) (g.e a) (g.e u) ↔ F.row s a u := by
  simp only [Format.row,fmt,g.zero,g.next,g.key,g.pair,g.bit]

theorem marked (v k : X) (s : Record X) :
    (g.fmt F).marked (g.e v) (g.e k) (g.recode s) ↔ F.marked v k s := by
  unfold Format.marked
  rw [← g.bit v (R.pack _),← g.pack]
  rfl


theorem inspect (s : Record X) (t : X) :
    (g.fmt F).inspect (g.recode s) (g.e t) ↔ F.inspect s t := by
  simp only [Format.inspect,Lower.Flash,g.all,g.ex,recode,g.row,g.zero,g.bit]
  simp only [fmt,OrderIso.lt_iff_lt,OrderIso.le_iff_le]

theorem move (b : Bool) (a w i : X) :
    B.move b (g.e a) (g.e w) (g.e i) = A.move b a w i := by
  cases b <;> simp [Binary.move,g.key,g.next,g.bit]

theorem output (p a w : X) (zs : List X) (v u : X) :
    (g.fmt F).output (g.e p) (g.e a) (g.e w) (zs.map g.e) (g.e v) (g.e u) ↔
      F.output p a w zs v u := by
  simp only [Format.output,fmt,g.all,g.zero,g.bit,g.move,OrderIso.lt_iff_lt]
  cases R.digit a R.ops.base <;>
    simp only [Bool.false_eq_true,↓reduceIte,← List.map_cons,g.idx,g.bit]

theorem finish (V k : X) (s : Record X) (P a p c w : X) (zs : List X) (T : X) :
    (g.fmt F).finish (g.e V) (g.e k) (g.recode s) (g.e P) (g.e a) (g.e p) (g.e c)
      (g.e w) (zs.map g.e) (g.e T) ↔ F.finish V k s P a p c w zs T := by
  simp only [Format.finish,g.all,g.ex,g.output,g.inspect,g.ticket,g.row]
  simp only [recode,g.old]
  simp only [Format.marked,Probe.pack,List.foldr_cons,List.foldr_nil,fmt,g.zero,g.pair,g.bit]

theorem fight (V k : X) (s : Record X) (P a p c w : X) (m : ℕ) (b : Bool)
    (zs : List X) (T : X) :
    (g.fmt F).fight (g.e V) (g.e k) (g.recode s) (g.e P) (g.e a) (g.e p) (g.e c)
      (g.e w) m b (zs.map g.e) (g.e T) ↔ F.fight V k s P a p c w m b zs T := by
  induction m generalizing zs b T with
  | zero => exact g.finish F V k s P a p c w zs T
  | succ m ih =>
    have step (x t : X) := ih (!b) (zs ++ [x]) t
    simp only [List.map_append,List.map_cons,List.map_nil] at step
    simp only [Format.fight,g.ex,g.all,g.old,g.saved,g.zero,g.bit,step]


theorem step (V k : X) (s : Record X) :
    (g.fmt F).step (g.e V) (g.e k) (g.recode s) ↔ F.step V k s := by
  have nil (P a p c w : X) := g.fight F V k s P a p c w F.d true [] s.saves
  simp only [List.map_nil] at nil
  have ed : (g.fmt F).d = F.d := rfl
  have eb : (g.recode s).book = g.e s.book := rfl
  have es : (g.recode s).saves = g.e s.saves := rfl
  simp only [Format.step,g.all,g.ex,g.lists,List.length_map,ed,eb,es,g.ticket,
    g.saved,g.fight,nil]

theorem valid (K V : X) :
    (g.fmt F).valid (g.e K) (g.e V) ↔ F.valid K V := by
  have eq (t b z r : X) :
      (⟨g.e t,g.e b,g.e z,g.e r⟩ : Record Y) = g.recode ⟨t,b,z,r⟩ := rfl
  simp only [Format.valid,g.all,g.next,g.zero,eq,g.marked,g.step]

include g in
theorem cert_iff (d : ℕ) : B.CertQ d ↔ A.CertQ d := by
  have fmt' (n c) :
      (Format.mk (B := B) (g.e n) (g.e c) d) = g.fmt ⟨n,c,d⟩ := rfl
  simp only [Binary.CertQ,g.all,g.ex,g.zero,OrderIso.lt_iff_lt,fmt',g.valid]

end CodingIso
end Replay.Host
