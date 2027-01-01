module

public import Cardinals.Triples.RetainOpen

/-!
# Preserving a finite array of named arguments through either move
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

/-- Working data. The two arrays of the ledger are separate from the
addresses of named labels. A witness need not be a record output. -/
structure Page (V : Type*) where
  col : V
  codes : V
  entries : V
  names : V

variable {F₀ F₁ : Page V} {g : Word A}

def Names (A : Trial V) (s T I : V) := ∀ i < s, usable A T (zget I i)

def Maps (A : Trial V) (s T I U J : V) (g : Word A) :=
  ∀ i < s, zget J i = A.L.push g (point A.t T 0) (point A.t U 0) (zget I i)

structure Move (A : Trial V) (T U : V) (g : Word A) : Prop where
  src : Available A.t A.H A.h A.B T
  dst : Available A.t A.H A.h A.B U
  how : (Edge A.t A.h T U ∧ g = .unit _ _) ∨ g.Sends A.h T U

theorem Move.le (go : Move A T U g) :
    A.t.table.le (g.fn (point A.t T 0)) (point A.t U 0) := by
  rcases go.how with ⟨e,rfl⟩ | sent
  · rw [Action.unit_apply]
    exact A.t.table.le_of_lt (e.sep zero_le zero_le)
  exact (sent 0 zero_le).1

theorem Move.test (go : Move A T U g) {K : Slots A.t (point A.t A.B A.H)}
    (C : RankTest K r) (hr : r ≤ A.h) (ok : K.valid (point A.t T 0) a)
    (hit : C.holds T a) :
    C.holds U (K.push g (point A.t T 0) (point A.t U 0) a) := by
  rcases go.how with ⟨e,rfl⟩ | sent
  · exact C.pass e hr go.src.start ok hit
  exact (C.raise hr).image go.src.edge.target go.dst.edge.target ok g sent hit

theorem Move.label (go : Move A T U g) (ok : usable A T a) :
    usable A U (A.L.push g (point A.t T 0) (point A.t U 0) a) :=
  ⟨A.L.push_valid g ok.1 go.le go.dst.edge.target.start,go.test A.E A.high ok.1 ok.2⟩

theorem Move.tuple (go : Move A T U g) (ok : readyAt A D T n q) :
    readyAt A D U n ((par A D n).push g (point A.t T 0) (point A.t U 0) q) :=
  ⟨(par A D n).push_valid g ok.1 go.le go.dst.edge.target.start,
    go.test (qual A D n) A.high ok.1 ok.2⟩

theorem Move.names (go : Move A T U g) (old : Names A s T I) :
    ∃ J, Names A s U J ∧ Maps A s T I U J g := by
  have := transfer_label_def A
  have ar : ℒₒᵣ-relation[V] (fun i a =>
      a = transferLabel A T U g.length g.code (zget I i)) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₅.comp (F := transferLabel A)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  obtain ⟨J,get⟩ := array_choice (n := s) ar (fun _ _ => ⟨_,rfl⟩)
  refine ⟨J,?_,get⟩
  intro i hi
  rw [get i hi]
  exact go.label (old i hi)

theorem Maps.append (mov : Maps A s T I U J g) (ok : Names A s U J)
    (ha : usable A U a) :
    ∃ L, Names A (s+1) U L ∧ Maps A s T I U L g ∧ zget L s = a := by
  obtain ⟨L,earlier,last⟩ := append_value J s a
  refine ⟨L,?_,fun i hi => (earlier i hi).trans (mov i hi),last⟩
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
  · rw [earlier i lt]
    exact ok i lt
  rwa [last]

/-- Only the old portions are constrained. The target may already have
new records and new addresses, and the column and all values can change. -/
structure Shift (A : Trial V) (D m s : V) (F₀ F₁ : Page V) (g : Word A) : Prop where
  move : Move A F₀.col F₁.col g
  codes : ∀ i < m, zget F₁.codes i = zget F₀.codes i
  ledger : Carries A D F₀.codes m F₀.col F₀.entries F₁.col F₁.entries g
  names : Maps A s F₀.col F₀.names F₁.col F₁.names g

theorem Shift.restrict (go : Shift A D m s F₀ F₁ g) (hi : i ≤ m) (hj : j ≤ s) :
    Shift A D i j F₀ F₁ g :=
  ⟨go.move,fun _ hk => go.codes _ (hk.trans_le hi),fun _ hk => go.ledger _ (hk.trans_le hi),
    fun _ hk => go.names _ (hk.trans_le hj)⟩

/-- Semantic conditions, closed under simultaneous transport. This does
not assert uniform arithmetic definability of the predicate across trials. -/
structure Condition (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (m s : V) where
  holds : Trial V → V → V → Page V → Prop
  carry : ∀ {A D b F₀ F₁ g}, Shift A D m s F₀ F₁ g → holds A D b F₀ → holds A D b F₁

def Condition.both (P Q : Condition V m s) : Condition V m s where
  holds A D b F₀ := P.holds A D b F₀ ∧ Q.holds A D b F₀
  carry go ok := ⟨P.carry go ok.1,Q.carry go ok.2⟩

def Condition.more (P : Condition V m s) (hi : m ≤ i) (hj : s ≤ j) : Condition V i j where
  holds := P.holds
  carry go := P.carry (go.restrict hi hj)

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
