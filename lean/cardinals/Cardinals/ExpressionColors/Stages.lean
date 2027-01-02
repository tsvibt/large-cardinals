module

public import Cardinals.ExpressionColors.Marks
public import Cardinals.ExpressionColors.Encoding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-! Part A §§1–2 at standard naturals. Each solution is an assignment
on a finite set of terms. Compactness here is classical. -/
@[expose] public section
namespace Cardinals.ExpressionColors

open Filter
variable {k s : Nat}

/-- Five slots suffice even for (C3). Unused slots repeat a term. -/
structure Probe (k : Nat) where
  a : Expr k
  b : Expr k
  c : Expr k
  d : Expr k
  e : Expr k
  accept : Nat → Nat → Nat → Nat → Nat → Prop

namespace Probe

def eq (a b : Expr k) : Probe k := ⟨a,b,a,a,a, fun x y _ _ _ => x = y⟩

def holds (P : Probe k) (h : Expr k → Nat) :=
  P.accept (h P.a) (h P.b) (h P.c) (h P.d) (h P.e)

def support (P : Probe k) : Finset (Expr k) := {P.a, P.b, P.c, P.d, P.e}

theorem agree (P : Probe k) {h g : Expr k → Nat} (p : P.holds h)
    (eq : ∀ t ∈ P.support, h t = g t) : P.holds g := by
  unfold holds at *
  rw [← eq P.a (by simp [support]), ← eq P.b (by simp [support]),
    ← eq P.c (by simp [support]), ← eq P.d (by simp [support]), ← eq P.e (by simp [support])]
  exact p

end Probe

def probe (M : Marks k s) : Constraint (Quad k) → Probe k
  | .unit C x => .eq (C.fill (.mul .e x)) (C.fill x)
  | .zero C x => .eq (C.fill (.mul x .e)) (C.fill .e)
  | .ld C x y z => .eq (C.fill (x.mul (y.mul z))) (C.fill ((x.mul y).mul (x.mul z)))
  | .closed x y => ⟨y, x.mul y, y, y, y, fun a b _ _ _ => a = s → b = s⟩
  | .test x y => ⟨x, y, x.cube y, x, y, fun a b c _ _ => c = s ↔ a ≤ b⟩
  | .mark q y =>
    let x := Term.letter q
    ⟨x, x.mul x, x.mul (x.mul x), y, x.mul y, fun a b c d e =>
      a = M.c (idx q 0) ∧ b = M.c (idx q 1) ∧ c = M.c (idx q 2) ∧
      (d < M.c (idx q 2) → e < M.c (idx q 3))⟩

structure Listing (k : Nat) where
  atIndex : Nat → Constraint (Quad k)
  onto : Function.Surjective atIndex

/-- Decode the constraint at each index. Fill gaps with the diagonal test at e. -/
def listing (k : Nat) : Listing k where
  atIndex n := (Encodable.decode n).getD (.test .e .e)
  onto c := ⟨Encodable.encode c, by simp [Encodable.encodek]⟩

def mentioned (L : Listing k) (M : Marks k s) (N : Nat) :=
  (Finset.range N).biUnion fun i => (probe M (L.atIndex i)).support

def extend {S : Finset (Expr k)} (f : S → Fin (s+1)) (t : Expr k) : Fin (s+1) :=
  if h : t ∈ S then f ⟨t,h⟩ else 0

def Stage (L : Listing k) (M : Marks k s) (N : Nat) : Prop :=
  ∃ f : ↥(mentioned L M N) → Fin (s+1),
    ∀ i < N, (probe M (L.atIndex i)).holds (fun t => (extend f t).val)

instance probeDec (M : Marks k s) (c : Constraint (Quad k)) (h : Expr k → Nat) :
    Decidable ((probe M c).holds h) := by
  cases c <;> simp only [probe, Probe.holds, Probe.eq] <;> infer_instance

instance stageDec (L : Listing k) (M : Marks k s) (N : Nat) : Decidable (Stage L M N) := by
  unfold Stage
  infer_instance

def FC (k : Nat) : Prop :=
  ∃ s, ∃ M : Marks k s, ∀ N, Stage (listing k) M N

/-- Exhaustive finite search for the default listing. -/
def stageTest (M : Marks k s) (N : Nat) : Bool :=
  decide (Stage (listing k) M N)

theorem fc_iff_tests (k : Nat) :
    FC k ↔ ∃ s, ∃ M : Marks k s, ∀ N, stageTest M N = true := by
  simp only [FC, stageTest, decide_eq_true_eq]

theorem Global.stage {M : Marks k s} (H : Global M) (L : Listing k) (N : Nat) :
    Stage L M N := by
  obtain ⟨h, R, letters⟩ := H
  have ok (c : Constraint (Quad k)) : (probe M c).holds h := by
    cases c with
    | unit C x => exact R.unit x C
    | zero C x => exact R.zero x C
    | ld C x y z => exact R.ld x y z C
    | closed x y => exact R.closed x y
    | test x y => exact R.test x y
    | mark q y => exact letters q y
  refine ⟨fun t => ⟨h t, Nat.lt_succ_of_le (R.bound _)⟩, fun i hi =>
    Probe.agree _ (ok _) ?_⟩
  intro t ht
  have mem : t ∈ mentioned L M N :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ht⟩
  simp [extend, mem]

theorem compact {L : Listing k} {M : Marks k s} (H : ∀ N, Stage L M N) : Global M := by
  let U := Ultrafilter.of (atTop : Filter Nat)
  let g (n : Nat) := extend (H n).choose
  have stabilizes (t : Expr k) : ∃ a : Fin (s+1), ∀ᶠ n in U, g n t = a :=
    (Ultrafilter.eventually_exists_iff (f := U)).mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  let h (t : Expr k) := (stabilizes t).choose.val
  have ok (c : Constraint (Quad k)) : (probe M c).holds h := by
    obtain ⟨i, rfl⟩ := L.onto c
    have large : ∀ᶠ n in U, i < n :=
      (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
    have agree : ∀ᶠ n in U, ∀ t ∈ (probe M (L.atIndex i)).support, (g n t).val = h t :=
      (eventually_all_finset _).mpr fun t _ =>
        (stabilizes t).choose_spec.mono fun _ e => congrArg Fin.val e
    obtain ⟨n, hn, eq⟩ := (large.and agree).exists
    exact Probe.agree _ ((H n).choose_spec i hn) eq
  exact ⟨h, ⟨fun t => Nat.le_of_lt_succ (stabilizes t).choose.isLt,
    fun x C => ok (.unit C x), fun x C => ok (.zero C x),
    fun x y z C => ok (.ld C x y z), fun x y => ok (.closed x y),
    fun x y => ok (.test x y)⟩, fun q y => ok (.mark q y)⟩

theorem stages_iff_global (L : Listing k) (M : Marks k s) :
    (∀ N, Stage L M N) ↔ Global M := ⟨compact, fun h => h.stage L⟩

end Cardinals.ExpressionColors
