module

public import Cardinals.FourthMark.Reduction
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Separate compactness layer. Use one free ultrafilter on the dimension indices.
The successive eventualities are ordered, so no uniform rate of growth of the
selected columns is needed. The reply to a query stream can depend on the entire
stream. In particular it need not come from pointwise total oracles.
-/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark
open Filter

abbrev U := hyperfilter ℕ

def Common (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ a in atTop, ∀ᶠ h in atTop, ∀ᶠ i in U, P a h i

variable {P Q : ℕ → ℕ → ℕ → Prop}

theorem Common.both (p : Common P) (q : Common Q) : Common (fun a h i => P a h i ∧ Q a h i) :=
  (Eventually.and p q).mono fun _ r => (r.1.and r.2).mono fun _ t => t.1.and t.2

theorem Common.map (p : Common P) (imp : ∀ a h i, P a h i → Q a h i) : Common Q :=
  Eventually.mono p fun a h => h.mono fun b i => i.mono (imp a b)

theorem common_const {R : ℕ → Prop} (r : ∀ᶠ i in U, R i) :
    Common (fun _ _ i => R i) :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ => r

theorem Common.choose (p : Common P) (k : ℕ) (n : ℕ → ℕ) (big : ∀ i, i ≤ n i) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ n i ∧ P a h i := by
  obtain ⟨a,ha,pa⟩ := ((eventually_ge_atTop k).and p).exists
  obtain ⟨h,hh,ph⟩ := ((eventually_ge_atTop (a+1)).and pa).exists
  have e : ∀ᶠ i in U, h ≤ i := (eventually_ge_atTop h).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨a,h,ha,hh,(e.mono fun i hi => hi.trans (big i)).and ph⟩

variable {k n a h : ℕ} {s : Bool}

def ConsistentPair (a h : ℕ) (p : Start k n) (S : Col k n) (q : Start k n) (T : Col k n) :=
  p.1 = q.1 → Advance a h p S → Advance a h q T → S = T

theorem ConsistentPair.flip {p q : Start k n} {S T : Col k n}
    (e : ConsistentPair a h p S q T) : ConsistentPair a h q T p S :=
  fun eq aq ap => (e eq.symm ap aq).symm

def Linked (a h : ℕ) (K : Finset (Start k n)) (f : Start k n → Col k n)
    (p : Start k n) (S : Col k n) :=
  ∀ q ∈ K, ConsistentPair a h q (f q) p S

theorem Linked.add {K f} {p q : Start k n} {S T : Col k n}
    (old : Linked a h K f q T) (e : ConsistentPair a h p S q T) :
    Linked a h (insert p K) (Function.update f p S) q T := by
  intro z hz
  by_cases eq : z = p
  · subst z
    rwa [Function.update_self]
  rw [Function.update_of_ne eq]
  exact old z ((Finset.mem_insert.mp hz).resolve_left eq)

theorem Ready.add {F : Family k n} {σ : Strategy s n} {K f} {p : Start k n} {S : Col k n}
    (old : Ready F σ a h K f) (link : Linked a h K f p S)
    (ok : Legal F σ p ∧ (Stop a h p S ∨ Moving F s a h p S)) :
    Ready F σ a h (insert p K) (Function.update f p S) := by
  constructor
  · intro q hq
    by_cases eq : q = p
    · subst q
      rwa [Function.update_self]
    rw [Function.update_of_ne eq]
    exact old.1 q ((Finset.mem_insert.mp hq).resolve_left eq)
  intro q hq r hr
  by_cases eq : r = p
  · subst r
    rw [Function.update_self]
    exact link.add (show ConsistentPair a h p S p S from fun _ _ _ => rfl) q hq
  rw [Function.update_of_ne eq]
  have mem := (Finset.mem_insert.mp hr).resolve_left eq
  have prev : Linked a h K f r (f r) := fun z hz => old.2 z hz r mem
  exact prev.add (link r mem).flip q hq

structure Series (k : ℕ) (s : Bool) where
  dim : ℕ → ℕ
  big : ∀ i, i ≤ dim i
  hk : 4 ≤ k
  hn : ∀ i, k < dim i
  fam : ∀ i, Family k (dim i)
  strat : ∀ i, Strategy s (dim i)

namespace Series
variable (B : Series k s)
abbrev Query := (i : ℕ) → Start k (B.dim i)
abbrev Reply := (i : ℕ) → Col k (B.dim i)
abbrev Known := (i : ℕ) → Finset (Start k (B.dim i))
abbrev Table := (i : ℕ) → Start k (B.dim i) → Col k (B.dim i)

def Valid (p : B.Query) := ∀ᶠ i in U, Legal (B.fam i) (B.strat i) (p i)

/-- Only one- and two-query facts, with cuts allowed to depend on the queries. -/
structure Policy where
  ans : B.Query → B.Reply
  one : ∀ p, B.Valid p → Common fun a h i =>
    Stop a h (p i) (ans p i) ∨ Moving (B.fam i) s a h (p i) (ans p i)
  two : ∀ p q, B.Valid p → B.Valid q → Common fun a h i =>
    ConsistentPair a h (p i) (ans p i) (q i) (ans q i)

variable {B}
def Stable (A : B.Policy) (K : B.Known) (f : B.Table) :=
  (Common fun a h i => Ready (B.fam i) (B.strat i) a h (K i) (f i)) ∧
  ∀ p, B.Valid p → Common fun a h i => Linked a h (K i) (f i) (p i) (A.ans p i)

theorem Stable.step {A : B.Policy} {K : B.Known} {f : B.Table} {p : B.Query}
    (old : Stable A K f) (hp : B.Valid p) :
    Stable A (fun i => insert (p i) (K i)) (fun i => Function.update (f i) (p i) (A.ans p i)) := by
  constructor
  · apply ((old.1.both (old.2 p hp)).both ((common_const hp).both (A.one p hp))).map
    exact fun _ _ _ t => t.1.1.add t.1.2 t.2
  intro q hq
  exact ((old.2 q hq).both (A.two p q hp hq)).map fun _ _ _ t => t.1.add t.2

end Series
end Cardinals.FourthMark
