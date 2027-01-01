module
public import Replay.WRank

@[expose] public section

/-! A first-order test for a set-sized elementary embedding.

Use a relation on pairs of predicates on assignments. Start with the
atomic cylinders and falsity. Close under pointwise implication and
universal quantification of one coordinate. Agreement on matching
tuples must hold throughout the relation. Predicates may contain
arbitrary junk outside the appropriate assignment space.

In ZFC one can take the pairs defined by the same finite formula on
the two structures. The outgoing direction only needs finite changes
of assignments, even if the internal omega is nonstandard. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

namespace Cyl

def away (o s t i : ℕ) : Pred :=
  allP fun k => imp (mem k o) (imp (neg (eqv k i))
    (allP fun x => imp (app s k x) (app t k x)))

def mapped (j o s t : ℕ) : Pred :=
  allP fun k => imp (mem k o)
    (allP fun x => imp (app s k x) (allP fun y => imp (app j x y) (app t k y)))

def sameAt (o a p i k : ℕ) : Pred :=
  allP fun s => imp (funTo s o a)
    (allP fun x => imp (app s i x)
      (allP fun y => imp (app s k y) (iffP (mem s p) (eqv x y))))

def memberAt (o a p i k : ℕ) : Pred :=
  allP fun s => imp (funTo s o a)
    (allP fun x => imp (app s i x)
      (allP fun y => imp (app s k y) (iffP (mem s p) (mem x y))))

def never (o a p : ℕ) : Pred :=
  allP fun s => imp (funTo s o a) (neg (mem s p))

def implies (o a p u w : ℕ) : Pred :=
  allP fun s => imp (funTo s o a) (iffP (mem s w) (imp (mem s p) (mem s u)))

def quantify (o a p i u : ℕ) : Pred :=
  allP fun s => imp (funTo s o a) (iffP (mem s u)
    (allP fun t => imp (funTo t o a) (imp (away o s t i) (mem t p))))

def hasFalse (o a b r : ℕ) : Pred :=
  exP fun p => exP fun q => conj (app r p q) (conj (never o a p) (never o b q))

def hasEq (o a b r : ℕ) : Pred :=
  allP fun i => imp (mem i o) (allP fun k => imp (mem k o)
    (exP fun p => exP fun q => conj (app r p q)
      (conj (sameAt o a p i k) (sameAt o b q i k))))

def hasMem (o a b r : ℕ) : Pred :=
  allP fun i => imp (mem i o) (allP fun k => imp (mem k o)
    (exP fun p => exP fun q => conj (app r p q)
      (conj (memberAt o a p i k) (memberAt o b q i k))))

def hasImp (o a b r : ℕ) : Pred :=
  allP fun p => allP fun q => imp (app r p q)
    (allP fun u => allP fun v => imp (app r u v)
      (exP fun w => exP fun z => conj (app r w z)
        (conj (implies o a p u w) (implies o b q v z))))

def hasAll (o a b r : ℕ) : Pred :=
  allP fun p => allP fun q => imp (app r p q)
    (allP fun i => imp (mem i o)
      (exP fun u => exP fun v => conj (app r u v)
        (conj (quantify o a p i u) (quantify o b q i v))))

def agrees (j o a b r : ℕ) : Pred :=
  allP fun p => allP fun q => imp (app r p q)
    (allP fun s => imp (funTo s o a) (allP fun t => imp (funTo t o b)
      (imp (mapped j o s t) (iffP (mem s p) (mem t q)))))

def closed (j o a b r : ℕ) : Pred :=
  conj (hasFalse o a b r) (conj (hasEq o a b r) (conj (hasMem o a b r)
    (conj (hasImp o a b r) (conj (hasAll o a b r) (agrees j o a b r)))))

variable {D : Type} (R : D → D → Prop)

def Away (o s t i : D) := ∀ k, R k o → k ≠ i → ∀ x, App R s k x → App R t k x

def Mapped (j o s t : D) :=
  ∀ k, R k o → ∀ x, App R s k x → ∀ y, App R j x y → App R t k y

def SameAt (o a p i k : D) :=
  ∀ s, FunTo R s o a → ∀ x, App R s i x → ∀ y, App R s k y → (R s p ↔ x = y)

def MemberAt (o a p i k : D) :=
  ∀ s, FunTo R s o a → ∀ x, App R s i x → ∀ y, App R s k y → (R s p ↔ R x y)

def Never (o a p : D) := ∀ s, FunTo R s o a → ¬ R s p

def Implies (o a p u w : D) := ∀ s, FunTo R s o a → (R s w ↔ (R s p → R s u))

def Quantify (o a p i u : D) :=
  ∀ s, FunTo R s o a → (R s u ↔ ∀ t, FunTo R t o a → Away R o s t i → R t p)

def HasFalse (o a b r : D) :=
  ∃ p q, App R r p q ∧ Never R o a p ∧ Never R o b q

def HasEq (o a b r : D) :=
  ∀ i, R i o → ∀ k, R k o → ∃ p q, App R r p q ∧ SameAt R o a p i k ∧ SameAt R o b q i k

def HasMem (o a b r : D) :=
  ∀ i, R i o → ∀ k, R k o →
    ∃ p q, App R r p q ∧ MemberAt R o a p i k ∧ MemberAt R o b q i k

def HasImp (o a b r : D) :=
  ∀ p q, App R r p q → ∀ u v, App R r u v →
    ∃ w z, App R r w z ∧ Implies R o a p u w ∧ Implies R o b q v z

def HasAll (o a b r : D) :=
  ∀ p q, App R r p q → ∀ i, R i o →
    ∃ u v, App R r u v ∧ Quantify R o a p i u ∧ Quantify R o b q i v

def Agrees (j o a b r : D) :=
  ∀ p q, App R r p q → ∀ s, FunTo R s o a → ∀ t, FunTo R t o b →
    Mapped R j o s t → (R s p ↔ R t q)

def Closed (j o a b r : D) :=
  HasFalse R o a b r ∧ HasEq R o a b r ∧ HasMem R o a b r ∧
    HasImp R o a b r ∧ HasAll R o a b r ∧ Agrees R j o a b r

variable (σ : ℕ → D)

theorem away_eval {o s t i n : ℕ}
    (ho : o < n) (hs : s < n) (ht : t < n) (hi : i < n) :
    (away o s t i n).eval R σ ↔ Away R (σ o) (σ s) (σ t) (σ i) := by
  simp (disch := omega) only [away, Away, allP_eval, imp_eval, mem_eval, neg_eval, eqv_eval,
    app_eval, assign_same, assign_lt]

theorem mapped_eval {j o s t n : ℕ}
    (hj : j < n) (ho : o < n) (hs : s < n) (ht : t < n) :
    (mapped j o s t n).eval R σ ↔ Mapped R (σ j) (σ o) (σ s) (σ t) := by
  simp (disch := omega) only [mapped, Mapped, allP_eval, imp_eval, mem_eval, app_eval,
    assign_same, assign_lt]

theorem sameAt_eval {o a p i k n : ℕ}
    (ho : o < n) (ha : a < n) (hp : p < n) (hi : i < n) (hk : k < n) :
    (sameAt o a p i k n).eval R σ ↔ SameAt R (σ o) (σ a) (σ p) (σ i) (σ k) := by
  simp (disch := omega) only [sameAt, SameAt, allP_eval, imp_eval, funTo_eval, app_eval,
    iffP_eval, mem_eval, eqv_eval, assign_same, assign_lt]

theorem memberAt_eval {o a p i k n : ℕ}
    (ho : o < n) (ha : a < n) (hp : p < n) (hi : i < n) (hk : k < n) :
    (memberAt o a p i k n).eval R σ ↔ MemberAt R (σ o) (σ a) (σ p) (σ i) (σ k) := by
  simp (disch := omega) only [memberAt, MemberAt, allP_eval, imp_eval, funTo_eval, app_eval,
    iffP_eval, mem_eval, assign_same, assign_lt]

theorem never_eval {o a p n : ℕ}
    (ho : o < n) (ha : a < n) (hp : p < n) :
    (never o a p n).eval R σ ↔ Never R (σ o) (σ a) (σ p) := by
  simp (disch := omega) only [never, Never, allP_eval, imp_eval, funTo_eval, neg_eval, mem_eval,
    assign_same, assign_lt]

theorem implies_eval {o a p u w n : ℕ}
    (ho : o < n) (ha : a < n) (hp : p < n) (hu : u < n) (hw : w < n) :
    (implies o a p u w n).eval R σ ↔ Implies R (σ o) (σ a) (σ p) (σ u) (σ w) := by
  simp (disch := omega) only [implies, Implies, allP_eval, imp_eval, funTo_eval, iffP_eval,
    mem_eval, assign_same, assign_lt]

theorem quantify_eval {o a p i u n : ℕ}
    (ho : o < n) (ha : a < n) (hp : p < n) (hi : i < n) (hu : u < n) :
    (quantify o a p i u n).eval R σ ↔ Quantify R (σ o) (σ a) (σ p) (σ i) (σ u) := by
  simp (disch := omega) only [quantify, Quantify, allP_eval, imp_eval, funTo_eval, iffP_eval,
    mem_eval, away_eval, assign_same, assign_lt]

theorem hasFalse_eval {o a b r n : ℕ}
    (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (hasFalse o a b r n).eval R σ ↔ HasFalse R (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [hasFalse, HasFalse, exP_eval, conj_eval, app_eval, never_eval,
    assign_same, assign_lt]

theorem hasEq_eval {o a b r n : ℕ}
    (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (hasEq o a b r n).eval R σ ↔ HasEq R (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [hasEq, HasEq, allP_eval, imp_eval, mem_eval, exP_eval, conj_eval,
    app_eval, sameAt_eval, assign_same, assign_lt]

theorem hasMem_eval {o a b r n : ℕ}
    (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (hasMem o a b r n).eval R σ ↔ HasMem R (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [hasMem, HasMem, allP_eval, imp_eval, mem_eval, exP_eval, conj_eval,
    app_eval, memberAt_eval, assign_same, assign_lt]

theorem hasImp_eval {o a b r n : ℕ}
    (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (hasImp o a b r n).eval R σ ↔ HasImp R (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [hasImp, HasImp, allP_eval, imp_eval, app_eval, exP_eval, conj_eval,
    implies_eval, assign_same, assign_lt]

theorem hasAll_eval {o a b r n : ℕ}
    (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (hasAll o a b r n).eval R σ ↔ HasAll R (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [hasAll, HasAll, allP_eval, imp_eval, app_eval, mem_eval, exP_eval,
    conj_eval, quantify_eval, assign_same, assign_lt]

theorem agrees_eval {j o a b r n : ℕ}
    (hj : j < n) (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (agrees j o a b r n).eval R σ ↔ Agrees R (σ j) (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [agrees, Agrees, allP_eval, imp_eval, app_eval, funTo_eval,
    mapped_eval, iffP_eval, mem_eval, assign_same, assign_lt]

theorem closed_eval {j o a b r n : ℕ}
    (hj : j < n) (ho : o < n) (ha : a < n) (hb : b < n) (hr : r < n) :
    (closed j o a b r n).eval R σ ↔ Closed R (σ j) (σ o) (σ a) (σ b) (σ r) := by
  simp (disch := omega) only [closed, Closed, conj_eval, hasFalse_eval, hasEq_eval, hasMem_eval,
    hasImp_eval, hasAll_eval, agrees_eval]

end Cyl

def elementary (j a b : ℕ) : Pred :=
  conj (funTo j a b) (exP fun o => conj (omega o) (exP fun r => Cyl.closed j o a b r))

variable {D : Type} (R : D → D → Prop) (σ : ℕ → D)

def Elementary (j a b : D) :=
  FunTo R j a b ∧ ∃ o, Omega R o ∧ ∃ r, Cyl.Closed R j o a b r

theorem elementary_eval {j a b n : ℕ} (hj : j < n) (ha : a < n) (hb : b < n) :
    (elementary j a b n).eval R σ ↔ Elementary R (σ j) (σ a) (σ b) := by
  simp (disch := omega) only [elementary, Elementary, conj_eval, funTo_eval, exP_eval,
    omega_eval, Cyl.closed_eval, assign_same, assign_lt]

end Replay.Refutation.Hilbert.W
