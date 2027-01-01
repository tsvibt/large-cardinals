module
public import Replay.WLang

@[expose] public section

/-! Set functions, ordinals and rank levels in the object language.
The semantic predicates use only the model's own sets, even for the
graph witnessing the rank recursion. Membership need not be well
founded in the ambient metatheory. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

def subset (a b : ℕ) : Pred :=
  allP fun x => imp (mem x a) (mem x b)

def transitive (a : ℕ) : Pred :=
  allP fun x => imp (mem x a) (subset x a)

def zero (a : ℕ) : Pred :=
  allP fun x => neg (mem x a)

def successor (a b : ℕ) : Pred :=
  allP fun x => iffP (mem x b) (disj (mem x a) (eqv x a))

def power (a b : ℕ) : Pred :=
  allP fun x => iffP (mem x b) (subset x a)

def unordered (x y z : ℕ) : Pred :=
  allP fun t => iffP (mem t z) (disj (eqv t x) (eqv t y))

/-- z = {{x}, {x,y}} -/
def pair (x y z : ℕ) : Pred :=
  exP fun u => exP fun v =>
    conj (unordered x x u) (conj (unordered x y v) (unordered u v z))

def app (f x y : ℕ) : Pred :=
  exP fun z => conj (mem z f) (pair x y z)

def funOn (f a : ℕ) : Pred :=
  let graph := allP fun p => imp (mem p f)
    (exP fun x => conj (mem x a) (exP fun y => pair x y p))
  let total := allP fun x => imp (mem x a)
    (exP fun y => conj (app f x y)
      (allP fun z => imp (app f x z) (eqv z y)))
  conj graph total

def funTo (f a b : ℕ) : Pred :=
  conj (funOn f a) (allP fun x => allP fun y => imp (app f x y) (mem y b))

/-- The usual definition by a transitive set of transitive sets,
with comparability explicit. Foundation is among the fixed axioms. -/
def ordinal (a : ℕ) : Pred :=
  conj (transitive a) (allP fun x => imp (mem x a) (conj (transitive x)
    (allP fun y => imp (mem y a) (disj (mem x y) (disj (eqv x y) (mem y x))))))

def limit (a : ℕ) : Pred :=
  conj (ordinal a) (conj (neg (zero a))
    (allP fun x => imp (mem x a) (exP fun y => conj (mem y a) (mem x y))))

def omega (a : ℕ) : Pred :=
  conj (limit a) (allP fun x => imp (mem x a) (neg (limit x)))

def card (a : ℕ) : Pred :=
  conj (ordinal a) (allP fun b => imp (mem b a) (neg (exP fun f =>
    conj (funTo f b a) (allP fun y => imp (mem y a)
      (exP fun x => conj (mem x b) (app f x y))))))

/-- The graph h has domain d. For i in d it gives
V_i = ⋃_{j ∈ i} P(V_j). -/
def hierarchy (h d : ℕ) : Pred :=
  conj (funOn h d) (allP fun i => imp (mem i d) (allP fun v => imp (app h i v)
    (allP fun x => iffP (mem x v) (exP fun j => conj (mem j i)
      (exP fun u => conj (app h j u) (subset x u))))))

def level (a b : ℕ) : Pred :=
  conj (ordinal a) (exP fun d => conj (successor a d)
    (exP fun h => conj (hierarchy h d) (app h a b)))

variable {D : Type} (R : D → D → Prop)

def SubsetOf (a b : D) := ∀ x, R x a → R x b
def TransitiveSet (a : D) := ∀ x, R x a → SubsetOf R x a
def EmptySet (a : D) := ∀ x, ¬ R x a
def Successor (a b : D) := ∀ x, R x b ↔ R x a ∨ x = a
def Power (a b : D) := ∀ x, R x b ↔ SubsetOf R x a
def Unordered (x y z : D) := ∀ t, R t z ↔ t = x ∨ t = y
def Pair (x y z : D) := ∃ u v, Unordered R x x u ∧ Unordered R x y v ∧ Unordered R u v z
def App (f x y : D) := ∃ z, R z f ∧ Pair R x y z
def FunOn (f a : D) :=
  (∀ p, R p f → ∃ x, R x a ∧ ∃ y, Pair R x y p) ∧
  (∀ x, R x a → ∃! y, App R f x y)
def FunTo (f a b : D) := FunOn R f a ∧ ∀ x y, App R f x y → R y b

def Ordinal (a : D) :=
  TransitiveSet R a ∧
  ∀ x, R x a → TransitiveSet R x ∧ ∀ y, R y a → R x y ∨ x = y ∨ R y x
def LimitOrd (a : D) :=
  Ordinal R a ∧ ¬ EmptySet R a ∧ ∀ x, R x a → ∃ y, R y a ∧ R x y
def Omega (a : D) := LimitOrd R a ∧ ∀ x, R x a → ¬ LimitOrd R x
def Card (a : D) :=
  Ordinal R a ∧ ∀ b, R b a → ¬ ∃ f, FunTo R f b a ∧ ∀ y, R y a → ∃ x, R x b ∧ App R f x y

def Hierarchy (h d : D) :=
  FunOn R h d ∧ ∀ i, R i d → ∀ v, App R h i v →
    ∀ x, R x v ↔ ∃ j, R j i ∧ ∃ u, App R h j u ∧ SubsetOf R x u

def Level (a b : D) :=
  Ordinal R a ∧ ∃ d, Successor R a d ∧ ∃ h, Hierarchy R h d ∧ App R h a b

variable (s : ℕ → D)

theorem subset_eval {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (subset a b n).eval R s ↔ SubsetOf R (s a) (s b) := by
  simp (disch := omega) only [subset,SubsetOf,allP_eval,imp_eval,mem_eval,assign_same,
    assign_lt]

theorem transitive_eval {a n : ℕ} (ha : a < n) :
    (transitive a n).eval R s ↔ TransitiveSet R (s a) := by
  simp (disch := omega) only [transitive,TransitiveSet,allP_eval,imp_eval,mem_eval,subset_eval,
    assign_same,assign_lt]

theorem zero_eval {a n : ℕ} (ha : a < n) :
    (zero a n).eval R s ↔ EmptySet R (s a) := by
  simp (disch := omega) only [zero,EmptySet,allP_eval,neg_eval,mem_eval,assign_same,assign_lt]

theorem successor_eval {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (successor a b n).eval R s ↔ Successor R (s a) (s b) := by
  simp (disch := omega) only [successor,Successor,allP_eval,iffP_eval,mem_eval,disj_eval,
    eqv_eval,assign_same,assign_lt]

theorem power_eval {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (power a b n).eval R s ↔ Power R (s a) (s b) := by
  simp (disch := omega) only [power,Power,allP_eval,iffP_eval,mem_eval,subset_eval,assign_same,
    assign_lt]

theorem unordered_eval {x y z n : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    (unordered x y z n).eval R s ↔ Unordered R (s x) (s y) (s z) := by
  simp (disch := omega) only [unordered,Unordered,allP_eval,iffP_eval,mem_eval,disj_eval,
    eqv_eval,assign_same,assign_lt]

theorem pair_eval {x y z n : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    (pair x y z n).eval R s ↔ Pair R (s x) (s y) (s z) := by
  simp (disch := omega) only [pair,Pair,exP_eval,conj_eval,unordered_eval,assign_same,
    assign_lt]

theorem app_eval {f x y n : ℕ} (hf : f < n) (hx : x < n) (hy : y < n) :
    (app f x y n).eval R s ↔ App R (s f) (s x) (s y) := by
  simp (disch := omega) only [app,App,exP_eval,conj_eval,mem_eval,pair_eval,assign_same,
    assign_lt]

theorem funOn_eval {f a n : ℕ} (hf : f < n) (ha : a < n) :
    (funOn f a n).eval R s ↔ FunOn R (s f) (s a) := by
  simp (disch := omega) only [funOn,FunOn,ExistsUnique,conj_eval,allP_eval,imp_eval,mem_eval,
    exP_eval,pair_eval,app_eval,eqv_eval,assign_same,assign_lt]

theorem funTo_eval {f a b n : ℕ} (hf : f < n) (ha : a < n) (hb : b < n) :
    (funTo f a b n).eval R s ↔ FunTo R (s f) (s a) (s b) := by
  simp (disch := omega) only [funTo,FunTo,conj_eval,funOn_eval,allP_eval,imp_eval,app_eval,
    mem_eval,assign_same,assign_lt]

theorem ordinal_eval {a n : ℕ} (ha : a < n) :
    (ordinal a n).eval R s ↔ Ordinal R (s a) := by
  simp (disch := omega) only [ordinal,Ordinal,conj_eval,transitive_eval,allP_eval,imp_eval,
    mem_eval,disj_eval,eqv_eval,assign_same,assign_lt]

theorem limit_eval {a n : ℕ} (ha : a < n) :
    (limit a n).eval R s ↔ LimitOrd R (s a) := by
  simp (disch := omega) only [limit,LimitOrd,conj_eval,ordinal_eval,neg_eval,zero_eval,
    allP_eval,imp_eval,mem_eval,exP_eval,assign_same,assign_lt]

theorem omega_eval {a n : ℕ} (ha : a < n) :
    (omega a n).eval R s ↔ Omega R (s a) := by
  simp (disch := omega) only [omega,Omega,conj_eval,limit_eval,allP_eval,imp_eval,mem_eval,
    neg_eval,assign_same,assign_lt]

theorem card_eval {a n : ℕ} (ha : a < n) :
    (card a n).eval R s ↔ Card R (s a) := by
  simp (disch := omega) only [card,Card,conj_eval,ordinal_eval,allP_eval,imp_eval,mem_eval,
    neg_eval,exP_eval,funTo_eval,app_eval,assign_same,assign_lt]

theorem hierarchy_eval {h d n : ℕ} (hh : h < n) (hd : d < n) :
    (hierarchy h d n).eval R s ↔ Hierarchy R (s h) (s d) := by
  simp (disch := omega) only [hierarchy,Hierarchy,conj_eval,funOn_eval,allP_eval,imp_eval,
    mem_eval,app_eval,iffP_eval,exP_eval,subset_eval,assign_same,assign_lt]

theorem level_eval {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (level a b n).eval R s ↔ Level R (s a) (s b) := by
  simp (disch := omega) only [level,Level,conj_eval,ordinal_eval,exP_eval,successor_eval,
    hierarchy_eval,app_eval,assign_same,assign_lt]

end Replay.Refutation.Hilbert.W
