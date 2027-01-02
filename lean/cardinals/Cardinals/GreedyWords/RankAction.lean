module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.ModelTheory.ElementaryMaps

/-! Elementary embeddings of (V_θ, ∈, A ∩ V_θ). Derive the finite set
operations directly by formulas, without requiring these levels to satisfy Z. -/

@[expose] public section

namespace Cardinals.GreedyWords.Rank
noncomputable section
open FirstOrder FirstOrder.Language ZFSet Order
universe u

inductive Symbol : ℕ → Type
  | mem : Symbol 2
  | mark : Symbol 1

def lang : Language := ⟨fun _ => Empty, Symbol⟩

structure Point (A : Set ZFSet.{u}) (θ : Ordinal.{u}) where
  val : ZFSet.{u}
  bound : val.rank < θ

variable {A : Set ZFSet.{u}} {θ η : Ordinal.{u}}

theorem Point.in_level (x : Point A θ) : x.val ∈ V_ θ :=
  mem_vonNeumann.mpr x.bound

theorem Point.ext {x y : Point A θ} : x.val = y.val → x = y := by
  cases x; cases y; exact fun e => by cases e; rfl

def interpret : ∀ {n}, Symbol n → (Fin n → Point A θ) → Prop
  | _, .mem, v => (v 0).val ∈ (v 1).val
  | _, .mark, v => (v 0).val ∈ A

instance : lang.Structure (Point A θ) where
  funMap := fun {_} f => nomatch f
  RelMap := interpret

def ord (A : Set ZFSet.{u}) {x : Ordinal.{u}} (h : x < θ) : Point A θ :=
  ⟨x.toZFSet, by rwa [Ordinal.rank_toZFSet]⟩

abbrev Map (A : Set ZFSet.{u}) (θ η : Ordinal.{u}) :=
  Point A θ ↪ₑ[lang] Point A η

/-- One critical point per predicate, with no cofinality assumption.
A is only read on the two segments. The critical image contains θ. -/
def Extendibility (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set ZFSet.{u}, ∃ p < κ.ord, ∀ θ : Ordinal.{u}, ∀ hp : p < θ, θ < κ.ord →
    ∃ η < κ.ord, ∃ j : Map A θ η,
      (∀ x : Ordinal.{u}, ∀ hx : x < p,
        (j (ord A (hx.trans hp))).val = x.toZFSet) ∧
      θ.toZFSet ∈ (j (ord A hp)).val

variable (j : Map A θ η)

/-- The graph on external sets records source and target membership. -/
def Acts (x y : ZFSet.{u}) : Prop :=
  ∃ a : Point A θ, a.val = x ∧ (j a).val = y

theorem acts_ord {x : Ordinal.{u}} (h : x < θ) :
    Acts j x.toZFSet (j (ord A h)).val := ⟨_,rfl,rfl⟩

namespace Acts
variable {j} {x y x' y' : ZFSet.{u}}

theorem unique (h : Acts j x y) (k : Acts j x y') : y = y' := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,e,rfl⟩ := k
  rw [Point.ext e]

theorem target (h : Acts j x y) : y.rank < η := by
  obtain ⟨a,_,rfl⟩ := h
  exact (j a).bound

theorem mem (h : Acts j x x') (k : Acts j y y') : x ∈ y ↔ x' ∈ y' := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact (j.map_rel (n := 2) Symbol.mem ![a,b]).symm

theorem mark (h : Acts j x x') : x ∈ A ↔ x' ∈ A := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact (j.map_rel (n := 1) Symbol.mark ![a]).symm

end Acts

open Term
def member (s t : lang.Term (Fin 3 ⊕ Fin 1)) : lang.BoundedFormula (Fin 3) 1 :=
  Relations.boundedFormula₂ (L := lang) (n := 1) Symbol.mem s t

def emptyFormula : lang.Formula (Fin 3) :=
  (member (var (.inr (Fin.last 0))) (var (.inl 0))).not.all

def doubletonFormula : lang.Formula (Fin 3) :=
  let z : lang.Term (Fin 3 ⊕ Fin 1) := var (.inr (Fin.last 0))
  ((member z (var (.inl 0))).iff
    (z.bdEqual (var (.inl 1)) ⊔ z.bdEqual (var (.inl 2)))).all

theorem empty_iff (v : Fin 3 → Point A θ) :
    emptyFormula.Realize v ↔ (v 0).val = ∅ := by
  simp only [emptyFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, member]
  change (∀ z : Point A θ, z.val ∉ (v 0).val) ↔ _
  rw [ZFSet.eq_empty]
  exact ⟨fun h z hz => h ⟨z,(rank_lt_of_mem hz).trans (v 0).bound⟩ hz,
    fun h z => h z.val⟩

theorem doubleton_iff (v : Fin 3 → Point A θ) :
    doubletonFormula.Realize v ↔ (v 0).val = {(v 1).val, (v 2).val} := by
  simp only [doubletonFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    member, realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
  change (∀ z : Point A θ, z.val ∈ (v 0).val ↔ z = v 1 ∨ z = v 2) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_pair]
    constructor
    · intro hz
      let w : Point A θ := ⟨z, (rank_lt_of_mem hz).trans (v 0).bound⟩
      exact ((h w).mp hz).imp (congrArg Point.val) (congrArg Point.val)
    · rintro (rfl | rfl)
      · exact (h _).mpr (.inl rfl)
      · exact (h _).mpr (.inr rfl)
  · intro e z
    rw [e, mem_pair]
    exact or_congr ⟨Point.ext, congrArg Point.val⟩ ⟨Point.ext, congrArg Point.val⟩

namespace Acts
variable {j} {x y x' y' : ZFSet.{u}}

theorem empty (ht : 0 < θ) : Acts j ∅ ∅ := by
  let a : Point A θ := ⟨∅, by rwa [rank_empty]⟩
  exact ⟨a,rfl,(empty_iff _).mp ((j.map_formula emptyFormula ![a,a,a]).mpr
    ((empty_iff _).mpr rfl))⟩

theorem doubleton (ht : IsSuccLimit θ) (hx : Acts j x x') (hy : Acts j y y') :
    Acts j {x,y} {x',y'} := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  let w : Point A θ := ⟨{a.val,b.val}, by
    rw [rank_pair]
    exact max_lt (ht.succ_lt a.bound) (ht.succ_lt b.bound)⟩
  exact ⟨w,rfl,(doubleton_iff _).mp ((j.map_formula doubletonFormula ![w,a,b]).mpr
    ((doubleton_iff _).mpr rfl))⟩

theorem singleton (ht : IsSuccLimit θ) (hx : Acts j x x') : Acts j {x} {x'} := by
  simpa only [pair_eq_singleton] using doubleton ht hx hx

theorem ordered (ht : IsSuccLimit θ) (hx : Acts j x x') (hy : Acts j y y') :
    Acts j (pair x y) (pair x' y') :=
  doubleton ht (singleton ht hx) (doubleton ht hx hy)

end Acts
end
end Cardinals.GreedyWords.Rank
