module
public import Replay.CutArithmetic

@[expose] public section

/-! Bounded arithmetic on the common cut. Free variables are positions
in a list. A bounded quantifier inserts its witness at index 0. The
only extra closure required here is a fixed countable list of operations
on finite tuples of natural numbers, chosen independently of the cut. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Upper
noncomputable section

inductive ArTerm
  | var (i : ℕ)
  | zero
  | succ (t : ArTerm)
  | add (s t : ArTerm)
  | mul (s t : ArTerm)

inductive ArForm
  | eq (s t : ArTerm)
  | le (s t : ArTerm)
  | neg (φ : ArForm)
  | conj (φ ψ : ArForm)
  | bex (bound : ArTerm) (φ : ArForm)

def ArTerm.tag : ArTerm → Name
  | .var i => .app 0 [.app i []]
  | .zero => .app 1 []
  | .succ t => .app 2 [t.tag]
  | .add s t => .app 3 [s.tag,t.tag]
  | .mul s t => .app 4 [s.tag,t.tag]

theorem ArTerm.tag_inj {s t : ArTerm} (he : s.tag = t.tag) : s = t := by
  induction s generalizing t <;> cases t <;> simp_all [tag] <;> grind

def ArForm.tag : ArForm → Name
  | .eq s t => .app 0 [s.tag,t.tag]
  | .le s t => .app 1 [s.tag,t.tag]
  | .neg φ => .app 2 [φ.tag]
  | .conj φ ψ => .app 3 [φ.tag,ψ.tag]
  | .bex t φ => .app 4 [t.tag,φ.tag]

theorem ArForm.tag_inj {φ ψ : ArForm} (he : φ.tag = ψ.tag) : φ = ψ := by
  have iff' (s t : ArTerm) : s.tag = t.tag ↔ s = t :=
    ⟨ArTerm.tag_inj,congrArg ArTerm.tag⟩
  induction φ generalizing ψ <;> cases ψ <;> simp_all [tag] <;> grind

instance : Countable ArForm :=
  Function.Injective.countable (f := ArForm.tag) fun _ _ => ArForm.tag_inj
instance : Inhabited ArForm := ⟨.eq .zero .zero⟩

structure Operations (X : Type) where
  base : X
  next : X → X
  plus : X → X → X
  times : X → X → X

def ArTerm.eval {X : Type} (o : Operations X) (xs : List X) : ArTerm → X
  | .var i => xs.getD i o.base
  | .zero => o.base
  | .succ t => o.next (eval o xs t)
  | .add s t => o.plus (eval o xs s) (eval o xs t)
  | .mul s t => o.times (eval o xs s) (eval o xs t)

def ArForm.sat {X : Type} [LE X] (o : Operations X) (xs : List X) : ArForm → Prop
  | .eq s t => s.eval o xs = t.eval o xs
  | .le s t => s.eval o xs ≤ t.eval o xs
  | .neg φ => ¬sat o xs φ
  | .conj φ ψ => sat o xs φ ∧ sat o xs ψ
  | .bex t φ => ∃ y, y ≤ t.eval o xs ∧ sat o (y :: xs) φ

def natOps : Operations ℕ := ⟨0,Nat.succ,Nat.add,Nat.mul⟩

def witnessFor (φ : ArForm) (b : ℕ) (xs : List ℕ) : ℕ := by
  classical
  exact if e : ∃ y, y ≤ b ∧ φ.sat natOps (y :: xs) then Nat.find e else 0

theorem witnessFor_spec {φ : ArForm} {b : ℕ} {xs : List ℕ}
    (h : ∃ y, y ≤ b ∧ φ.sat natOps (y :: xs)) :
    witnessFor φ b xs ≤ b ∧ φ.sat natOps (witnessFor φ b xs :: xs) := by
  classical
  rw [witnessFor,dite_eq_left h]
  exact Nat.find_spec h

def enumerate : ℕ → ArForm := (exists_surjective_nat ArForm).choose

/-- Slot 0 supplies truncated subtraction. The other slots return the
least bounded witness for a fixed formula, or zero if none exists. -/
def boundedOp : ℕ → List ℕ → ℕ
  | 0, [x,y] => x-y
  | k+1, b :: xs => witnessFor (enumerate k) b xs
  | _, _ => 0

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

def HasBounded (G : Family d) : Prop :=
  ∀ (k : ℕ) (xs : List Name), ∃ y : Name, ∀ i,
    G.num y i = boundedOp k (xs.map fun x => G.num x i)

def cutOps (h : Arithmetic G) (hc : G.Cut I) : Operations (Subtype I) :=
  ⟨beginning hc,nextTime h.toRich hc,addTime h hc,mulTime h hc⟩

def coords (xs : List (Subtype I)) (i : ℕ) := xs.map fun x => coord x.val i

theorem term_agreement (h : Arithmetic G) (hc : G.Cut I)
    (t : ArTerm) (xs : List (Subtype I)) :
    ∀ᶠ i in U, coord (t.eval (cutOps h hc) xs).val i = t.eval natOps (coords xs i) := by
  induction t with
  | var j =>
    filter_upwards [beginning_eq hc] with i hi
    change coord (xs.getD j (beginning hc)).val i = (coords xs i).getD j 0
    unfold coords
    rw [← hi,getD_map (fun x : Subtype I => coord x.val i)]
  | zero => exact beginning_eq hc
  | succ t ih =>
    filter_upwards [nextTime_eq h.toRich hc (t.eval (cutOps h hc) xs),ih] with i hs ht
    exact hs.trans (congrArg Nat.succ ht)
  | add s t ihs iht =>
    filter_upwards [addTime_eq h hc (s.eval (cutOps h hc) xs) (t.eval (cutOps h hc) xs),ihs,iht]
      with i ha hs ht
    exact ha.trans (congrArg₂ Nat.add hs ht)
  | mul s t ihs iht =>
    filter_upwards [mulTime_eq h hc (s.eval (cutOps h hc) xs) (t.eval (cutOps h hc) xs),ihs,iht]
      with i ha hs ht
    exact ha.trans (congrArg₂ Nat.mul hs ht)

/-- The least witnesses depend on the coordinate. One name represents
them all. Their upper bound lies in the cut, hence so does that name. -/
theorem bounded_witness (hc : G.Cut I) (hb : HasBounded G)
    (φ : ArForm) (b : Subtype I) (xs : List (Subtype I))
    (hs : ∀ᶠ i in U, ∃ y, y ≤ coord b.val i ∧ φ.sat natOps (y :: coords xs i)) :
    ∃ y : Subtype I, y ≤ b ∧ ∀ᶠ i in U, φ.sat natOps (coords (y :: xs) i) := by
  have surj : Function.Surjective enumerate := (exists_surjective_nat ArForm).choose_spec
  obtain ⟨k,hk⟩ := surj φ
  obtain ⟨z,hz⟩ := hb (k+1) (rep b.val :: xs.map fun x => rep x.val)
  let t := stamp G.num z
  have he : ∀ᶠ i in U, coord t i = witnessFor φ (coord b.val i) (coords xs i) := by
    filter_upwards [coord_stamp G.num z] with i hi
    apply hi.trans
    rw [hz,List.map_cons,List.map_map,boundedOp,hk]
    rfl
  have hm : ∀ᶠ i in U, coord t i ≤ coord b.val i ∧
      φ.sat natOps (coord t i :: coords xs i) := by
    filter_upwards [hs, he] with i hi h
    rw [h]
    exact witnessFor_spec hi
  have ht := loc_le.mpr (hm.mono fun _ h => h.1)
  exact ⟨⟨t,hc.2.2.1 _ _ b.property ht⟩,ht,hm.mono fun _ h => h.2⟩

theorem bounded_agreement (h : Arithmetic G) (hc : G.Cut I) (hb : HasBounded G)
    (φ : ArForm) (xs : List (Subtype I)) :
    φ.sat (cutOps h hc) xs ↔ ∀ᶠ i in U, φ.sat natOps (coords xs i) := by
  induction φ generalizing xs with
  | eq s t =>
    simp only [ArForm.sat,time_eq]
    constructor <;> intro he <;>
      filter_upwards [term_agreement h hc s xs,term_agreement h hc t xs,he] with i hs ht hi
    · exact hs.symm.trans (hi.trans ht)
    · exact hs.trans (hi.trans ht.symm)
  | le s t =>
    simp only [ArForm.sat]
    constructor
    · intro he
      filter_upwards [term_agreement h hc s xs,term_agreement h hc t xs,loc_le.mp he]
        with i hs ht hi
      exact hs.ge.trans (hi.trans ht.le)
    · intro he
      apply loc_le.mpr
      filter_upwards [term_agreement h hc s xs,term_agreement h hc t xs,he] with i hs ht hi
      exact hs.le.trans (hi.trans ht.ge)
  | neg φ ih =>
    rw [ArForm.sat,ih]
    exact Ultrafilter.eventually_not.symm
  | conj φ ψ ih jh =>
    rw [ArForm.sat,ih,jh]
    exact eventually_and.symm
  | bex t φ ih =>
    rw [ArForm.sat]
    constructor
    · rintro ⟨y,hy,hφ⟩
      filter_upwards [term_agreement h hc t xs,loc_le.mp hy,(ih _).mp hφ] with i he hi hsat
      exact ⟨coord y.val i,hi.trans he.le,hsat⟩
    · intro he
      have hs : ∀ᶠ i in U, ∃ y, y ≤ coord (t.eval (cutOps h hc) xs).val i ∧
          φ.sat natOps (y :: coords xs i) := by
        filter_upwards [term_agreement h hc t xs,he] with i ht hi
        rw [ht]
        exact hi
      obtain ⟨y,hy,hφ⟩ := bounded_witness hc hb φ _ xs hs
      exact ⟨y,hy,(ih _).mpr hφ⟩

/-- The parameter a may be nonstandard. There is no boundedness assumption
on the search for b. The matrix on the list [b,a] is bounded. -/
theorem preserve_failure (h : Arithmetic G) (hc : G.Cut I) (hb : HasBounded G)
    (φ : ArForm) (a : Subtype I)
    (hf : ∀ᶠ i in U, ∀ b : ℕ, ¬φ.sat natOps [b,coord a.val i]) :
    ∀ b : Subtype I, ¬φ.sat (cutOps h hc) [b,a] := by
  intro b hs
  obtain ⟨i,hi,hφ⟩ := (hf.and ((bounded_agreement h hc hb φ _).mp hs)).exists
  exact hi (coord b.val i) hφ

/-- Extract a coordinate counterexample from any *standard* failure.
This theorem alone does not transfer unprovability over PA. -/
theorem standard_failure (h : Arithmetic G) (hc : G.Cut I) (hb : HasBounded G)
    (φ : ArForm) (a : ℕ) (hf : ∀ b : ℕ, ¬φ.sat natOps [b,a]) :
    ∃ x : Subtype I, ∀ b : Subtype I, ¬φ.sat (cutOps h hc) [b,x] := by
  have names (k : ℕ) : ∃ x : Subtype I, ∀ᶠ i in U, coord x.val i = k := by
    induction k with
    | zero => exact ⟨beginning hc,beginning_eq hc⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨nextTime h.toRich hc x,?_⟩
      filter_upwards [hx,nextTime_eq h.toRich hc x] with i hi he
      exact he.trans (congrArg Nat.succ hi)
  obtain ⟨x,hx⟩ := names a
  refine ⟨x,preserve_failure h hc hb φ x ?_⟩
  filter_upwards [hx] with i hi
  rw [hi]
  exact hf

theorem exists_offset (h : Arithmetic G) (hc : G.Cut I) (hb : HasBounded G)
    (x y : Subtype I) : x ≤ y ↔ ∃ z, addTime h hc x z = y := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := hb 0 [rep y.val,rep x.val]
    let t := stamp G.num u
    have ht : ∀ᶠ i in U, coord t i = coord y.val i - coord x.val i :=
      (coord_stamp G.num _).mono fun _ e => e.trans (hu _)
    have le : t ≤ y.val := loc_le.mpr (ht.mono fun _ e => e.le.trans (Nat.sub_le _ _))
    let z : Subtype I := ⟨t,hc.2.2.1 _ _ y.property le⟩
    refine ⟨z,time_eq.mpr ?_⟩
    filter_upwards [loc_le.mp he,ht,addTime_eq h hc x z] with i hi he' ha
    change coord z.val i = _ at he'
    omega
  · rintro ⟨z,rfl⟩
    exact loc_le.mpr ((addTime_eq h hc x z).mono fun _ e => (Nat.le_add_right _ _).trans e.ge)

/-- The initial segment argument itself applies to a possibly nonstandard
host. It does not rely on the host being an ultrapower of the naturals. -/
structure InitialMap {X Y : Type} [LE X] [LE Y] (A : Operations X) (B : Operations Y) where
  embed : X → Y
  inj : Function.Injective embed
  order : ∀ x y, embed x ≤ embed y ↔ x ≤ y
  down : ∀ y x, y ≤ embed x → ∃ z, embed z = y
  base : embed A.base = B.base
  next : ∀ x, embed (A.next x) = B.next (embed x)
  plus : ∀ x y, embed (A.plus x y) = B.plus (embed x) (embed y)
  times : ∀ x y, embed (A.times x y) = B.times (embed x) (embed y)

namespace InitialMap
variable {X Y : Type} [LE X] [LE Y] {A : Operations X} {B : Operations Y}
  (f : InitialMap A B)

theorem terms (t : ArTerm) (xs : List X) :
    f.embed (t.eval A xs) = t.eval B (xs.map f.embed) := by
  induction t with
  | var i => rw [ArTerm.eval,ArTerm.eval,← f.base,getD_map]
  | zero => exact f.base
  | succ t ih => exact (f.next _).trans (congrArg B.next ih)
  | add s t ihs iht => exact (f.plus _ _).trans (congrArg₂ B.plus ihs iht)
  | mul s t ihs iht => exact (f.times _ _).trans (congrArg₂ B.times ihs iht)

theorem absolute (φ : ArForm) (xs : List X) :
    φ.sat A xs ↔ φ.sat B (xs.map f.embed) := by
  induction φ generalizing xs with
  | eq s t =>
    rw [ArForm.sat,ArForm.sat,← f.terms,← f.terms]
    exact f.inj.eq_iff.symm
  | le s t =>
    rw [ArForm.sat,ArForm.sat,← f.terms,← f.terms,f.order]
  | neg φ ih => exact not_congr (ih xs)
  | conj φ ψ ih jh => exact and_congr (ih xs) (jh xs)
  | bex t φ ih =>
    rw [ArForm.sat,ArForm.sat,← f.terms]
    constructor
    · rintro ⟨x,hx,hs⟩
      exact ⟨f.embed x,(f.order _ _).mpr hx,(ih _).mp hs⟩
    · rintro ⟨y,hy,hs⟩
      obtain ⟨x,rfl⟩ := f.down y _ hy
      exact ⟨x,(f.order _ _).mp hy,(ih _).mpr hs⟩

/-- Any bounded-formula failure in the host survives if the initial
segment reaches the bad input. The bound k and witness a may both be
nonstandard. No first-order truth predicates are added to the game. -/
theorem preserve_bad_input (φ : ArForm) (a : Y) (k : X) (ha : a ≤ f.embed k)
    (hf : ∀ b : Y, ¬φ.sat B [b,a]) :
    ∃ x : X, f.embed x = a ∧ ∀ b : X, ¬φ.sat A [b,x] := by
  obtain ⟨x,rfl⟩ := f.down a k ha
  exact ⟨x,rfl,fun b hb => hf (f.embed b) ((f.absolute φ [b,x]).mp hb)⟩

end InitialMap

def tickOps (G : Family d) : Operations G.Tick := ⟨G.origin,successor,sumTick,prodTick⟩

def cutInclusion (h : Arithmetic G) (hc : G.Cut I) :
    InitialMap (cutOps h hc) (tickOps G) where
  embed := Subtype.val
  inj := Subtype.val_injective
  order _ _ := Iff.rfl
  down y x hy := ⟨⟨y,hc.2.2.1 _ _ x.property hy⟩,rfl⟩
  base := rfl
  next _ := rfl
  plus _ _ := rfl
  times _ _ := rfl

end
end Replay.Product.Family
