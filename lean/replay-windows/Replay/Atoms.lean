module
public import Replay.CutArithmetic
public import Replay.Least
public import Replay.StrategyCode

@[expose] public section

/-! Finite observations of arithmetic graph relations. The bound for
stabilization is an element of the cut and can depend on the input tuple.
The finite observation itself uses only the supplied prefixes. -/
set_option autoImplicit false
open Filter
namespace Replay.Logic

inductive Relation
  | isZero | succ | plus | times | eq | lt | mem | has | after | power | bit

def Relation.index : Relation → ℕ
  | isZero => 0
  | succ => 1
  | plus => 2
  | times => 3
  | eq => 4
  | lt => 5
  | mem => 6
  | has => 7
  | after => 8
  | power => 9
  | bit => 10

instance : Countable Relation := Function.Injective.countable (f := Relation.index) (by
  intro x y
  cases x <;> cases y <;> simp [Relation.index])

end Replay.Logic

namespace Replay.Product.Family
open Upper Lower Logic
noncomputable section
variable {d n : ℕ} {G : Family d} {I : G.Tick → Prop}

abbrev Test (I : G.Tick → Prop) (α : Type) :=
  (t : Subtype I) → (i : ℕ) → coord t.val i < G.size i → α

def Later (P : Test I Prop) : Prop :=
  ∃ b : Subtype I, ∀ t : Subtype I, b ≤ t → ∀ᶠ i in U, ∀ hi, P t i hi

theorem Later.mono {P Q : Test I Prop} (hp : Later P)
    (h : ∀ t i e, P t i e → Q t i e) : Later Q := by
  obtain ⟨b,hb⟩ := hp
  exact ⟨b,fun t ht => (hb t ht).mono fun i hi e => h t i e (hi e)⟩

theorem Later.and {P Q : Test I Prop} (hp : Later P) (hq : Later Q) :
    Later (I := I) (fun t i e => P t i e ∧ Q t i e) := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := hq
  refine ⟨max b c,fun t ht => ?_⟩
  exact ((hb t (le_trans (le_max_left _ _) ht)).and
    (hc t (le_trans (le_max_right _ _) ht))).mono fun _ h e => ⟨h.1 e,h.2 e⟩

theorem later_of (hc : G.Cut I) {P : ℕ → Prop} (h : ∀ᶠ i in U, P i) :
    Later (I := I) (fun _ i _ => P i) :=
  ⟨beginning hc,fun _ _ => h.mono fun _ hi _ => hi⟩

def piece (x : Name) (t : Subtype I) (i : ℕ) (hi : coord t.val i < G.size i) :
    Word (coord t.val i+1) := trunc (G.word x i) _ hi

def Tracks (I : G.Tick → Prop) (xs : List Name) (t : Subtype I) (i : ℕ)
    (hi : coord t.val i < G.size i) := xs.map fun w => piece w t i hi

theorem root_piece (t : Subtype I) (i : ℕ) (e : coord t.val i < G.size i) :
    piece root t i e = zero _ := by
  funext j
  simp [piece,trunc,word,root,eval,op,zero]

theorem track (xs : List Name) (l : ℕ) (t : Subtype I) (i : ℕ) (e : coord t.val i < G.size i) :
    (Tracks I xs t i e).getD l (zero _) = piece (xs.getD l root) t i e := by
  rw [← root_piece t i e]
  exact getD_map (fun w => piece w t i e) xs l root

theorem visible_track (xs : List Name) (l : ℕ) :
    (xs.map (embed I)).getD l (silent I) = embed I (xs.getD l root) :=
  getD_map (embed I) xs l root

def Denotes (f : Test I ℕ) (x : Subtype I) :=
  Later (I := I) fun t i e => f t i e = coord x.val i

theorem Denotes.succ {f : Test I ℕ} {x : Subtype I} (h : Denotes f x) (a : Rich G)
    (hc : G.Cut I) : Denotes (I := I) (fun t i e => f t i e + 1) (nextTime a hc x) :=
  (Later.and h (later_of hc (successor_eq a x.val))).mono
    fun _ _ _ ⟨hf,hs⟩ => (congrArg (· + 1) hf).trans hs.symm

theorem Denotes.add {f g : Test I ℕ} {x y : Subtype I} (h : Denotes f x) (h' : Denotes g y)
    (a : Arithmetic G) (hc : G.Cut I) :
    Denotes (I := I) (fun t i e => f t i e + g t i e) (addTime a hc x y) :=
  ((Later.and h h').and (later_of hc (addTime_eq a hc x y))).mono
    fun _ _ _ ⟨⟨hf,hg⟩,hs⟩ => (congrArg₂ Nat.add hf hg).trans hs.symm

theorem Denotes.mul {f g : Test I ℕ} {x y : Subtype I} (h : Denotes f x) (h' : Denotes g y)
    (a : Arithmetic G) (hc : G.Cut I) :
    Denotes (I := I) (fun t i e => f t i e * g t i e) (mulTime a hc x y) :=
  ((Later.and h h').and (later_of hc (mulTime_eq a hc x y))).mono
    fun _ _ _ ⟨⟨hf,hg⟩,hs⟩ => (congrArg₂ Nat.mul hf hg).trans hs.symm


def powTime (hc : G.Cut I) (x : Subtype I) : Subtype I :=
  ⟨G.exp x.val,hc.2.2.2.2 _ x.property⟩

theorem Denotes.power {f : Test I ℕ} {x : Subtype I} (h : Denotes f x)
    (hc : G.Cut I) : Denotes (I := I) (fun t i e => 2 ^ f t i e) (powTime hc x) :=
  (Later.and h (later_of hc (G.exp_eq x.val))).mono
    fun _ _ _ ⟨hf,hs⟩ => (congrArg (2 ^ ·) hf).trans hs.symm

theorem Denotes.bit {f g : Test I ℕ} {x y : Subtype I} (h : Denotes f x)
    (h' : Denotes g y) (hc : G.Cut I) :
    Later (I := I) fun t i e =>
      ((f t i e).testBit (g t i e) = true ↔ numBit x.val y.val = true) := by
  have hi : ∀ᶠ i in U, (coord x.val i).testBit (coord y.val i) = numBit x.val y.val := agrees _
  apply ((Later.and h h').and (later_of hc hi)).mono
  rintro _ _ _ ⟨⟨hf,hg⟩,he⟩
  rw [hf,hg,he]

theorem iff_at_U {p : ℕ → Prop} {q : Prop} (h : (∀ᶠ i in U, p i) ↔ q) :
    ∀ᶠ i in U, p i ↔ q := by
  by_cases hq : q
  · exact (h.mpr hq).mono fun _ hi => iff_of_true hi hq
  · exact (Ultrafilter.eventually_not.mpr (mt h.mp hq)).mono fun _ hi => iff_of_false hi hq

theorem Denotes.equal {f g : Test I ℕ} {x y : Subtype I} (h : Denotes f x)
    (h' : Denotes g y) (hc : G.Cut I) :
    Later (I := I) fun t i e => (f t i e = g t i e ↔ x = y) := by
  have eq : (∀ᶠ i in U, coord x.val i = coord y.val i) ↔ x = y := by
    refine ⟨fun he => Subtype.ext (le_antisymm (loc_le.mpr (he.mono fun _ e => e.le))
      (loc_le.mpr (he.mono fun _ e => e.ge))),?_⟩
    rintro rfl
    exact Eventually.of_forall fun _ => rfl
  apply ((Later.and h h').and (later_of hc (iff_at_U eq))).mono
  rintro _ _ _ ⟨⟨hf,hg⟩,he⟩
  rwa [hf,hg]

theorem Denotes.less {f g : Test I ℕ} {x y : Subtype I} (h : Denotes f x)
    (h' : Denotes g y) (hc : G.Cut I) :
    Later (I := I) fun t i e => (f t i e < g t i e ↔ x < y) := by
  have eq : (∀ᶠ i in U, coord x.val i < coord y.val i) ↔ x < y := loc_lt.symm
  apply ((Later.and h h').and (later_of hc (iff_at_U eq))).mono
  rintro _ _ _ ⟨⟨hf,hg⟩,he⟩
  rwa [hf,hg]

theorem Denotes.probe {f : Test I ℕ} {x : Subtype I} (h : Denotes f x)
    (hc : G.Cut I) (xs : List Name) (l : ℕ) :
    Later (I := I) fun t i e =>
      (readBit ((Tracks I xs t i e).getD l (zero _)) (f t i e) = true ↔
       ((xs.map (embed I)).getD l (silent I)).val x = true) := by
  let w := xs.getD l root
  have hle : Later (I := I) (fun t i _ => coord x.val i ≤ coord t.val i) :=
    ⟨x,fun _ ht => (loc_le.mp ht).mono fun _ hi _ => hi⟩
  apply ((Later.and h hle).and (later_of hc (G.digit_eq w x.val))).mono
  rintro t i e ⟨⟨hf,hle⟩,hbit⟩
  rw [hf,track,visible_track]
  change readBit (piece w t i e) _ = true ↔ G.digit w x.val = true
  rw [← hbit,readBit,readBit,dite_eq_left (Nat.lt_succ_of_le hle),
    dite_eq_left (lt_of_le_of_lt hle e)]
  rfl

/-- The number arguments in a relation are encoded by the first marked
positions. Out-of-range membership probes use false. -/
def observe (a : Logic.Relation) (xs : List (Word n)) : Prop :=
  let w := fun j => xs.getD j (zero n)
  let v := fun j => decodeWord (w j)
  match a with
  | .isZero => v 0 = 0
  | .succ => v 0 + 1 = v 1
  | .plus => v 0 + v 1 = v 2
  | .times => v 0 * v 1 = v 2
  | .power => 2 ^ v 0 = v 1
  | .bit => (v 0).testBit (v 1) = true
  | .eq => v 0 = v 1
  | .lt => v 0 < v 1
  | .mem => readBit (w 1) (v 0) = true
  | .has => ∃ j, w 0 j = true
  | .after => readBit (w 1) (v 0 + 1) = true

def meaning (h : Arithmetic G) (hc : G.Cut I) (a : Logic.Relation) (xs : List (Domain I)) :
    Prop :=
  let w := fun j => xs.getD j (silent I)
  let v := fun j => decode h.toRich hc (w j)
  match a with
  | .isZero => v 0 = beginning hc
  | .succ => nextTime h.toRich hc (v 0) = v 1
  | .plus => addTime h hc (v 0) (v 1) = v 2
  | .times => mulTime h hc (v 0) (v 1) = v 2
  | .power => powTime hc (v 0) = v 1
  | .bit => numBit (v 0).val (v 1).val = true
  | .eq => v 0 = v 1
  | .lt => v 0 < v 1
  | .mem => (w 1).val (v 0) = true
  | .has => ∃ j, (w 0).val j = true
  | .after => (w 1).val (nextTime h.toRich hc (v 0)) = true

theorem observe_stable (h : Arithmetic G) (hc : G.Cut I) (a : Logic.Relation) (xs : List Name) :
    Later (I := I) fun t i e =>
      (observe a (Tracks I xs t i e) ↔ meaning h hc a (xs.map (embed I))) := by
  have H (l : ℕ) : Denotes (I := I)
      (fun t i e => decodeWord ((Tracks I xs t i e).getD l (zero _)))
      (decode h.toRich hc ((xs.map (embed I)).getD l (silent I))) := by
    simp only [Denotes,track,visible_track]
    exact decode_stable h.toRich hc _
  have hz : Denotes (I := I) (fun _ _ _ => 0) (beginning hc) :=
    later_of hc (G.origin_eq.mono fun _ e => e.symm)
  cases a with
  | isZero => exact (H 0).equal hz hc
  | succ => exact ((H 0).succ h.toRich hc).equal (H 1) hc
  | plus => exact ((H 0).add (H 1) h hc).equal (H 2) hc
  | times => exact ((H 0).mul (H 1) h hc).equal (H 2) hc
  | power => exact ((H 0).power hc).equal (H 1) hc
  | bit => exact (H 0).bit (H 1) hc
  | eq => exact (H 0).equal (H 1) hc
  | lt => exact (H 0).less (H 1) hc
  | mem => exact (H 0).probe hc xs 1
  | has =>
    simp only [observe,meaning,track,visible_track]
    exact has_stable h.toRich hc _
  | after => exact ((H 0).succ h.toRich hc).probe hc xs 1

end
end Replay.Product.Family
