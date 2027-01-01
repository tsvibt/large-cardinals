module
public import Replay.SourceProduct
public import Replay.HostSoundness

@[expose] public section

/-! Semantic finite support for the source theory. No completeness
assumption for the two-sorted syntactic proof system is needed. -/
set_option autoImplicit false
namespace Replay.Host.Source
open Logic Filter Upper
attribute [local instance] Factor.ord

private theorem pick {X : ℕ → Type} (d : ∀ i, X i)
    (p : (i : ℕ) → X i → Prop) :
    (∃ f : ∀ i, X i, ∀ᶠ i in U, p i (f i)) ↔ ∀ᶠ i in U, ∃ x, p i x := by
  constructor
  · rintro ⟨f,h⟩
    exact h.mono fun i e => ⟨_,e⟩
  intro h
  have a : ∀ i, ∃ x, (∃ y, p i y) → p i x := by
    intro i
    by_cases hi : ∃ y, p i y
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    exact ⟨d i,fun hh => (hi hh).elim⟩
  choose f hf using a
  exact ⟨f,h.mono hf⟩

private theorem ex_mk {X : ℕ → Type} (p : Space X → Prop) :
    (∃ x, p x) ↔ ∃ f, p (mk f) :=
  ⟨fun ⟨x,h⟩ => ⟨rep x,by rwa [mk_rep]⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩

variable (F : ℕ → Factor)

theorem los (p : Two) (xs : List (∀ i, Nums F i)) (ys : List (∀ i, Sets F i)) :
    (product F).eval p (xs.map mk) (ys.map mk) ↔
      ∀ᶠ i in U, (F i).M.eval p (atN xs i) (atN ys i) := by
  have slot {X : ℕ → Type} (ds : List (∀ i, X i)) (k : ℕ) (d : ∀ i, X i) (i : ℕ) :
      (atN ds i).getD k (d i) = ds.getD k d i :=
    getD_map (fun f : (∀ i, X i) => f i) ds k d
  induction p generalizing xs ys with
  | isZero | succ | plus | times | power | bit | eq | lt | mem =>
    simp only [Model.eval,product,table,getD_map,unary_mk,binary_mk,eq_iff,bit_mk,lt_iff,
      slot xs _ (fun i => (F i).M.ops.base), slot ys _ (fun i => (F i).M.empty)]
  | neg a ih => exact (not_congr (ih xs ys)).trans Ultrafilter.eventually_not.symm
  | conj a b ih jh => exact (and_congr (ih xs ys) (jh xs ys)).trans eventually_and.symm
  | exNum a ih =>
    rw [Model.eval,ex_mk]
    simp only [Model.eval]
    refine Iff.trans ?_ (pick (X := Nums F) (fun i => (F i).M.ops.base) _)
    exact exists_congr fun f => ih (f :: xs) ys
  | exSet a ih =>
    rw [Model.eval,ex_mk]
    simp only [Model.eval]
    refine Iff.trans ?_ (pick (X := Sets F) (fun i => (F i).M.empty) _)
    exact exists_congr fun f => ih xs (f :: ys)


def Satisfies {X S : Type} [LinearOrder X] (M : Model X S) (T : Two → Prop) :=
  ∀ q, T q → ∀ ns ss, M.eval q ns ss

/-- A semantic consequence in *all* two-sorted models, with possibly
nonstandard numbers and a possibly restricted set domain. -/
def Consequence (T : Two → Prop) (p : Two) : Prop :=
  ∀ {X S : Type} [LinearOrder X] (M : Model X S), Satisfies M T → M.eval p [] []

theorem of_provable {T : Two → Prop} {p : Two} (h : Two.Provable T p) :
    Consequence T p := fun M hm => M.sound h hm [] []

theorem product_satisfies (h : ∀ i, Satisfies (F i).M (TheoryAt i)) :
    Satisfies (product F) Theory := by
  rintro q ⟨s,rfl⟩ xs ys
  have e := (los F s.sentence (xs.map rep) (ys.map rep)).mpr
    ((large s.cost).mono fun i hi => h i _ ⟨s,hi.le,rfl⟩ _ _)
  simpa [Function.comp_def,mk_rep] using e

/-- If there were failures at every standard depth, their product
would realize the full theory and still falsify the fixed conclusion. -/
theorem compact {p : Two} (h : Consequence Theory p) :
    ∃ d, Consequence (TheoryAt d) p := by
  by_contra bad
  have counter (i : ℕ) :
      ∃ f : Factor, Satisfies f.M (TheoryAt i) ∧ ¬ f.M.eval p [] [] := by
    by_contra fail
    refine bad ⟨i,?_⟩
    intro X S ord M hm
    by_contra hfalse
    exact fail ⟨⟨X,S,ord,M⟩,hm,hfalse⟩
  choose F ok miss using counter
  have hp := (los F p [] []).mp (h (product F) (product_satisfies F ok))
  obtain ⟨i,hi⟩ := hp.exists
  exact miss i hi

theorem consequence_iff (p : Two) :
    Consequence Theory p ↔ ∃ d, Consequence (TheoryAt d) p := by
  refine ⟨compact,?_⟩
  rintro ⟨d,h⟩ X S ord M hm
  apply h M
  rintro q ⟨s,_,hs⟩
  exact hm q ⟨s,hs⟩

end Replay.Host.Source
