module
public import Replay.RefHilbert

@[expose] public section

/-! Compositional clauses for implication and universal quantification.
These refer to individual assignments and one-variable changes only.
There is no predicate for proofs or derivability in the premise. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Logic Product.Family Host

def implicationEq : Two :=
  let a := ArTerm.var 2
  let c := ArTerm.var 1
  let w := ArTerm.var 0
  let impl := Code.pair (Code.pair a c) tag
  .allNum (.allNum (.allNum ((holds impl w).both ((holds a w).imp (holds c w)))))

def universalEq : Two :=
  let gen := Code.pair (Code.pair (.var 1) (.var 2)) (.succ tag)
  let all := Two.allNum ((change (.var 1) (.var 2) (.var 0)).imp (holds (.var 3) (.var 0)))
  .allNum (.allNum (.allNum ((holds gen (.var 0)).both all)))

def stationary : Two :=
  .allNum (.allNum (change (.var 1) (.var 0) (.var 1)))

/-- Every number has a truth value at each assignment. Zero is a
dummy tautology. All changes include keeping the old assignment. -/
def compositional (ax : ArForm) : Two :=
  .exSet (.exSet (.conj endpoints (.conj (axiomsTrue ax)
    (.conj implicationEq (.conj universalEq stationary)))))

variable {X S : Type} [LinearOrder X] (M : Model X S) (v e : S)

structure Truth (ax : ArForm) : Prop where
  init : ∀ w, truth M v M.ops.base w
  reject : ∀ w, ¬ truth M v (M.ops.next M.ops.base) w
  axioms : ∀ a, ax.sat M.ops [a] → ∀ w, truth M v a w
  impl : ∀ a c w, truth M v (impCode M.ops a c) w ↔ (truth M v a w → truth M v c w)
  all : ∀ a i w, truth M v (genCode M.ops i a) w ↔
    ∀ u, edge M e w i u → truth M v a u
  refl : ∀ w i, edge M e w i w

theorem compositional_eval (ax : ArForm) (ns : List X) (ss : List S) :
    M.eval (compositional ax) ns ss ↔ ∃ e v, Truth M v e ax := by
  simp only [compositional,Model.eval]
  refine exists_congr fun E => exists_congr fun V => ?_
  simp only [endpoints,axiomsTrue,implicationEq,universalEq,stationary,Model.allNum_eval,
    Model.eval,Model.imp_eval,Model.both_eval,Model.toTwo_eval,put_sat,List.map_cons,
    List.map_nil,valid_eval,change,holds,marked_eval,Code.pair,tag,ArTerm.eval,
    List.getD_cons_zero,List.getD_cons_succ]
  constructor
  · rintro ⟨h,hax,mp,gen,stay⟩
    exact ⟨fun w => (h w).1,fun w => (h w).2,hax,mp,gen,stay⟩
  intro h
  exact ⟨fun w => ⟨h.init w,h.reject w⟩,h.axioms,h.impl,h.all,h.refl⟩

variable {M v e} {ax : ArForm}

theorem Truth.clauses (h : Truth M v e ax) : Clauses M v e ax :=
  ⟨h.init,h.reject,h.axioms,fun a c w _ _ => (h.impl a c w).mp,
    fun a i w _ ha => (h.all a i w).mpr ha⟩

/-- The interpretation may supply more true axiom instances than
those explicitly present in the premise. -/
theorem supported_of_truth {extra : ArForm}
    (h : Two.Provable Theory (compositional ax))
    (check : ∀ {Y U : Type} [LinearOrder Y] {N : Model Y U} {t r : U},
      Truth N t r ax → ∀ a, extra.sat N.ops [a] → ∀ w, truth N t a w) :
    Supported (localRule extra) := by
  obtain ⟨d,hd⟩ := proof_depth h
  refine ⟨max d valid.depth,?_⟩
  intro X S ord N _ hm
  obtain ⟨r,t,ht⟩ := (compositional_eval N ax [] []).mp
    (N.sound hd (fun q hq => hm q (hq.mono (le_max_left _ _))) [] [])
  have c : Clauses N t r extra :=
    ⟨ht.init,ht.reject,check ht,ht.clauses.elim,ht.clauses.introAll⟩
  apply invariant_of_guard N _ [] [] valid
  · exact fun v => hm _ ⟨.comprehension valid,le_max_right _ _,rfl⟩ [] [v]
  · exact guard_of_witness _ _ ((witness_eval N [] [] extra).mpr ⟨r,t,c⟩)

end Replay.Refutation.Hilbert
