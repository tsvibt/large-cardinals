module
public import Replay.RefInvariant

@[expose] public section

/-! A small instance of the invariant premise with an explicit formal
derivation. Only arithmetic and comprehension for the zero predicate
are used. -/
set_option autoImplicit false
namespace Replay.Refutation
open Logic Product.Family
open Logic.Two (Derives Provable)

/-- Every pair of lines allows a new zero line. -/
def zeroRule : ArForm := .eq (.var 2) .zero

private def zeros := Two.allNum ((Two.mem 0 0).both (.isZero 0))
private def isZeroLine := Two.exNum (.conj (.eq 0 1) (.isZero 0))
private def stable :=
  Two.allNum (.allNum (.allNum ((Two.mem 2 0).imp
    ((Two.mem 1 0).imp (isZeroLine.imp (.mem 0 0))))))

private theorem readZero {Γ : List Two} (h : Derives Theory Γ isZeroLine) :
    Derives Theory Γ (.isZero 0) := by
  apply Derives.exNumE h
  have hu : Derives Theory ((Two.conj (.eq 0 1) (.isZero 0)) :: Γ.map Two.shiftNum)
      (.conj (.eq 0 1) (.isZero 0)) := .hyp List.mem_cons_self
  exact .eqSubst (p := .isZero 0) hu.left hu.right

private theorem acceptZero {Γ : List Two} (hs : zeros ∈ Γ) (ht : isZeroLine ∈ Γ) :
    Derives Theory Γ (.mem 0 0) := by
  have h : Derives Theory Γ zeros := .hyp hs
  have hb : Derives Theory Γ ((Two.mem 0 0).both (.isZero 0)) := h.allNumE 0
  exact hb.right.impE (readZero (.hyp ht))

private theorem stableProof : Derives Theory [zeros] stable := by
  apply Derives.allNumI
  apply Derives.allNumI
  apply Derives.allNumI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  apply acceptZero
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_self

private theorem arithmetic {Γ : List Two} : Derives Theory Γ Two.robinson :=
  .axm ⟨.arithmetic,rfl⟩

private theorem nonzero {Γ : List Two} (h : Derives Theory Γ (.succ 1 0)) :
    Derives Theory Γ (.neg (.isZero 0)) := by
  have q : Derives Theory Γ (.allNum (.allNum ((Two.succ 1 0).imp (.neg (.isZero 0))))) :=
    arithmetic.right.left
  have atOne : Derives Theory Γ (.allNum ((Two.succ 2 0).imp (.neg (.isZero 0)))) :=
    q.allNumE 1
  have atBoth : Derives Theory Γ ((Two.succ 1 0).imp (.neg (.isZero 0))) := atOne.allNumE 0
  exact atBoth.impE h

private theorem finish : Derives Theory [.succ 1 0,.isZero 1,zeros] (invariant zeroRule) := by
  let Γ : List Two := [.succ 1 0,.isZero 1,zeros]
  have hs : Derives Theory Γ (.succ 1 0) := .hyp List.mem_cons_self
  have hz : Derives Theory Γ (.isZero 1) := .hyp (by simp [Γ])
  have h : Derives Theory Γ zeros := .hyp (by simp [Γ])
  have hm : Derives Theory Γ ((Two.mem 1 0).both (.isZero 1)) := h.allNumE 1
  have hm' : Derives Theory Γ ((Two.mem 0 0).both (.isZero 0)) := h.allNumE 0
  have hn : Derives Theory Γ (.neg (.mem 0 0)) := by
    apply Derives.negI (q := .isZero 0)
    · exact (hm'.left.weaken (List.subset_cons_self ..)).impE (.hyp List.mem_cons_self)
    · exact (nonzero hs).weaken (List.subset_cons_self ..)
  have hc : Derives Theory Γ stable := stableProof.weaken (by simp [Γ])
  apply Derives.exSetI (i := 0)
  apply Derives.exNumI (i := 1)
  apply Derives.pair hz
  apply Derives.exNumI (i := 0)
  exact .pair hs (.pair (hm.right.impE hz) (.pair hn hc))

theorem zero_invariant : Provable Theory (invariant zeroRule) := by
  have h : Derives Theory [] (Two.isZero 0).comp := .axm ⟨.comprehension (.isZero 0),rfl⟩
  have hz : Derives Theory [zeros] (.exNum (.isZero 0)) := arithmetic.left.left.left
  have succ : Derives Theory [.isZero 0,zeros] (.allNum (.exNum (.succ 1 0))) :=
    arithmetic.left.right.left.left
  have hs : Derives Theory [.isZero 0,zeros] (.exNum (.succ 1 0)) := succ.allNumE 0
  apply Derives.exSetE h
  apply Derives.exNumE hz
  apply Derives.exNumE hs
  exact finish

end Replay.Refutation
