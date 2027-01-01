module
public import Replay.RefSetTheory

@[expose] public section

/-! A coded first-order structure in the two-sorted language. Its domain is
the entire number sort. It has a membership relation, a supply of assignments
closed under one-variable updates, and satisfaction on internal formula codes.
Only the specified nonlogical axioms need to hold in this structure. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Logic Host Product.Family

/- Set parameters from the inside out: satisfaction, change, assignment
graph, membership. Variable names and assignment indices are internal. -/
def valAt (w i x : ℕ) := marked (Code.pair (Code.pair (.var w) (.var i)) (.var x)) 2
def relAt (x y : ℕ) := marked (Code.pair (.var x) (.var y)) 3

def functions : Two :=
  .allNum (.allNum (.exNum (.conj (valAt 2 1 0)
    (.allNum ((valAt 3 2 0).imp (.eq 0 1))))))

/-- The innermost stack here is x,j,u,i,w. -/
def variants : Two :=
  .allNum (.allNum (.allNum ((change (.var 2) (.var 1) (.var 0)).both
    (.allNum ((Two.neg (.eq 0 2)).imp (.allNum ((valAt 2 1 0).both (valAt 4 1 0))))))))

def enough : Two :=
  .allNum (.allNum (.allNum (.exNum (.conj (change (.var 3) (.var 2) (.var 0))
    (valAt 0 2 1)))))

/-- The innermost stack is y,x,j,i,w. -/
def atoms : Two :=
  let a := Code.pair (.var 3) (.var 2)
  let eq := holds (Code.pair a (.succ .zero)) (.var 4)
  let mem := holds (Code.pair a (.succ (.succ .zero))) (.var 4)
  .allNum (.allNum (.allNum (.allNum (.allNum ((valAt 4 3 1).imp ((valAt 4 2 0).imp
    (.conj (eq.both (.eq 1 0)) (mem.both (relAt 1 0)))))))))

def frame := Two.conj functions (.conj variants (.conj enough atoms))

def diagram (assertions : Two) : Two :=
  .exSet (.exSet (.exSet (.exSet (.conj frame (.conj endpoints
    (.conj implicationEq (.conj universalEq assertions)))))))

variable {X S : Type} [LinearOrder X] (M : Model X S) (v e g r : S)

def graph (w i x : X) := M.mem g (pack M.ops (pack M.ops w i) x) = true
def relation (x y : X) := M.mem r (pack M.ops x y) = true
def eqCode (i j : X) := pack M.ops (pack M.ops i j) (M.ops.next M.ops.base)
def memCode (i j : X) := pack M.ops (pack M.ops i j) (M.ops.next (M.ops.next M.ops.base))

structure Frame (σ : X → X → X) : Prop where
  read : ∀ w i x, graph M g w i x ↔ σ w i = x
  ed : ∀ w i u, edge M e w i u ↔ ∀ j, j ≠ i → σ u j = σ w j
  onto : ∀ w i x, ∃ u, edge M e w i u ∧ σ u i = x
  eq : ∀ i j w, truth M v (eqCode M i j) w ↔ σ w i = σ w j
  mem : ∀ i j w, truth M v (memCode M i j) w ↔ relation M r (σ w i) (σ w j)

variable (ns : List X) (ss : List S)

theorem frame_eval : M.eval frame ns (v :: e :: g :: r :: ss) ↔ ∃ σ, Frame M v e g r σ := by
  simp only [frame,functions,variants,enough,atoms,Model.eval,Model.allNum_eval,
    Model.imp_eval,Model.both_eval,valAt,relAt,change,holds,marked_eval,Code.pair,
    ArTerm.eval,List.getD_cons_zero,List.getD_cons_succ]
  constructor
  · rintro ⟨f,h,t,a⟩
    choose σ ok unique using f
    have read : ∀ w i x, graph M g w i x ↔ σ w i = x :=
      fun w i x => ⟨fun hx => (unique w i x hx).symm,fun hx => hx ▸ ok w i⟩
    refine ⟨σ,read,fun w i u => ?_,fun w i x => ?_,fun i j w =>
      (a w i j _ _ (ok w i) (ok w j)).1,fun i j w => (a w i j _ _ (ok w i) (ok w j)).2⟩
    · refine (h w i u).trans ?_
      apply forall_congr'
      intro j
      apply imp_congr_right
      intro _
      change (∀ x, graph M g u j x ↔ graph M g w j x) ↔ _
      simp only [read]
      exact ⟨fun H => (H _).mpr rfl,fun E x => by rw [E]⟩
    · obtain ⟨u,he,hx⟩ := t w i x
      exact ⟨u,he,(read _ _ _).mp hx⟩
  rintro ⟨σ,H⟩
  refine ⟨fun w i => ⟨σ w i,(H.read _ _ _).mpr rfl,
    fun x hx => ((H.read _ _ _).mp hx).symm⟩,fun w i u => ?_,fun w i x => ?_,?_⟩
  · change edge M e w i u ↔ ∀ j, j ≠ i → ∀ x, graph M g u j x ↔ graph M g w j x
    simp only [H.ed,H.read]
    exact ⟨fun h j hj x => by rw [h j hj],fun h j hj => (h j hj _).mpr rfl⟩
  · obtain ⟨u,he,hx⟩ := H.onto w i x
    exact ⟨u,he,(H.read _ _ _).mpr hx⟩
  intro w i j x y hx hy
  rw [← (H.read _ _ _).mp hx,← (H.read _ _ _).mp hy]
  exact ⟨H.eq i j w,H.mem i j w⟩

/-- Nonlogical assertions in the satisfaction table. The proof checker
and all logical axiom schemes are absent from this sentence. -/
def model (ax : ArForm) : Two := diagram (axiomsTrue ax)

theorem model_eval (ax : ArForm) : M.eval (model ax) ns ss ↔
    ∃ r g e v σ, Frame M v e g r σ ∧ Truth M v e ax := by
  simp only [model,diagram,Model.eval]
  refine exists_congr fun R => exists_congr fun G => exists_congr fun E => exists_congr fun V => ?_
  rw [frame_eval]
  simp only [endpoints,axiomsTrue,implicationEq,universalEq,Model.allNum_eval,
    Model.eval,Model.imp_eval,Model.both_eval,Model.toTwo_eval,put_sat,List.map_cons,
    List.map_nil,valid_eval,change,holds,marked_eval,Code.pair,tag,ArTerm.eval,
    List.getD_cons_zero,List.getD_cons_succ]
  constructor
  · rintro ⟨⟨σ,H⟩,h,mp,gen,hax⟩
    exact ⟨σ,H,fun w => (h w).1,fun w => (h w).2,hax,mp,gen,
      fun w i => (H.ed w i w).mpr fun _ _ => rfl⟩
  rintro ⟨σ,H,t⟩
  exact ⟨⟨σ,H⟩,fun w => ⟨t.init w,t.reject w⟩,t.impl,t.all,t.axioms⟩

end Replay.Refutation.Hilbert.Coded
