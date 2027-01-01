module
public import Replay.RefSyntax
public import Replay.RefLower

@[expose] public section

/-! The part of a satisfaction relation needed for refutation
soundness. The two sets encode truth at an assignment and changes
of one variable. No assignment or proof code is assumed standard. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Logic Product.Family Host

/-- The first set is truth. The second is the assignment relation.
The arithmetic graph binds the address before testing membership. -/
def marked (t : ArTerm) (j : ℕ) : Two := .exNum (.conj t.graph (.mem 0 j))
def holds (f w : ArTerm) := marked (Code.pair f w) 0
def change (w i u : ArTerm) := marked (Code.pair (Code.pair w i) u) 1

def valid := Two.allNum (holds (.var 1) (.var 0))

/-- At every assignment mark the dummy line and reject falsity. -/
def endpoints : Two := .allNum (.conj (holds .zero (.var 0))
  (.neg (holds (.succ .zero) (.var 0))))

def axiomsTrue (ax : ArForm) : Two :=
  .allNum ((put [.var 0] ax).toTwo.imp valid)

/-- Inner variables w,c,a. Implication elimination is required only
at nonzero formula addresses. -/
def implications : Two :=
  let a := ArTerm.var 2
  let c := ArTerm.var 1
  let w := ArTerm.var 0
  let impl := Code.pair (Code.pair a c) tag
  .allNum (.allNum (.allNum ((Two.neg (.isZero 2)).imp ((Two.neg (.isZero 1)).imp
    ((holds impl w).imp ((holds a w).imp (holds c w)))))))

/-- Inner variables w,i,a. The premise of the universal clause has
one more quantifier for the modified assignment u. -/
def universals : Two :=
  let gen := Code.pair (Code.pair (.var 1) (.var 2)) (.succ tag)
  let all := Two.allNum ((change (.var 1) (.var 2) (.var 0)).imp (holds (.var 3) (.var 0)))
  .allNum (.allNum (.allNum ((Two.neg (.isZero 2)).imp (all.imp (holds gen (.var 0))))))

/-- A necessary fragment of the truth clauses for a coded model.
It need not reconstruct the model or characterize satisfaction. -/
def witness (ax : ArForm) : Two :=
  .exSet (.exSet (.conj endpoints (.conj (axiomsTrue ax) (.conj implications universals))))

variable {X S : Type} [LinearOrder X] (M : Model X S) (v e : S)
def truth (f w : X) := M.mem v (pack M.ops f w) = true
def edge (w i u : X) := M.mem e (pack M.ops (pack M.ops w i) u) = true

structure Clauses (ax : ArForm) : Prop where
  init : ∀ w, truth M v M.ops.base w
  reject : ∀ w, ¬ truth M v (M.ops.next M.ops.base) w
  axioms : ∀ a, ax.sat M.ops [a] → ∀ w, truth M v a w
  elim : ∀ a c w, a ≠ M.ops.base → c ≠ M.ops.base →
    truth M v (impCode M.ops a c) w → truth M v a w → truth M v c w
  introAll : ∀ a i w, a ≠ M.ops.base →
    (∀ u, edge M e w i u → truth M v a u) → truth M v (genCode M.ops i a) w

variable (ns : List X) (ss : List S)
theorem marked_eval (t : ArTerm) (j : ℕ) :
    M.eval (marked t j) ns ss ↔ M.mem (ss.getD j M.empty) (t.eval M.ops ns) = true := by
  simp only [marked,Model.eval,Model.graph_eval,List.getD_cons_zero,exists_eq_left]

theorem valid_eval (a : X) :
    M.eval valid (a :: ns) (v :: ss) ↔ ∀ w, truth M v a w := by
  simp only [valid,Model.allNum_eval,holds,marked_eval,Code.pair,ArTerm.eval,
    List.getD_cons_zero,List.getD_cons_succ,truth,pack]

theorem witness_eval (ax : ArForm) :
    M.eval (witness ax) ns ss ↔ ∃ e v, Clauses M v e ax := by
  simp only [witness,Model.eval]
  refine exists_congr fun E => exists_congr fun V => ?_
  simp only [endpoints,axiomsTrue,implications,universals,Model.allNum_eval,Model.eval,
    Model.imp_eval,Model.toTwo_eval,put_sat,List.map_cons,List.map_nil,valid_eval,
    change,holds,marked_eval,Code.pair,tag,ArTerm.eval,List.getD_cons_zero,List.getD_cons_succ]
  constructor
  · rintro ⟨h,hax,mp,gen⟩
    exact ⟨fun w => (h w).1,fun w => (h w).2,hax,mp,gen⟩
  intro h
  exact ⟨fun w => ⟨h.init w,h.reject w⟩,h.axioms,h.elim,h.introAll⟩

variable {M v e} {ax : ArForm}

theorem Clauses.closed (h : Clauses M v e ax) (a b c : X)
    (ha : ∀ w, truth M v a w) (hb : ∀ w, truth M v b w)
    (r : rule (localRule ax) M.ops a b c) : ∀ w, truth M v c w := by
  rcases (rule_iff _ _ _ _ _).mp r with
    ⟨_,_,hx⟩ | ⟨ne,nc,rfl⟩ | ⟨ne,_,i,_,rfl⟩
  · exact h.axioms _ hx
  · exact fun w => h.elim a c w ne nc (hb w) (ha w)
  · exact fun w => h.introAll a i w ne (fun u _ => ha u)

theorem guard_of_witness (h : M.eval (witness ax) ns ss) :
    M.eval (guard (localRule ax) valid) ns ss := by
  obtain ⟨E,V,clauses⟩ := (witness_eval M ns ss ax).mp h
  apply (guard_eval M _ ns ss valid).mpr
  refine ⟨V,?_,?_,?_⟩
  · exact (valid_eval M V ns ss _).mpr clauses.init
  · exact fun hh => clauses.reject M.ops.base ((valid_eval M V ns ss _).mp hh _)
  intro a b c ha hb r
  exact (valid_eval M V ns ss c).mpr (clauses.closed _ _ _
    ((valid_eval M V ns ss a).mp ha) ((valid_eval M V ns ss b).mp hb) r)

end Replay.Refutation.Hilbert
