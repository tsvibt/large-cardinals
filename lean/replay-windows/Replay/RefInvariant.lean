module
public import Replay.HostSoundness

@[expose] public section

/-! An inductive set of admissible lines is a single set in the
two-sorted model. Its closure concerns individual applications of
the rule, with all arguments ranging over that model. -/
set_option autoImplicit false
namespace Replay.Refutation
open Logic Product.Family Host

/-- At a rule application the stack starts with c, b, a, one, zero.
The rule sees a, b, c with every higher index routed to zero. -/
def ruleSlot : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | _ + 3 => 4

/-- The rule p takes two premises and a conclusion. Line zero is
available unconditionally. Line one stands for a contradiction. -/
def invariant (p : ArForm) : Two :=
  let closed := Two.allNum (.allNum (.allNum ((Two.mem 2 0).imp
    ((Two.mem 1 0).imp ((p.toTwo.rename ruleSlot id).imp (.mem 0 0))))))
  .exSet (.exNum (.conj (.isZero 0) (.exNum (.conj (.succ 1 0)
    (.conj (.mem 1 0) (.conj (.neg (.mem 0 0)) closed))))))

variable {X S : Type} [LinearOrder X] (M : Model X S) (p : ArForm)
  (ns : List X) (ss : List S)

theorem rule_eval (a b c one : X) :
    M.eval (p.toTwo.rename ruleSlot id) (c :: b :: a :: one :: M.ops.base :: ns) ss ↔
      p.sat M.ops [a,b,c] := by
  rw [← M.toTwo_eval p [a,b,c] ss]
  apply Model.rename_eval
  · intro i
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl
  · exact fun _ => rfl

theorem invariant_eval :
    M.eval (invariant p) ns ss ↔
      ∃ v : S, M.mem v M.ops.base = true ∧ M.mem v (M.ops.next M.ops.base) = false ∧
        ∀ a b c, M.mem v a = true → M.mem v b = true →
          p.sat M.ops [a,b,c] → M.mem v c = true := by
  simp only [invariant,Model.eval,Model.allNum_eval,Model.imp_eval,List.getD_cons_zero,
    List.getD_cons_succ,exists_eq_left,exists_eq_left',Bool.not_eq_true,rule_eval]

/-- Read the head argument of f from a selected slot, skipping over
the auxiliary variables before reading its other parameters. -/
def atSlot (f : Two) (i n : ℕ) : Two :=
  f.rename (fun | 0 => i | j+1 => j+n) id

/-- A set w can carry a coded interpretation. A line x may be
validated by an arbitrary two-sorted formula f(x,w,...) instead of
membership in w. The other parameters of f are left free. -/
def guard (p : ArForm) (f : Two) : Two :=
  let closed := Two.allNum (.allNum (.allNum ((atSlot f 2 5).imp
    ((atSlot f 1 5).imp ((p.toTwo.rename ruleSlot id).imp (atSlot f 0 5))))))
  .exSet (.exNum (.conj (.isZero 0) (.exNum (.conj (.succ 1 0)
    (.conj (atSlot f 1 2) (.conj (.neg (atSlot f 0 2)) closed))))))

theorem guard_eval (f : Two) :
    M.eval (guard p f) ns ss ↔
      ∃ w : S, M.eval f (M.ops.base :: ns) (w :: ss) ∧
        ¬ M.eval f (M.ops.next M.ops.base :: ns) (w :: ss) ∧
        ∀ a b c, M.eval f (a :: ns) (w :: ss) → M.eval f (b :: ns) (w :: ss) →
          p.sat M.ops [a,b,c] → M.eval f (c :: ns) (w :: ss) := by
  have two (i) (x y : X) (ws) :
      M.eval (atSlot f i 2) (x :: y :: ns) ws ↔
        M.eval f ((x :: y :: ns).getD i M.ops.base :: ns) ws := by
    apply Model.rename_eval
    · intro j
      cases j <;> rfl
    · exact fun _ => rfl
  have five (i) (a b c x y : X) (ws) :
      M.eval (atSlot f i 5) (a :: b :: c :: x :: y :: ns) ws ↔
        M.eval f ((a :: b :: c :: x :: y :: ns).getD i M.ops.base :: ns) ws := by
    apply Model.rename_eval
    · intro j
      cases j <;> rfl
    · exact fun _ => rfl
  simp only [guard,Model.eval,Model.allNum_eval,Model.imp_eval,List.getD_cons_zero,
    List.getD_cons_succ,exists_eq_left,exists_eq_left',two,five,rule_eval]

/-- Only the single comprehension instance for f is needed to
obtain an actual set of admissible lines from a coded witness. -/
theorem invariant_of_guard (f : Two)
    (comp : ∀ w, M.eval f.comp ns (w :: ss))
    (hg : M.eval (guard p f) ns ss) : M.eval (invariant p) ns ss := by
  obtain ⟨w,hz,ho,step⟩ := (guard_eval M p ns ss f).mp hg
  obtain ⟨v,hv⟩ := (M.comp_eval f ns (w :: ss)).mp (comp w)
  apply (invariant_eval M p ns ss).mpr
  refine ⟨v,(hv _).mpr hz,?_,fun a b c ha hb h => ?_⟩
  · exact (Bool.not_eq_true _).mp (fun h => ho ((hv _).mp h))
  · exact (hv _).mpr (step a b c ((hv _).mp ha) ((hv _).mp hb) h)

/-- Extract a single fragment covering both the source proof and
the comprehension used to read its coded witness. -/
theorem guard_depth (p : ArForm) (f : Two) (hp : Two.Provable Theory (guard p f)) :
    ∃ d, ∀ {X S : Type} [LinearOrder X] (M : Model X S),
      (∀ q, TheoryAt d q → ∀ ns ss, M.eval q ns ss) → ∀ ns ss, M.eval (invariant p) ns ss := by
  obtain ⟨e,he⟩ := proof_depth hp
  refine ⟨max e f.depth,?_⟩
  intro X S ord A ha xs ys
  apply invariant_of_guard A p xs ys f
  · exact fun w => ha _ ⟨.comprehension f,le_max_right _ _,rfl⟩ xs (w :: ys)
  · exact A.sound he (fun q h => ha q (h.mono (le_max_left _ _))) xs ys

end Replay.Refutation
