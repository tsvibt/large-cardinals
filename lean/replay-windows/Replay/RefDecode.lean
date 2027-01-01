module
public import Replay.RefHilbert

@[expose] public section

/-! Interpreting every natural number as a formula makes it possible
to check schemes whose parameters can be arbitrary formula codes.
Zero denotes a tautology, as it is the empty premise. Any other
unrecognized node denotes falsity. Recognized connectives act
on the interpretations of both well-formed and malformed inputs. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family

noncomputable def node (x : ℕ) : Option (ℕ × ℕ × ℕ) := by
  classical
  exact if h : ∃ t : ℕ × ℕ × ℕ,
      x = pack natOps (pack natOps t.1 t.2.1) t.2.2 then some h.choose else none

private theorem node_pack (a b t : ℕ) :
    node (pack natOps (pack natOps a b) t) = some (a,b,t) := by
  have h : ∃ p : ℕ × ℕ × ℕ,
      pack natOps (pack natOps a b) t = pack natOps (pack natOps p.1 p.2.1) p.2.2 :=
    ⟨(a,b,t),rfl⟩
  rw [node,dite_eq_left h]
  obtain ⟨e,f⟩ := Form.pack_eq.mp h.choose_spec
  obtain ⟨ea,eb⟩ := Form.pack_eq.mp e
  exact congrArg some (Prod.ext ea.symm (Prod.ext eb.symm f.symm))

private theorem node_one : node 1 = none := by
  rw [node,dite_eq_right]
  rintro ⟨⟨a,b,t⟩,h⟩
  exact (Form.big a b t).ne h

private theorem node_bounds {x a b t : ℕ} (h : node x = some (a,b,t)) :
    a < x ∧ b < x := by
  unfold node at h
  split at h
  · rename_i e
    have eq := e.choose_spec
    rw [Option.some.inj h] at eq
    have l : pack natOps a b < pack natOps (pack natOps a b) t := by
      let y := pack natOps a b
      change y < (y+t+1)*(y+t+1)+y
      rw [Nat.mul_succ]
      omega
    rw [eq]
    exact ⟨(pack_bounds a b).1.trans_lt l,(pack_bounds a b).2.trans_lt l⟩
  contradiction

noncomputable def decode (x : ℕ) : Form :=
  match _h : node x with
  | some (a,b,1) => .eq a b
  | some (a,b,2) => .mem a b
  | some (a,b,3) => .imp (decode a) (decode b)
  | some (i,a,4) => .all i (decode a)
  | _ => if x = 0 then .imp .bot .bot else .bot
termination_by x
decreasing_by all_goals first | exact (node_bounds _h).1 | exact (node_bounds _h).2

theorem decode_zero : decode 0 = .imp .bot .bot := by
  have node_zero : node 0 = none := by
    rw [node,dite_eq_right]
    rintro ⟨⟨a,b,t⟩,h⟩
    exact (Nat.zero_lt_one.trans (Form.big a b t)).ne h
  rw [decode]
  split <;> simp_all

theorem decode_one : decode 1 = .bot := by
  rw [decode]
  split <;> simp_all [node_one]

theorem decode_eq (i j : ℕ) :
    decode (pack natOps (pack natOps i j) 1) = .eq i j := by
  rw [decode]
  split <;> simp_all [node_pack]

theorem decode_mem (i j : ℕ) :
    decode (pack natOps (pack natOps i j) 2) = .mem i j := by
  rw [decode]
  split <;> simp_all [node_pack]

theorem decode_imp (a b : ℕ) : decode (impCode natOps a b) = .imp (decode a) (decode b) := by
  change decode (pack natOps (pack natOps a b) 3) = _
  rw [decode]
  split <;> simp_all [node_pack]

theorem decode_gen (i a : ℕ) : decode (genCode natOps i a) = .all i (decode a) := by
  change decode (pack natOps (pack natOps i a) 4) = _
  rw [decode]
  split <;> simp_all [node_pack]

theorem decode_code (f : Form) : decode f.code = f := by
  induction f with
  | bot => exact decode_one
  | eq i j => exact decode_eq i j
  | mem i j => exact decode_mem i j
  | imp a b ih jh => exact (decode_imp _ _).trans (congrArg₂ Form.imp ih jh)
  | all i a ih => exact (decode_gen _ _).trans (congrArg (Form.all i) ih)

/-- A numerical test must accept all genuine axiom codes. It can also
accept other numbers if they decode to genuine axioms. -/
def Adequate (ax : ArForm) (A : Form → Prop) : Prop :=
  (∀ f : Form, A f → ax.sat natOps [f.code]) ∧
    ∀ x : ℕ, ax.sat natOps [x] → A (decode x)

variable {ax : ArForm} {A : Form → Prop}

theorem Recognizes.adequate (h : Recognizes ax A) : Adequate ax A := by
  refine ⟨fun f hf => (h _).mpr ⟨f,rfl,hf⟩,?_⟩
  intro x hx
  obtain ⟨f,rfl,hf⟩ := (h x).mp hx
  rwa [decode_code]

theorem Adequate.read (h : Adequate ax A) {x : ℕ}
    (p : Derives (rule (localRule ax) natOps) x) :
    x = 0 ∨ Proof A Infer (decode x) := by
  induction p with
  | zero => exact .inl rfl
  | @step a b c _ _ hr ih jh =>
    right
    rcases (rule_iff natOps ax _ _ _).mp hr with
      ⟨_,_,hc⟩ | ⟨ha,_,hb⟩ | ⟨ha,_,i,_,hc⟩
    · exact .given (h.2 c hc)
    · have ne : b ≠ 0 := by rw [hb]; exact (Nat.zero_lt_one.trans (Form.big a c 3)).ne'
      have pr := jh.resolve_left ne
      rw [hb,decode_imp] at pr
      exact .apply (ih.resolve_left ha) pr (.mp _ _)
    rw [hc,decode_gen]
    have pr := ih.resolve_left ha
    exact .apply pr pr (.gen i _)

theorem Adequate.write (h : Adequate ax A) {f : Form} (p : Proof A Infer f) :
    Derives (rule (localRule ax) natOps) f.code := by
  induction p with
  | given hf =>
    exact .step .zero .zero ((rule_iff natOps ax _ _ _).mpr (.inl ⟨rfl,rfl,h.1 _ hf⟩))
  | apply _ _ hs ih jh =>
    refine .step ih jh ((rule_iff natOps ax _ _ _).mpr ?_)
    cases hs with
    | mp => exact .inr (.inl ⟨Form.nonzero _,Form.nonzero _,rfl⟩)
    | gen i => exact .inr (.inr ⟨Form.nonzero _,rfl,i,Form.gen_bound i _,rfl⟩)

/-- The correspondence holds at every actual formula, even when
some intermediate lines are noncanonical codes. -/
theorem Adequate.iff_code (h : Adequate ax A) (f : Form) :
    Derives (rule (localRule ax) natOps) f.code ↔ Proof A Infer f := by
  refine ⟨fun p => ?_,h.write⟩
  have d := (h.read p).resolve_left f.nonzero
  rwa [decode_code] at d

theorem adequate_iff (h : Adequate ax A) :
    Derives (rule (localRule ax) natOps) 1 ↔ Proof A Infer .bot :=
  h.iff_code .bot

end Replay.Refutation.Hilbert
