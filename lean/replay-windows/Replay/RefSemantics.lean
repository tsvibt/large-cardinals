module
public import Replay.RefComposition
public import Replay.RefDecode

@[expose] public section

/-! A countable first-order structure gives the truth clauses over
the standard numbers. The assignments used here are finite updates
of one fixed assignment. Every value can be substituted at any slot.
This external result does not assert provability in the source. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family Host

variable {D : Type}

def assign (s : ℕ → D) (i : ℕ) (x : D) (j : ℕ) := if j = i then x else s j

def Form.eval (R : D → D → Prop) (s : ℕ → D) : Form → Prop
  | .bot => False
  | .mem i j => R (s i) (s j)
  | .eq i j => s i = s j
  | .imp a b => a.eval R s → b.eval R s
  | .all i a => ∀ x, a.eval R (assign s i x)

def Models (R : D → D → Prop) (A : Form → Prop) := ∀ f, A f → ∀ s, f.eval R s

theorem proof_sound {R : D → D → Prop} {A : Form → Prop} {f : Form}
    (h : Models R A) (p : Proof A Infer f) : ∀ s, f.eval R s := by
  induction p with
  | given a => exact h _ a
  | apply _ _ step ih jh =>
    cases step with
    | mp => exact fun s => jh s (ih s)
    | gen => exact fun _ _ => ih _

private def updates (d : D) : List (ℕ × D) → ℕ → D
  | [] => fun _ => d
  | (i,x) :: xs => assign (updates d xs) i x

theorem assignments [Countable D] [Nonempty D] :
    ∃ σ : ℕ → ℕ → D, ∀ w i x, ∃ u, σ u = assign (σ w) i x := by
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  obtain ⟨l,onto⟩ := exists_surjective_nat (List (ℕ × D))
  refine ⟨fun n => updates d (l n),fun w i x => ?_⟩
  obtain ⟨u,e⟩ := onto ((i,x) :: l w)
  exact ⟨u,congrArg (updates d) e⟩

/-- Represent arbitrary binary relations in the full standard set sort. -/
private theorem table (r : ℕ → ℕ → Prop) :
    ∃ b : ℕ → Bool, ∀ i j, b (pack natOps i j) = true ↔ r i j := by
  classical
  refine ⟨fun z => decide (∃ i j, pack natOps i j = z ∧ r i j),?_⟩
  intro i j
  simp [Form.pack_eq]

variable {ax : ArForm} {A : Form → Prop}

/-- A countable structure supplies all compositional clauses at once.
Use the total decoding map on arbitrary inputs, including noncanonical
instances of the numerical templates. -/
theorem compositional_of_model [Countable D] [Nonempty D] {R : D → D → Prop}
    (code : Adequate ax A) (h : Models R A) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval (compositional ax) ns ss := by
  obtain ⟨σ,hu⟩ := assignments (D := D)
  obtain ⟨v,hv⟩ := table (fun a w => (decode a).eval R (σ w))
  obtain ⟨e,he⟩ := table (fun t u => ∃ w i x,
    pack natOps w i = t ∧ σ u = assign (σ w) i x)
  have ev (a w) : truth standard.ambient v a w ↔ (decode a).eval R (σ w) := hv _ _
  have ed (w i u) :
      edge standard.ambient e w i u ↔ ∃ x, σ u = assign (σ w) i x := by
    change e (pack natOps (pack natOps w i) u) = true ↔ _
    simp [he,Form.pack_eq]
  apply (compositional_eval _ _ _ _).mpr
  refine ⟨e,v,?_,?_,?_,?_,?_,?_⟩
  · intro w
    exact (ev 0 w).mpr (by rw [decode_zero]; exact id)
  · exact fun w ht => by simpa [decode_one,Form.eval] using (ev 1 w).mp ht
  · exact fun a ha w => (ev a w).mpr (h _ (code.2 a ha) _)
  · intro a c w
    change truth standard.ambient v (impCode natOps a c) w ↔ _
    rw [ev,decode_imp,Form.eval,ev,ev]
  · intro a i w
    change truth standard.ambient v (genCode natOps i a) w ↔ _
    rw [ev,decode_gen,Form.eval]
    constructor
    · intro all u rel
      obtain ⟨x,eq⟩ := (ed _ _ _).mp rel
      exact (ev _ _).mpr (eq.symm ▸ all x)
    intro all x
    obtain ⟨u,eq⟩ := hu w i x
    rw [← eq]
    exact (ev _ _).mp (all u ((ed _ _ _).mpr ⟨x,eq⟩))
  intro w i
  refine (ed _ _ _).mpr ⟨σ w i,?_⟩
  funext j
  by_cases eq : j = i <;> simp [assign,eq]

theorem witness_of_model [Countable D] [Nonempty D] {R : D → D → Prop}
    (code : Recognizes ax A) (h : Models R A) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval (witness ax) ns ss := by
  obtain ⟨e,v,t⟩ := (compositional_eval _ ax ns ss).mp
    (compositional_of_model code.adequate h ns ss)
  exact (witness_eval _ _ _ ax).mpr ⟨e,v,t.clauses⟩

end Replay.Refutation.Hilbert
