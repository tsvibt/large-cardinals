module

public import Cardinals.Triples.LabelGate

/-!
# The finite search space for each new label

Only the earlier table S occurs in the bound on observation and
slot indices. The additional arithmetic test can inspect all of S.
It cannot change the array laws or inspect its own stage.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


instance under_def : ℒₒᵣ-function₁[V] under :=
  FFL.FirstOrder.Defined.to_definable ⟨under_defined.df⟩

/-- Five fields suffice for ⟪tag,t₁,t₂,x,y⟫. The size parameter also
reserves space for the metadata of a strict cell. -/
def cap (v : V) := ⟪v,v,v,v,v⟫

instance cap_def : ℒₒᵣ-function₁[V] cap := by
  unfold cap
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

/-- A clean six-point spine is a set of pairs. Its code can be much
larger than the individual coordinates, even at an empty stage. -/
def reserveSpine (w : V) := under (⟪(5 : V),carrier w⟫ + 1)

instance reserveSpine_def : ℒₒᵣ-function₁[V] reserveSpine := by
  unfold reserveSpine
  apply DefinableFunction₁.comp (F := under)
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  infer_instance

def size (w S : V) := carrier w + (S + reserveSpine w) + 16

def Pool (w S a : V) :=
  (∀ i ∈ data a, i ≤ cap (size w S)) ∧
  ∀ i ∈ slots a, i ≤ ⟪⟪square w,carrier w⟫,S⟫

instance size_def : ℒₒᵣ-function₂[V] size := by
  unfold size
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := reserveSpine); infer_instance
  infer_instance

instance pool_def : ℒₒᵣ-relation₃[V] Pool := by
  unfold Pool
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := data); infer_instance
    apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := cap)
    apply DefinableFunction₂.comp (F := size) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := slots); infer_instance
  apply DefinableRel.comp (P := (· ≤ ·))
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := square); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  infer_instance

theorem below_bound {a i : V} (h : ∀ j ∈ a, j ≤ i) : a ≤ under (i+1) :=
  le_of_subset fun j hj => mem_under_iff.mpr (lt_succ_iff_le.mpr (h j hj))

/-- Completeness of the size check for the slot part. A slot answer
is literally the code of a label already admitted at the later time. -/
theorem slot_bound {w S x a : V} (safe : Safe w S x a) :
    ∀ i ∈ slots a, i ≤ ⟪⟪square w,carrier w⟫,S⟫ := by
  intro i hi
  obtain ⟨f,y,live,high,rfl⟩ := (safe.2.1 i).mp hi
  have bound := lt_of_mem_rng (safe.1 f y live high)
  have act := mem_actions.mp live.1
  obtain ⟨n,u,_,eq⟩ := act.2
  exact pair_le_pair (pair_le_pair (eq.symm ▸ code_le w n u)
    (lt_of_mem live.2.1).le) bound.le

/-- The additional check, with arguments trial, earlier table,
current time and candidate. -/
structure Filter (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  test : V → V → V → V → Prop
  arith : ℒₒᵣ-relation₄ test

namespace Filter
variable (d : Filter V)

def gate (w S x a : V) :=
  x ∈ carrier w ∧ π₁ a ∈ carrier w ∧ Pool w S a ∧
    ∀ y ∈ carrier w, level w x y → Safe w S y a ∧ d.test w S y a

theorem gate_def : ℒₒᵣ-relation₄ d.gate := by
  have := d.arith
  unfold gate
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Pool) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := level) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := Safe) <;> infer_instance
  apply DefinableRel₄.comp (P := d.test) <;> infer_instance

def scheme : Scheme V where
  stage := rank
  passes w S p := d.gate w S (π₁ p) (π₂ p)
  stage_def := rank_def
  passes_def := by
    have := d.gate_def
    apply DefinableRel₄.comp (P := d.gate)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  small w S := by
    let obs := under (cap (size w S)+1)
    let target := under (⟪⟪square w,carrier w⟫,S⟫+1)
    refine ⟨⟪carrier w,carrier w,obs,target⟫ + 1,fun p h => lt_succ_iff_le.mpr ?_⟩
    obtain ⟨x,a,rfl⟩ : ∃ x a, p = ⟪x,a⟫ := ⟨π₁ p,π₂ p,(pair_unpair p).symm⟩
    simp only [pi₁_pair,pi₂_pair] at h
    obtain ⟨hx,ht,⟨obsOk,futOk⟩,_⟩ := h
    have rep : ⟪π₁ a,data a,slots a⟫ = a := by rw [data,slots,pair_unpair,pair_unpair]
    have bound : ⟪π₁ a,data a,slots a⟫ ≤ ⟪carrier w,obs,target⟫ :=
      pair_le_pair (lt_of_mem ht).le (pair_le_pair (below_bound obsOk) (below_bound futOk))
    rw [rep] at bound
    exact pair_le_pair (lt_of_mem hx).le bound
  height := height

def prior (w x a : V) := d.scheme.cut w (d.scheme.table w) (rank w ⟪x,a⟫)

def valid (w x a : V) := ⟪x,a⟫ ∈ d.scheme.table w

theorem valid_def : ℒₒᵣ-relation₃ d.valid := by
  have := d.scheme.table_def
  unfold valid
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₁.comp (F := d.scheme.table); infer_instance

theorem valid_iff (w x a : V) : d.valid w x a ↔ d.gate w (d.prior w x a) x a := by
  rw [valid,d.scheme.correct w]
  change d.gate w (d.prior w x a) (π₁ ⟪x,a⟫) (π₂ ⟪x,a⟫) ↔ _
  rw [pi₁_pair,pi₂_pair]

theorem mem_prior (w x a y z : V) : ⟪y,z⟫ ∈ d.prior w x a ↔
    d.valid w y z ∧ rank w ⟪y,z⟫ < rank w ⟪x,a⟫ :=
  d.scheme.mem_cut

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
