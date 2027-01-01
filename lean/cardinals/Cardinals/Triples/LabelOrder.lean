module

public import Cardinals.Triples.LabelStages

/-!
# The order in which to enumerate labels

For a trial w = ⟪g,e,s,b,extra⟫, a row has the form ⟪time,label⟫.
The first field of a label is its cell top. The stage is the actual
bit set of preceding (time,top) keys. No externally finite enumeration
or numbering of equivalence classes is used.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def graph (w : V) := π₁ w
def unit (w : V) := π₁ (π₂ w)
def carrier (w : V) := π₁ (π₂ (π₂ w))
def base (w : V) := π₁ (π₂ (π₂ (π₂ w)))

def Ready (w : V) := Valid false (graph w) (unit w) (carrier w)

instance graph_def : ℒₒᵣ-function₁[V] graph := fst_arith
instance unit_def : ℒₒᵣ-function₁[V] unit := by
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance
instance carrier_def : ℒₒᵣ-function₁[V] carrier := by
  apply DefinableFunction₁.comp (F := pi₁)
  iterate 2 apply DefinableFunction₁.comp (F := pi₂)
  infer_instance
instance base_def : ℒₒᵣ-function₁[V] base := by
  apply DefinableFunction₁.comp (F := pi₁)
  iterate 3 apply DefinableFunction₁.comp (F := pi₂)
  infer_instance

def leq (w x y : V) := cmp false (graph w) (unit w) x y

instance leq_def : ℒₒᵣ-relation₃[V] leq := by
  unfold leq
  apply DefinableRel₄.comp (P := cmp false)
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · apply DefinableFunction₁.comp (F := unit); infer_instance
  all_goals infer_instance

def level (w x y : V) := leq w x y ∧ leq w y x

instance level_def : ℒₒᵣ-relation₃[V] level := by
  unfold level
  apply Definable.and <;> apply DefinableRel₃.comp (P := leq) <;> infer_instance

def key (p : V) := ⟪π₁ p,π₁ (π₂ p)⟫
def Legal (w i : V) := π₁ i ∈ carrier w ∧ π₂ i ∈ carrier w

def Earlier (w i j : V) :=
  ¬leq w (π₁ i) (π₁ j) ∨ (level w (π₁ i) (π₁ j) ∧ ¬leq w (π₂ j) (π₂ i))

instance key_def : ℒₒᵣ-function₁[V] key := by
  unfold key
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

instance legal_def : ℒₒᵣ-relation[V] Legal := by
  unfold Legal
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := carrier); infer_instance

instance earlier_def : ℒₒᵣ-relation₃[V] Earlier := by
  unfold Earlier
  apply Definable.or
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    all_goals apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    all_goals apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  all_goals apply DefinableFunction₁.comp (F := pi₂); infer_instance

def lower (w j : V) : V :=
  Classical.epsilon (fun a : V => ∀ i, i ∈ a ↔ Legal w i ∧ Earlier w i j)

variable {w i j k : V}

theorem mem_lower : i ∈ lower w j ↔ Legal w i ∧ Earlier w i j := by
  have ar : ℒₒᵣ-predicate[V] (fun i => Legal w i ∧ Earlier w i j) := by
    apply Definable.and
    · apply DefinableRel.comp (P := Legal) <;> infer_instance
    apply DefinableRel₃.comp (P := Earlier) <;> infer_instance
  obtain ⟨a,h⟩ := finite_part ar (carrier w ×ʰᶠ carrier w)
  have ex : ∃ a : V, ∀ i, i ∈ a ↔ Legal w i ∧ Earlier w i j :=
    ⟨a,fun i => (h i).trans ⟨And.right,fun u =>
      ⟨lt_of_mem (mem_product_iff'.mpr u.1),u⟩⟩⟩
  exact Classical.epsilon_spec ex i

instance lower_def : ℒₒᵣ-function₂[V] lower := by
  have ar : ℒₒᵣ-relation₃[V] (fun a w j => ∀ i, i ∈ a ↔ Legal w i ∧ Earlier w i j) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Legal) <;> infer_instance
    apply DefinableRel₃.comp (P := Earlier) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = lower (v 1) (v 2) ↔ _
  constructor
  · intro eq x
    rw [eq,mem_lower]
  intro h
  exact mem_ext fun x => (h x).trans mem_lower.symm

def rank (w p : V) := lower w (key p)

instance rank_def : ℒₒᵣ-function₂[V] rank := by
  unfold rank
  apply DefinableFunction₂.comp (F := lower)
  · infer_instance
  apply DefinableFunction₁.comp (F := key); infer_instance

theorem height (w : V) : ∃ h, ∀ p, rank w p < h := by
  refine ⟨(carrier w ×ʰᶠ carrier w)+1, fun p => lt_succ_iff_le.mpr ?_⟩
  exact le_of_subset fun i hi => mem_product_iff'.mpr (mem_lower.mp hi).1

variable (t : Valid false (graph w) (unit w) (carrier w))

include t

theorem lex_trans (hi : Legal w i) (hj : Legal w j) (hk : Legal w k)
    (a : Earlier w i j) (b : Earlier w j k) : Earlier w i k := by
  have trans {x y z : V} (hx : x ∈ carrier w) (hy : y ∈ carrier w) (hz : z ∈ carrier w)
      (h : leq w x y) (e : leq w y z) : leq w x z :=
    (t.2.2.2 _ hx _ hy _ hz).2 h e
  rcases a with a | ⟨ai,atop⟩
  · have rev : leq w (π₁ k) (π₁ j) := by
      rcases b with b | b
      · exact (t.2.2.1 _ hj.1 _ hk.1).2.resolve_left b
      exact b.1.2
    exact .inl fun h => a (trans hi.1 hk.1 hj.1 h rev)
  rcases b with b | ⟨bi,btop⟩
  · exact .inl fun h => b (trans hj.1 hi.1 hk.1 ai.2 h)
  have kj := (t.2.2.1 _ hj.2 _ hk.2).2.resolve_right btop
  exact .inr ⟨⟨trans hi.1 hj.1 hk.1 ai.1 bi.1,trans hk.1 hj.1 hi.1 bi.2 ai.2⟩,
    fun h => atop (trans hj.2 hk.2 hi.2 kj h)⟩

theorem lower_lt (hi : Legal w i) (hj : Legal w j) (a : Earlier w i j) :
    lower w i < lower w j := by
  have le : lower w i ≤ lower w j := le_of_subset fun k h =>
    mem_lower.mpr ⟨(mem_lower.mp h).1,lex_trans t (mem_lower.mp h).1 hi hj (mem_lower.mp h).2 a⟩
  apply le.lt_of_ne
  intro eq
  have bad : i ∈ lower w i := eq.symm ▸ (show i ∈ lower w j from mem_lower.mpr ⟨hi,a⟩)
  have self {x : V} (hx : x ∈ carrier w) : leq w x x :=
    (t.2.1 _ hx).2.2
  exact (mem_lower.mp bad).2.elim (fun h => h (self hi.1)) (fun h => h.2 (self hi.2))

theorem lower_same (hi : Legal w i) (hj : Legal w j)
    (eq : level w (π₁ i) (π₁ j)) (top : π₂ i = π₂ j) : lower w i = lower w j := by
  apply mem_ext
  intro k
  rw [mem_lower,mem_lower]
  apply and_congr_right
  intro hk
  have tr {x y z : V} (hx : x ∈ carrier w) (hy : y ∈ carrier w) (hz : z ∈ carrier w)
      (h : leq w x y) (e : leq w y z) : leq w x z :=
    (t.2.2.2 _ hx _ hy _ hz).2 h e
  have a : leq w (π₁ k) (π₁ i) ↔ leq w (π₁ k) (π₁ j) :=
    ⟨fun e => tr hk.1 hi.1 hj.1 e eq.1,fun e => tr hk.1 hj.1 hi.1 e eq.2⟩
  have b : leq w (π₁ i) (π₁ k) ↔ leq w (π₁ j) (π₁ k) :=
    ⟨fun e => tr hj.1 hi.1 hk.1 eq.2 e,fun e => tr hi.1 hj.1 hk.1 eq.1 e⟩
  unfold Earlier level
  rw [a,b,top]

end Cardinals.Triples.Code.Internal.LabelsPA
end
