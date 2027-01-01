module

public import Cardinals.Triples.TupleZero

/-!
# Substituting the current label of zero into a signed reading

The bound zero label is transported with the two arguments and
exists at any available start. On a bottom parent the answer uses
the numerical test instead.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Cell
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (k B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V)
    {x y : Labels (carrier w)} {S U a z : V}

abbrev pairs := (domainAt t k B H hb d h).prod (domainAt t k B H hb d h)
abbrev triplesAt := (domainAt t k B H hb d h).prod (pairs t k B H hb d h)

def atZero (a z : V) := ⟪π₂ a,z,π₁ a⟫

instance atZero_def : ℒₒᵣ-function₂[V] atZero := by
  unfold atZero
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def zeroCode (S z : V) := Ground.CodeAt t H B (policy t k B H hb d h) (point t S 0) 0 z

theorem zeroCode_def : ℒₒᵣ-relation (zeroCode t k B H hb d h) := by
  let P := Ground.pool t H B (policy t k B H hb d h)
  have := P.valid_def
  change ℒₒᵣ-relation[V] (fun S z => P.valid w (coord t S 0) z ∧
    π₁ z = base w ∧ LabelsPA.fieldAt z 5 = 0)
  apply Definable.and
  · apply DefinableRel₃.comp (P := P.valid)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  infer_instance

theorem atZero_push (f : Action t (point t B H)) (x y : Labels (carrier w)) (a z : V) :
    atZero ((pairs t k B H hb d h).push f x y a) ((domainAt t k B H hb d h).push f x y z) =
    (triplesAt t k B H hb d h).push f x y (atZero a z) := by
  simp only [atZero,triplesAt,pairs,push_any,pi₁_pair,pi₂_pair]

variable (A : RankTest (triplesAt t k B H hb d h) (1+1)) (N : V → Prop)

def evaluates (S a : V) :=
  (π₁ (π₂ a) = base w ∧ N a) ∨
  (π₁ (π₂ a) ≠ base w ∧ ∃ z, zeroCode t k B H hb d h S z ∧ A.holds S (atZero a z))

theorem evaluates_def (dn : ℒₒᵣ-predicate N) : ℒₒᵣ-relation (evaluates t k B H hb d h A N) := by
  have := zeroCode_def t k B H hb d h
  have := A.defined
  unfold evaluates
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableFunction₁.comp (F := base); infer_instance
    apply DefinablePred.comp (P := N); infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := zeroCode t k B H hb d h) <;> infer_instance
  apply DefinableRel.comp (P := A.holds)
  · infer_instance
  apply DefinableFunction₂.comp (F := atZero) <;> infer_instance

def StableAt :=
  ∀ (x y : Labels (carrier w)) (a : V), (pairs t k B H hb d h).valid x a →
    ∀ f : Action t (point t B H), t.table.le (f.fn x) y → y ≠ t.table.e →
      π₁ (π₂ a) = base w → (N ((pairs t k B H hb d h).push f x y a) ↔ N a)

theorem change_column (stable : StableAt t k B H hb d h N)
    (ha : (pairs t k B H hb d h).valid (point t S 0) a)
    (f : Action t (point t B H)) (xy : t.table.le (f.fn (point t S 0)) (point t U 0))
    (vy : point t U 0 ≠ t.table.e)
    (moveA : ∀ u, (triplesAt t k B H hb d h).valid (point t S 0) u → A.holds S u →
      A.holds U ((triplesAt t k B H hb d h).push f (point t S 0) (point t U 0) u))
    (yes : evaluates t k B H hb d h A N S a) :
    evaluates t k B H hb d h A N U ((pairs t k B H hb d h).push f (point t S 0) (point t U 0) a) := by
  have same : π₁ (π₂ ((pairs t k B H hb d h).push f (point t S 0) (point t U 0) a)) = base w ↔
      π₁ (π₂ a) = base w := by
    rw [pairs,push_any,pi₂_pair]
    exact is_base t k B H hb d h ha.2 f xy vy
  rcases yes with ⟨lo,num⟩ | ⟨pos,z,hz,hit⟩
  · exact .inl ⟨same.mpr lo,(stable _ _ _ ha f xy vy lo).mpr num⟩
  refine .inr ⟨mt same.mp pos,(domainAt t k B H hb d h).push f (point t S 0) (point t U 0) z,
    Ground.push_number t hb H B (policy t k B H hb d h) f hz xy vy,?_⟩
  rw [atZero_push]
  refine moveA _ ?_ hit
  simp only [triplesAt,pairs,Slots.prod_valid,atZero]
  exact ⟨ha.2,hz.1,ha.1⟩

def substitute (dn : ℒₒᵣ-predicate N) (stable : StableAt t k B H hb d h N) :
    RankTest (pairs t k B H hb d h) (1+1) where
  holds := evaluates t k B H hb d h A N
  defined := evaluates_def t k B H hb d h A N dn
  image c u ha f send yes :=
    change_column t k B H hb d h A N stable ha f (send 0 zero_le).1 u.start
      (fun _ valid => A.image c u valid f send) yes
  grow c u ha rise yes :=
    change_column t k B H hb d h A N stable ha (.unit t (point t B H))
      (by simpa using rise.mono zero_le) u.start (fun _ valid => A.grow c u valid rise) yes

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end