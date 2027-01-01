module

public import Cardinals.Triples.SyntaxGates

/-!
# Numerical certificates for PA induction

One arithmetic relation states that a row has the prescribed type
and satisfies the two transport laws. A six-field numeric record
supplies the context, both answers and both rejection addresses.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs

def RowOK (p i d r : V) :=
  i < len p ∧ dep p i = r ∧ env p i = d ∧ Good p i

instance RowOK_def : ℒₒᵣ-relation₄[V] RowOK := by
  unfold RowOK
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := len); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := env) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := Good) <;> infer_instance

section
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {o : Labels (carrier (world p))} {L K : Slots t o}
    {A C : RankTest L r}

theorem row_iff (hb : o.val = base (world p)) (fr : Frame L d) :
    RowOK p i d r ↔ ∃ T : RankTest L r, Gives p i d T := by
  constructor
  · rintro ⟨hi,rfl,rfl,g⟩
    obtain ⟨T,hT⟩ := (good_iff hb fr).mp g
    exact ⟨T,hi,rfl,rfl,hT⟩
  rintro ⟨T,hi,eq,ed,read⟩
  subst r
  subst d
  exact ⟨hi,rfl,rfl,read.good hb fr⟩

end

def Listed (b c n d : V) :=
  fieldAt d 0 0 = charge (allow b c) ∧
  fieldAt d 0 1 = addr b c n 0 ∧
  fieldAt d 0 2 = addr b c n 11 ∧
  fieldAt d 0 3 = addr b c n 12 ∧
  fieldAt d 0 4 = addr b c n 13 ∧
  fieldAt d 0 5 = addr b c n 14

instance Listed_def : ℒₒᵣ-relation₄[V] Listed := by
  unfold Listed
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    apply DefinableFunction₁.comp (F := charge)
    apply DefinableFunction₂.comp (F := allow) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    apply DefinableFunction₄.comp (F := addr) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    apply DefinableFunction₄.comp (F := addr) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    apply DefinableFunction₄.comp (F := addr) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    apply DefinableFunction₄.comp (F := addr) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
  apply DefinableFunction₄.comp (F := addr) <;> infer_instance

theorem listed_exists (b c n : V) : ∃ d, Listed b c n d := by
  obtain ⟨z,h0,h1,h2,h3,h4,h5⟩ := six (charge (allow b c))
    (addr b c n 0) (addr b c n 11) (addr b c n 12) (addr b c n 13) (addr b c n 14)
  obtain ⟨d,_,h⟩ := snoc 0 0 z
  refine ⟨d,?_⟩
  simp only [Listed,fieldAt,h]
  exact ⟨h0,h1,h2,h3,h4,h5⟩

def directory (b c n : V) := Classical.epsilon (Least (Listed b c n))

theorem listed_least (b c n : V) : Least (Listed b c n) (directory b c n) := by
  apply Classical.epsilon_spec
  apply least_arith _ (listed_exists b c n)
  apply DefinableRel₄.comp (P := Listed) <;> infer_instance

theorem listed (b c n : V) : Listed b c n (directory b c n) := (listed_least b c n).1

instance directory_def : ℒₒᵣ-function₃[V] directory := by
  have ar : ℒₒᵣ-relation₄[V] (fun d b c n => Least (Listed b c n) d) := by
    unfold Least
    definability
  exact ar.of_iff fun v => show v 0 = directory (v 1) (v 2) (v 3) ↔ _ from
    ⟨fun eq => eq.symm ▸ listed_least _ _ _,fun h => h.unique (listed_least _ _ _)⟩

variable {p : V}

def Cert (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H b c n : V) :=
  RowOK p (addr b c n 11) (frame b n) (rankAt b c) ∧
  RowOK p (addr b c n 12) (frame b n) (rankAt b c) ∧
  Clear t B H (height b) (directory b c n) 0

theorem cert_def (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H b : V) : ℒₒᵣ-relation (Cert t B H b) := by
  have cl : ℒₒᵣ-relation[V] (Clear t B H (height b)) := by
    unfold Clear
    apply Definable.all
    apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Chain t)
      · infer_instance
      · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      all_goals infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Ok)
      · apply DefinableFunction₂.comp (F := env)
        · infer_instance
        apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := test)
      · infer_instance
      · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      · infer_instance
      infer_instance
    apply Definable.and
    · apply Definable.not
      apply Definable.and
      · apply DefinableRel₄.comp (P := test)
        · infer_instance
        · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
        · infer_instance
        infer_instance
      apply DefinableRel₄.comp (P := test)
      · infer_instance
      · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      · infer_instance
      infer_instance
    apply Definable.not
    apply Definable.and
    · apply DefinableRel₄.comp (P := test)
      · infer_instance
      · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      · infer_instance
      infer_instance
    apply DefinableRel₄.comp (P := test)
    · infer_instance
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    · infer_instance
    infer_instance
  unfold Cert
  apply Definable.and
  · apply DefinableRel₄.comp (P := RowOK)
    · infer_instance
    · apply DefinableFunction₄.comp (F := addr) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₂.comp (F := rankAt) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := RowOK)
    · infer_instance
    · apply DefinableFunction₄.comp (F := addr) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₂.comp (F := rankAt) <;> infer_instance
  apply DefinableRel.comp (P := Clear t B H (height b))
  · apply DefinableFunction₃.comp (F := directory) <;> infer_instance
  infer_instance

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
