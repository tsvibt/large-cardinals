module

public import Cardinals.Triples.MatrixSafety
public import Cardinals.Triples.SignSelection

/-!
# Local decoding and selection

A consumer may represent an earlier result by any equivalent tests on
the admissible inputs. There is no assumption of a single externally
chosen list of tests, or of equality on junk codes. The final signs
and both of their rejections are read as numeric matrix bits.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Signs
variable {p d j n B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}


def LocalCheck (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H h d n : V) :=
  ∀ i < n, ∃ u : Entry t B H h, Packet p d i u ∧
    Instruction (fun v => ∃ k < i, Packet p d k v) u

theorem LocalCheck.clear (check : LocalCheck t B H h d n) (base : Column t H B)
    (low : j < n) : Clear t B H h d j := by
  have ar : ℒₒᵣ-predicate[V] (fun i => i < n → Clear t B H h d i) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    exact clear_def t B H h d
  refine Selection.strong ar ?_ j low
  intro i ih hi
  obtain ⟨u,out,rule⟩ := check i hi
  apply out.iff_clear.mpr
  apply rule.check base
  rintro _ ⟨k,lt,operand⟩
  exact operand.iff_clear.mp (ih k lt (lt.trans hi))

/-- One assignment at a large enough trial. No sign values at other
assignments, and no choice of representative tests, occur in the
four implications from the request tokens. -/
structure Run (T : Trials V) (w a b x y : V) where
  prog : V
  trial : Valid false (graph (world prog)) (unit (world prog)) (carrier (world prog))
  B : V
  H : V
  h : V
  base : Column trial H B
  directory : V
  length : V
  index : V
  check : LocalCheck trial B H h directory length
  inside : index < length
  S : V
  W : V
  z : V
  active : Available trial H h B S
  path : Chain trial h (fieldAt directory index 0) S W
  valid : Ok (env prog (fieldAt directory index 1)) (zget S 0) z
  held : test prog (fieldAt directory index 1) S z
  pos : T.sat w a → test prog (fieldAt directory index 2) S z
  neg : T.sat w b → test prog (fieldAt directory index 3) S z
  kpos : T.sat w x → test prog (fieldAt directory index 4) S z
  kneg : T.sat w y → test prog (fieldAt directory index 5) S z

variable {Q : Requests V} {T : Trials V} {s guard a b x y l w : V}

theorem Run.excludes (r : Run T w a b x y) :
    (¬(T.sat w a ∧ T.sat w b)) ∧ (¬(T.sat w x ∧ T.sat w y)) := by
  have no := r.check.clear r.base r.inside _ _ _ r.active r.path r.valid r.held
  exact ⟨fun z => no.1 ⟨r.pos z.1,r.neg z.2⟩,fun z => no.2 ⟨r.kpos z.1,r.kneg z.2⟩⟩

theorem opposite (rx : Q.Reject T s x a) (ry : Q.Reject T s y b)
    (ready : ∀ v ∈ guard, Q.chosen T s v)
    (read : ∀ w, T.room h l w → T.fits guard w → Nonempty (Run T w a b x y)) :
    Opposite Q T s a b := by
  refine ⟨⟨x,y,rx,ry,⟨guard,ready,h,l,?_⟩,⟨guard,ready,h,l,?_⟩⟩⟩
  · intro w cap fit yes no
    obtain ⟨r⟩ := read w cap fit
    exact r.excludes.1 ⟨yes,no⟩
  intro w cap fit left right
  obtain ⟨r⟩ := read w cap fit
  exact r.excludes.2 ⟨left,right⟩

end Cardinals.Triples.Code.Internal.MatrixPA
end
