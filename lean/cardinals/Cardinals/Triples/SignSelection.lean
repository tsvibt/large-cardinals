module

public import Cardinals.Triples.SignInduction
public import Cardinals.Triples.SelectionConnectives

/-!
# The compiler's two clashes from an internal sign computation

The table, computation, output row and interpretation of the names
can vary between realizations. Only local decoding at one assignment
is assumed. No test for eventual truth occurs in the decoding.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Code Code.Internal

/-- A single decoded computation with one output row. -/
structure SignRun (T : Trials M) (w p n x y : M) where
  g : M
  e : M
  s : M
  t : Valid false g e s
  B : M
  H : M
  h : M
  base : Column t H B
  program : Signs.Program t B H h
  length : M
  index : M
  checked : program.Checked length
  inside : index < length
  U : M
  W : M
  a : M
  active : Available t H h B U
  chain : Chain t h (program.row index).cost U W
  valid : (program.row index).domain.valid (point t U 0) a
  old : (program.row index).context.holds U a
  pos : T.sat w p → (program.row index).answer.pos.holds U a
  neg : T.sat w n → (program.row index).answer.neg.holds U a
  rejectPos : T.sat w x → (program.row index).answer.pos.K.holds U a
  rejectNeg : T.sat w y → (program.row index).answer.neg.K.holds U a

variable {Q : Requests M} {T : Trials M} {s guard p n x y h l : M}

theorem Opposite.of_runs (rx : Q.Reject T s x p) (ry : Q.Reject T s y n)
    (ready : ∀ v ∈ guard, Q.chosen T s v)
    (read : ∀ w, T.room h l w → T.fits guard w → Nonempty (SignRun T w p n x y)) :
    Opposite Q T s p n := by
  refine ⟨⟨x,y,rx,ry,⟨guard,ready,h,l,?_⟩,⟨guard,ready,h,l,?_⟩⟩⟩
  · intro w cap fit yes no
    obtain ⟨z⟩ := read w cap fit
    have good := z.program.correct z.base z.checked z.inside
    exact good.direct z.active z.chain z.valid z.old ⟨z.pos yes,z.neg no⟩
  intro w cap fit left right
  obtain ⟨z⟩ := read w cap fit
  have good := z.program.correct z.base z.checked z.inside
  exact good.dual z.active z.chain z.valid z.old ⟨z.rejectPos left,z.rejectNeg right⟩

end Cardinals.Triples.Selection
end
