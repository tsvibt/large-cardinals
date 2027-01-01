module

public import Cardinals.Triples.SyntaxOutput
public import Cardinals.Triples.MatrixSelect

/-!
# From compiled formulas to selected opposites

The same formula and depth are used throughout. The trial, assignment,
context and size of the compilation can vary with the realization.
Only implications from raw hits to compiled answers are required.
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
open scoped Cardinals.Triples.Reflection


theorem Inputs.packet {p b c n B H : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {Z : V → Scope t B H (height b)}
    (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    ∃ F : Signs (Z n).dom (rankAt b c),
      Packet p (directory b c n) 0 (entry (Z n).ctx F (charge (allow b c))) ∧
      Safe (Z n).ctx F (charge (allow b c)) := by
  obtain ⟨F,pair,ok⟩ := a.correct fit sf
  exact ⟨F,(a.site fit sf).packet pair,ok⟩

structure Observation (T : Trials V) (w c n a d x y : V) where
  b : V
  t : Valid false (graph (world (compile b))) (unit (world (compile b)))
    (carrier (world (compile b)))
  B : V
  H : V
  Z : V → Scope t B H (height b)
  inputs : Inputs b Z
  fits : Fit b c n
  S : V
  W : V
  z : V
  active : Available t H (height b) B S
  path : Chain t (height b) (charge (allow b c)) S W
  valid : (Z n).dom.valid (point t S 0) z
  held : (Z n).ctx.holds S z
  pos : T.sat w a → bitAt b 11 ⟪c,n,S,z⟫
  neg : T.sat w d → bitAt b 12 ⟪c,n,S,z⟫
  kpos : T.sat w x → bitAt b 13 ⟪c,n,S,z⟫
  kneg : T.sat w y → bitAt b 14 ⟪c,n,S,z⟫

variable {Q : Requests V} {T : Trials V} {s guard a d x y l h w c n : V}

theorem Observation.excludes (r : Observation T w c n a d x y)
    (sf : IsSemiformula ℒₛₑₜ n c) :
    (¬(T.sat w a ∧ T.sat w d)) ∧ (¬(T.sat w x ∧ T.sat w y)) := by
  have no := compiled_exclusions r.inputs r.fits sf r.active r.path r.valid r.held
  exact ⟨fun z => no.1 ⟨r.pos z.1,r.neg z.2⟩,fun z => no.2 ⟨r.kpos z.1,r.kneg z.2⟩⟩

theorem opposite (sf : IsSemiformula ℒₛₑₜ n c)
    (rx : Q.Reject T s x a) (ry : Q.Reject T s y d)
    (ready : ∀ v ∈ guard, Q.chosen T s v)
    (read : ∀ w, T.room h l w → T.fits guard w → Nonempty (Observation T w c n a d x y)) :
    Opposite Q T s a d := by
  refine ⟨⟨x,y,rx,ry,⟨guard,ready,h,l,?_⟩,⟨guard,ready,h,l,?_⟩⟩⟩
  · intro w cap fit yes no
    obtain ⟨r⟩ := read w cap fit
    exact (r.excludes sf).1 ⟨yes,no⟩
  intro w cap fit left right
  obtain ⟨r⟩ := read w cap fit
  exact (r.excludes sf).2 ⟨left,right⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
