module

public import Cardinals.Triples.ArithInstance
public import Cardinals.Triples.InternalSeeds

/-!
# An arithmetic formula record from F for arbitrary numerical support
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

/-- Only the arithmetic model, its instance of F, the predicate and the desired
height and support are inputs. In particular there is no layout hypothesis. -/
theorem in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (h n : V) (high : 5+1 ≤ h) :
    ∃ (D : Trial V) (T a : V), D.rel = R ∧ D.H = h ∧ D.h = h ∧ D.Realized T a ∧
      ∀ m ≤ n, ∃ u, D.Number T m u := by
  obtain ⟨g,e,s,B,d,S,x,U,W,av,paired,seen⟩ := seed_in_model model h (0+1) n
  have pack : ∃ w : V, graph w = g ∧ unit w = e ∧ carrier w = s ∧ base w = zget B h := by
    refine ⟨⟪g,e,s,zget B h,(0 : V)⟫,?_⟩
    simp [LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨w,rfl,rfl,rfl,eq⟩ := pack
  have hb : (point d.1 B h).val = base w := (av.edge.source.val le_rfl).trans eq.symm
  let D : Trial V := ⟨w,d.1,B,h,hb,h,high,R,ar⟩
  obtain ⟨_,_,A,_,_,_,first,into,_,tail⟩ := paired
  obtain ⟨T,step,_⟩ := tail.split
  obtain ⟨a,full⟩ := D.realize av first into step
  have past := Present.mono (y := point d.1 U 0) (y' := point d.1 T 0)
    seen (d.1.table.le_of_lt (step.sep zero_le zero_le))
  exact ⟨D,T,a,rfl,rfl,rfl,full,fun _ small => D.number (T := T) past small⟩

/-- Both signs occur on qualified numerical inputs at the same qualified record. -/
theorem equality (model : V↓[ℒₒᵣ] ⊧ F) :
    ∃ (D : Trial V) (T a u v : V), D.rel = Eq ∧ D.Realized T a ∧
      D.Number T 0 u ∧ D.Number T 1 v ∧
      D.rows.pos.holds T ⟪a,u,u⟫ ∧ ¬D.rows.neg.holds T ⟪a,u,u⟫ ∧
      D.rows.neg.holds T ⟪a,u,v⟫ ∧ ¬D.rows.pos.holds T ⟪a,u,v⟫ := by
  have ar : ℒₒᵣ-relation[V] (fun m n => m = n) := by
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  obtain ⟨D,T,a,eq,_,_,full,nums⟩ := in_model model Eq ar (5+1) 1 le_rfl
  obtain ⟨u,hu⟩ := nums 0 zero_le
  obtain ⟨v,hv⟩ := nums 1 le_rfl
  have yes := D.evaluate full hu hu
  have no := D.evaluate full hu hv
  rw [eq] at yes no
  have ne : (0 : V) ≠ 1 := ne_of_lt _root_.zero_lt_one
  exact ⟨D,T,a,u,v,eq,full,hu,hv,yes.1.mpr rfl,fun h => yes.2.mp h rfl,
    no.2.mpr ne,fun h => ne (no.1.mp h)⟩

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
