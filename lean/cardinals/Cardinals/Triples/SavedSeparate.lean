module

public import Cardinals.Triples.SavedUniform

/-!
# Equality separates all the saved records in one trial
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

namespace Common
open Signs
variable (D : Trial V)

def Diagonal (n T W k i : V) :=
  D.L.valid (point D.t W 0) i ∧ D.E.holds W i ∧
    ∀ x ≤ n, ∀ u, D.Number T x u →
      (D.rows.pos.holds W ⟪i,send D T W u,send D T W u⟫ ↔ k = x) ∧
      (D.rows.neg.holds W ⟪i,send D T W u,send D T W u⟫ ↔ k ≠ x)

theorem diagonal (trace : Realizes D Eq n T W) (small : k ≤ n) :
    ∃ i, Diagonal D n T W k i := by
  obtain ⟨_,i,_,_,ok,full,read⟩ := trace.2.2.2 k small
  refine ⟨send D T W i,ok,full,?_⟩
  intro x hx u hu
  have result := read x hx x hx u u hu hu
  have eq : (∃ b, k = b ∧ x = b ∧ x = b) ↔ k = x :=
    ⟨fun ⟨_,l,rgt,_⟩ => l.trans rgt.symm,fun e => ⟨x,e,rfl,rfl⟩⟩
  exact ⟨result.1.trans eq,result.2.trans (not_congr eq)⟩

/-- The function choosing representatives is external. Its injectivity is
witnessed by actual queries on the same transported numerical inputs. -/
theorem separate (model : V↓[ℒₒᵣ] ⊧ F) (n : V) :
    ∃ (D : Trial V) (T W : V) (row : {x : V // x ≤ n} → V),
      Realizes D Eq n T W ∧ Function.Injective row ∧
        ∀ k : {x : V // x ≤ n}, Diagonal D n T W k.val (row k) := by
  have ar : ℒₒᵣ-relation[V] (fun m n => m = n) := by
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  obtain ⟨D,T,W,_,_,_,trace⟩ := uniform model Eq ar (5+1) n le_rfl
  have ex (k : {x : V // x ≤ n}) := diagonal D trace k.property
  let row := fun k => Classical.choose (ex k)
  have holds (k : {x : V // x ≤ n}) : Diagonal D n T W k.val (row k) :=
    Classical.choose_spec (ex k)
  refine ⟨D,T,W,row,trace,?_,holds⟩
  intro k l eq
  obtain ⟨u,hu,_⟩ := trace.2.2.1 l.val l.property
  have hit := ((holds l).2.2 l.val l.property u hu).1.mpr rfl
  rw [← eq] at hit
  exact Subtype.ext (((holds k).2.2 l.val l.property u hu).1.mp hit)

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
