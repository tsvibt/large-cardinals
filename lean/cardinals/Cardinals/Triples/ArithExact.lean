module

public import Cardinals.Triples.ArithFields

/-!
# Each stored sign agrees with its arithmetic rank test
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
namespace Trial
variable (D : Trial V)

theorem exact_at (ok : Active D.t (coord D.t S 0) p) (hz : D.K.valid (point D.t S 0) z)
    (col : Column D.t (1+1) S) :
    (D.plan.pos.holds S ⟪p,z⟫ ↔ D.truth z) ∧
    (D.plan.neg.holds S ⟪p,z⟫ ↔ ¬D.truth z) := by
  have eq := (D.ready.meaning.literal S p z col ok hz).2
  have law (i : V) (tag : i = 2 ∨ i = 3) :
      Answer D.w (D.plan.template (coord D.t S 0) p) i (Plan.query (t := D.t) S z) ↔
        D.side i z := by
    rw [Plan.query,pair_unpair]
    exact D.answer ok tag (point D.t S 1).property (point D.t S (1+1)).property hz
  refine ⟨eq.1.trans ((law 2 (.inl rfl)).trans ?_),eq.2.trans ((law 3 (.inr rfl)).trans ?_)⟩ <;>
    norm_num [side]

theorem reads (ok : Active D.t (coord D.t S 0) p) (hz : D.K.valid (point D.t S 0) z)
    (col : Column D.t (1+1) S) :
    (D.rows.pos.holds S ⟪D.index (coord D.t S 0) p,z⟫ ↔ D.signs.pos.holds S z) ∧
    (D.rows.neg.holds S ⟪D.index (coord D.t S 0) p,z⟫ ↔ D.signs.neg.holds S z) := by
  have eq := (D.plan.read_index D.ready ok col hz).1
  have ar := D.exact_at ok hz col
  exact ⟨eq.1.trans ar.1,eq.2.trans ar.2⟩

theorem no_pair (ok : Active D.t (coord D.t S 0) p) (col : Column D.t (1+1) S) :
    ¬(doubleRead D.plan.guard D.plan.pos D.plan.neg).holds S p := by
  rintro ⟨z,hz,_,pos,neg⟩
  have law := D.exact_at ok hz col
  exact law.2.mp neg (law.1.mp pos)

theorem no_denials (ok : Active D.t (coord D.t S 0) p) (col : Column D.t (1+1+1) S) :
    ¬(doubleReject D.plan.guard D.plan.pos D.plan.neg).holds S p := by
  rintro ⟨z,hz,_,pos,neg⟩
  have good := (D.plan.dom.prod_valid D.K _ p z).mpr ⟨ok,hz⟩
  have law := D.exact_at ok hz (col.truncate (lt_add_one _).le)
  have no := mt law.1.mpr (D.plan.pos.conflict col good pos)
  exact D.plan.neg.conflict col good neg (law.2.mpr no)


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
