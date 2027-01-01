module

public import Cardinals.Triples.TupleTrial
public import Cardinals.Triples.LabelLow

/-!
# The bottom subdomain of the actual enumerated labels

Keep the original action on label indices. The numerical value is
the stored field 5. Its invariance under transport follows from the
admission test for the bottom cell.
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
open Signs
namespace Numeric
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    {x a n h S : V}

def baseSlots : Slots t (point t B H) where
  valid x a := (Ground.pool t H B d).valid w x a ∧ π₁ a = base w
  send := ((Ground.pool t H B d).system t hb).send
  defined := by
    have := (Ground.pool t H B d).valid_def
    apply Definable.and
    · apply DefinableRel₃.comp (P := (Ground.pool t H B d).valid) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  send_defined := ((Ground.pool t H B d).system t hb).send_defined
  closed f x y a ha xy vy := by
    have p : Ground.CodeAt t H B d x (LabelsPA.fieldAt a 5) a := ⟨ha.1,ha.2,rfl⟩
    have q := Ground.push_number t hb H B d f p xy vy
    exact ⟨q.1,q.2.1⟩
  identity x y a ha xy vy :=
    ((Ground.pool t H B d).system t hb).identity x y a ha.1 xy vy
  compose f g c x y z a eq ha xy vy yz vz :=
    ((Ground.pool t H B d).system t hb).compose f g c x y z a eq ha.1 xy vy yz vz
  fixed f x y a ha fix xy vy :=
    ((Ground.pool t H B d).system t hb).fixed f x y a ha.1 fix xy vy

theorem bounded_base : Bounded (baseSlots t B H hb d) := by
  obtain ⟨R,hR⟩ := bounded_labels (Ground.pool t H B d) t hb
  exact ⟨R,fun x a ha => hR x a ha.1⟩

theorem as_code (ha : (baseSlots t B H hb d).valid x a) :
    Ground.CodeAt t H B d x (LabelsPA.fieldAt a 5) a := ⟨ha.1,ha.2,rfl⟩

theorem domain_iff (hx : x ∈ carrier w) : Present t H B x n ↔
    ∃! a, (baseSlots t B H hb d).valid x a ∧ LabelsPA.fieldAt a 5 = n := by
  rw [Ground.exact_domain t hb H B d hx]
  simp only [baseSlots,Ground.CodeAt,and_assoc]

theorem value_push (f : Action t (point t B H)) (X Y : Labels (carrier w))
    (ha : (baseSlots t B H hb d).valid X a) (xy : t.table.le (f.fn X) Y) (vy : Y ≠ t.table.e) :
    LabelsPA.fieldAt ((baseSlots t B H hb d).push f X Y a) 5 = LabelsPA.fieldAt a 5 :=
  (Ground.push_number t hb H B d f (as_code t B H hb d ha) xy vy).2.2

def embed : Projection (baseSlots t B H hb d) ((Ground.pool t H B d).system t hb) where
  fn a := a
  defined := by infer_instance
  valid _ _ ha := ha.1
  push _ _ _ _ _ _ _ := rfl

def guard : RankTest (baseSlots t B H hb d) (1+1) :=
  ((embed t B H hb d).pull (Ground.low t hb H B d)).raise (lt_add_one _).le

theorem guard_holds (ha : (baseSlots t B H hb d).valid (point t S 0) a) :
    (guard t B H hb d).holds S a :=
  Ground.qualified t hb H B d (as_code t B H hb d ha)

end Numeric

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
