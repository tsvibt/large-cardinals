module

public import Cardinals.Triples.TupleSpine

/-!
# Position witnesses for qualification on coded labels

Transfer a witness along simultaneous images of the stored prefix
and the query, allowing an increase at the query endpoint.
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

variable (k : V) {S U A D : V} {b : Labels (carrier w)}

theorem transfer (p : Position t A S k (k+1)) (f : Action t b)
    (prefixes : f.Sends k A D) (earlier : f.Sends k S U)
    (last : t.table.le (f.fn (point t S (k+1))) (point t U (k+1))) :
    Position t D U k (k+1) := by
  obtain ⟨n,v,wit,fix,eq,cap⟩ := p
  obtain ⟨z,r,fr,comm⟩ := Cardinals.Triples.Code.Internal.transport t f.allowed.1 wit fix
  refine ⟨n,z,r,fr.mono (prefixes 0 zero_le).2,?_,?_⟩
  · intro i ik
    apply t.table.tie_trans ((act_end t r).tie (t.table.tie_symm (prefixes i ik)))
    change t.table.tie (act t r (act t f.allowed.1 (point t A i))) (point t U i)
    rw [comm]
    exact t.table.tie_trans (f.map.tie (eq i ik)) (earlier i ik)
  apply t.table.le_trans ((act_end t r).le (earlier k le_rfl).2)
  change t.table.le (act t r (act t f.allowed.1 (point t S k))) (point t U (k+1))
  rw [comm]
  exact t.table.le_trans (f.map.le cap) last

def Eligible (S a : V) :=
  π₁ a = base w ∨ Position t (spine a) S k (k+1)

theorem eligible_def : ℒₒᵣ-relation (Eligible t k) := by
  unfold Eligible
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply DefinableRel₄.comp (P := Position t)
  · apply DefinableFunction₁.comp (F := spine); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance

theorem congruent {x a c : V} (p : Better x a c) :
    Eligible t k S a ↔ Eligible t k S c := by
  unfold Eligible
  rw [p.1,same p]

variable (B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    {x a : V} (h : V)

def full (S a : V) := (Ground.low t hb H B d).holds S a ∧ Eligible t k S a

theorem full_def : ℒₒᵣ-relation (full t k B H hb d) :=
  by
    unfold full
    apply Definable.and
    · exact (Ground.low t hb H B d).defined
    exact eligible_def t k

def policy :=
  Row.screen t B H hb (shaped t k d) h (full t k B H hb d) (full_def t k B H hb d)

theorem shape_of (ha : (Ground.pool t H B (policy t k B H hb d h)).valid w x a)
    (pos : π₁ a ≠ base w) : Shape t k x a := by
  let P := Ground.pool t H B (policy t k B H hb d h)
  have test : (Ground.policy t H B (policy t k B H hb d h)).test w (P.prior w x a) x a :=
    (P.fields t ha).2.2.2.2.2
  exact ((test.2 pos).2).2.1

theorem move (ha : (Row.labels t B H hb (policy t k B H hb d h)).valid (point t S 0) a)
    (f : Action t (point t B H)) (send : f.Sends k S U)
    (vy : point t U 0 ≠ t.table.e)
    (last : t.table.le (f.fn (point t S (k+1))) (point t U (k+1)))
    (v : Eligible t k S a) :
    Eligible t k U ((Row.labels t B H hb (policy t k B H hb d h)).push f (point t S 0) (point t U 0) a) := by
  have xy := (send 0 zero_le).1
  by_cases lo : π₁ a = base w
  · have num : Ground.CodeAt t H B (policy t k B H hb d h) (point t S 0) (LabelsPA.fieldAt a 5) a :=
      ⟨ha,lo,rfl⟩
    exact .inl (Ground.push_number t hb H B (policy t k B H hb d h) f num xy vy).2.1
  have sh := shape_of t k B H hb d h ha lo
  exact .inr (transfer t k (v.resolve_left lo) f (Shape.push t k hb sh f xy vy) send last)

def eligibility : RankTest (Row.labels t B H hb (policy t k B H hb d h)) (k+1) where
  holds := Eligible t k
  defined := eligible_def t k
  image _ dst ha f send v :=
    move t k B H hb d h ha f (send.mono (lt_add_one _).le) dst.start (send _ le_rfl).1 v
  grow := by
    intro S U a _ dst ha rise v
    refine move t k B H hb d h (U := U) ha (Action.unit t (point t B H)) ?_ dst.start ?_ v
    · intro j hj
      rw [Action.unit_apply]
      exact rise.earlier _ (hj.trans_lt (lt_add_one k))
    rw [Action.unit_apply]
    exact rise.last

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end