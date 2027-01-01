module

public import Cardinals.Triples.TupleAtoms

/-!
# Construction of all primitive inputs on a bounded label domain

The input consists of a unary qualification and two binary signed
relations, with their two local filter checks. All numeric fields
and all products are produced inside the model.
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
variable {p B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}
open Signs

variable {E : RankTest L r} {le : r ≤ h} {T : V}
    {F G : Signs (L.prod L) (1+1)}

theorem assemble (small : r ≤ 1+1+1+1+1+1) (size : Enough D N) (start : Column t H B)
    (hb : (point t B H).val = base (world p))
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (fr : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n)) (extra : Frame L d) :
    Syntax.Primitives N (fields E (answers F G) D h T d)
      (fun n => scope E le (width D n)) := by
  refine ⟨start,hb,?_,?_,?_,?_⟩
  · intro n hn
    rw [field_domain]
    exact fr n hn
  · intro n hn
    rw [field_context]
    exact present (every_def E) (allTest (E.raise le) (width D n)) (fr n hn)
      (fun _ _ => Iff.rfl)
  · intro n hn k R v hr hv fit
    obtain ⟨Y,ok,y,z⟩ := decode_atom size f g hr hv fit
    refine ⟨Y,ok,?_,?_⟩
    · rw [field_atom]
      exact uniform (answers_def F G) Y.pos (fr n hn) y
    rw [field_atom]
    exact uniform (answers_def F G) Y.neg (fr n hn) z
  intro n hn
  refine ⟨L,r,fresh (domain L (width D n)) E,le,small,?_,?_,?_⟩
  · rw [width_next]
    exact scope_next E le _
  · rw [field_extra]
    exact extra
  rw [field_guard]
  have fp := fr (n+1) (lt_iff_succ_le.mp hn)
  rw [width_next,domain_next] at fp
  exact uniform (guardTest_def E) (fresh (domain L (width D n)) E) fp (fun _ _ => Iff.rfl)

theorem primitives (N : V) (small : r ≤ 1+1+1+1+1+1) (start : Column t H B) (hb : (point t B H).val = base (world p))
    (bd : Bounded L) (f : Safe (twoQualified E le) F (0+1))
    (g : Safe (twoQualified E le) G (0+1)) :
    ∃ D, Enough D N ∧ ∃ provider : V → V, (ℒₒᵣ-function₁[V] provider) ∧
      provider ⟪5,0⟫ = world p ∧
      Syntax.Primitives N provider (fun n => scope E le (width D n)) := by
  obtain ⟨D,size⟩ := enough N
  obtain ⟨d,one⟩ := bd.frame hb
  obtain ⟨T,fr⟩ := frames bd hb (width D N)
  refine ⟨D,size,fields E (answers F G) D h T d,fields_def E (answers_def F G) _ _ _ _,
    field_world E _ _ _ _ _,assemble small size start hb f g ?_ one⟩
  intro n hn
  apply fr
  unfold width
  rw [add_comm (D+1),add_comm (D+1)]
  exact add_le_add_left hn _

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
