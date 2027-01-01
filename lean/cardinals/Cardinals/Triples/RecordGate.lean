module

public import Cardinals.Triples.RecordFixed

/-!
# Passing all nonlogical tests of the label enumeration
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

theorem coherent (fields : M.Fields) (ok : M.src.ok x p) (rep : M.Represents x p a) :
    LabelsPA.Coherent w x a := by
  have now := M.here rep
  refine ⟨by rw [M.addr now]; exact fields.address _ _ ok,?_⟩
  intro f y l
  have dst := M.there rep l
  constructor
  · rw [M.addr dst,M.addr now]
    exact fields.boundary_move _ _ ok _ _ l
  intro same i r s u v tag _ hit m n hm hn vis key endpoint
  exact (M.response dst tag _).mpr (fields.transport _ _ ok _ _ l same i r s u v tag
    ((M.tagged now tag _).mp hit) m n hm hn vis key endpoint)

theorem upward (fields : M.Fields) (ok : M.src.ok x p) (e : M.Shows x p a) :
    Upward w ((pool t k B H hb d h).prior w x a) x a := by
  constructor
  · rw [M.addr e,(M.split e).1]
    exact M.boundary_le fields ok
  intro i r s u v tag _ hit b c hb' hc ub vc
  exact (M.tagged e tag _).mpr (fields.increase _ _ ok i r s u v tag
    ((M.tagged e tag _).mp hit) b c (((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hb').1
    (((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hc).1 ub vc)

theorem old (fields : M.Fields) (ok : M.src.ok x p) (rep : M.Represents x p a) :
    Old w ((pool t k B H hb d h).prior w x a) x a := by
  intro _ f y live high fix i r s u v tag hu hv low hit
  have e := M.here rep
  have five : (2 : V) ≤ 5 := (Syntax.lt2.trans (Syntax.lt3.trans Syntax.lt4)).le
  rw [M.unchanged_field e five,M.origin_eq fields ok] at fix
  have dst := M.there rep (live_unit t hb (M.legal ok).1 live)
  exact (M.response dst tag _).mpr (fields.old _ _ ok _ _ live high fix i r s u v tag
    (((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hu).1
    (((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hv).1
    (mt (M.outside e _).mpr low) ((M.response (M.there rep live) tag _).mp hit))

theorem sole (e : M.Shows x p a) {i j : V} (big : 2 ≤ i)
    (orig : Sole (M.template x p) i j) : Sole a i j := by
  have eq (v : V) := M.unchanged e (i := ⟪i,v⟫) (by rw [pi₁_pair]; exact big)
  simpa only [Sole,eq] using orig

theorem shape (fields : M.Fields) (ok : M.src.ok x p) (rep : M.Represents x p a) :
    Cell.Shape t k x a := by
  have e := M.here rep
  have sp := (M.spine e).trans (M.prefix_eq fields ok)
  unfold Cell.Shape
  rw [sp,(M.split e).1,M.addr e]
  refine ⟨M.sole e ?_ (fields.prefixField _ _ ok),fields.prefixColumn _ _ ok,
    M.sole e (Syntax.lt2.trans (Syntax.lt3.trans Syntax.lt4)).le (fields.origin _ _ ok),
    fields.last _ _ ok,M.bound_le fields ok,?_⟩
  · rw [show (6 : V) = 2+4 by norm_num]
    exact le_self_add
  intro f y live i ik
  let X : Labels (carrier w) := ⟨x,(M.legal ok).1⟩
  let Y : Labels (carrier w) := ⟨y,live.2.1⟩
  rw [M.spine (M.there rep live),M.prefix_eq fields (M.laws.image ok live)]
  obtain ⟨j,rfl,le,vis⟩ := action (hb := hb) (X := X) (Y := Y) live
  change level w (zget (code w j.length j.code) (point t (M.head.spine p) i))
    (point t (M.head.spine (M.dom.push j X Y p)) i)
  rw [eval_action j (point t (M.head.spine p) i)]
  exact (t.rep.tied _ _).mpr (M.head.move (x := X) (y := Y) (a := p) ok j le vis i ik)

theorem positive (fields : M.Fields) (ok : M.src.ok x p) (e : M.Shows x p a) :
    π₁ a ≠ base w ∧ leq w (base w) (π₁ a) ∧ ¬leq w (π₁ a) (base w) := by
  rw [(M.split e).1]
  have strict := fields.strict _ _ ok
  have mem : base w ∈ carrier w := hb ▸ (point t B H).property
  exact ⟨fun eq => strict (by rw [eq]; exact (t.2.1 _ mem).2.2),
    (t.2.2.1 _ mem _ (M.legal ok).2).2.resolve_right strict,strict⟩

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
