module

public import Cardinals.Triples.TuplePredecessor
public import Cardinals.Triples.OnePairLink

/-!
# Header actions before any record is admitted

The source view supplies the top and the unflagged observations.
The slot system uses only the domain and the action on headers.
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

def headers (t : Valid false (graph w) (unit w) (carrier w)) (B H : V)
    (hb : (point t B H).val = base w) (P : Source V) (laws : P.Laws w) :
    Slots t (point t B H) where
  valid := P.ok
  send n u _ _ p := P.move (code w n u) p
  defined := P.ok_def
  send_defined := by
    have := P.move_def
    apply DefinableFunction₂.comp (F := P.move)
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    infer_instance
  closed f _ _ _ good le vis := laws.image good (live_of hb f le vis)
  identity x y _ good tie vis :=
    laws.still good (live_of hb (.unit t (point t B H)) (x := x) (y := y)
      (by simpa using tie.1) vis) ((t.rep.le _ _).mpr tie.2)
  compose f g c _ _ _ _ eq good le vy high vz :=
    laws.compose good (live_of hb f le vy) (live_of hb g high vz)
      ((action_iff (t := t) hb).mpr ⟨c,rfl⟩) (composite_of f g c eq)
  fixed f _ _ _ good fix le vis := laws.fixed good (live_of hb f le vis) (fixes_of f fix)

structure Layout (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) where
  src : Source V
  laws : src.Laws w
  head : Header (headers t B H hb src laws) k
  room : 1+1+1+1+1 ≤ k
  high : k+1 ≤ h

namespace Layout
variable (M : Layout t k B H hb d h)

abbrev dom := headers t B H hb M.src M.laws

def template (x p : V) : V := ⟪π₁ (M.src.view x p),π₂ (M.src.view x p),0⟫

end Layout

structure Plan (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) extends Layout t k B H hb d h where
  guard : RankTest ((headers t B H hb src laws).prod (Cell.pairs t k B H hb d h)) (1+1)
  pos : RankTest ((headers t B H hb src laws).prod (Cell.pairs t k B H hb d h)) (1+1)
  neg : RankTest ((headers t B H hb src laws).prod (Cell.pairs t k B H hb d h)) (1+1)

namespace Plan
variable (M : Plan t k B H hb d h)

abbrev dom := M.toLayout.dom

abbrev template := M.toLayout.template

theorem top : π₁ (M.template x p) = π₁ (M.src.view x p) := by
  rw [template,Layout.template,pi₁_pair]

theorem obs : data (M.template x p) = π₂ (M.src.view x p) := by
  rw [data,template,Layout.template,pi₂_pair,pi₁_pair]

include M in
theorem short : 1+1 ≤ k := (lt_add_one _).le.trans
  ((lt_add_one _).le.trans ((lt_add_one _).le.trans M.room))

include M in
theorem mid : 1+1+1+1 ≤ k := (lt_add_one _).le.trans M.room

def first := M.head.bit (doubleRead M.guard M.pos M.neg) M.short
def second := M.head.bit (doubleReject M.guard M.pos M.neg).K M.mid

include hb in
theorem action {X Y : Labels (carrier w)} (l : Live w f X Y) :
    ∃ j : Action t (point t B H), f = code w j.length j.code ∧
      t.table.le (j.fn X) Y ∧ Y ≠ t.table.e := by
  obtain ⟨j,rfl⟩ := (action_iff (t := t) hb).mp l.1
  have le : leq w (zget (code w j.length j.code) X) Y := l.2.2.2
  rw [eval_action j X] at le
  exact ⟨j,rfl,(t.rep.le _ _).mp le,fun e => l.2.2.1 (congrArg Subtype.val e)⟩

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
