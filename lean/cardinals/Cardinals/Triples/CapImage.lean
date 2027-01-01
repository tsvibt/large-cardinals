module

public import Cardinals.Triples.CapMove

/-!
# Moving both anchors and their connecting action under simultaneous images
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
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

variable {g f₀ : Word A}

theorem image_pair (L : Layout A S O U T W l p f₀)
    (go : Named.Move A T X g) (sent : g.Sends A.h T X) :
    Paired A X
      (A.L.push g (point A.t T 0) (point A.t X 0) (A.L.extend (point A.t O 0) (point A.t T 0) p))
      (A.L.push g (point A.t T 0) (point A.t X 0) (A.L.push f₀ (point A.t O 0) (point A.t T 0) p)) := by
  have live := sent.live go.dst.edge.target
  obtain ⟨S',s⟩ := L.first.source.exists_image g.allowed.1
  obtain ⟨O',o⟩ := L.first.target.exists_image g.allowed.1
  obtain ⟨U',u⟩ := L.other.source.exists_image g.allowed.1
  obtain ⟨T',t⟩ := L.start.target.exists_image g.allowed.1
  have ties (i : V) (hi : i ≤ A.h) : A.t.table.tie (point A.t T' i) (point A.t X i) := by
    rw [t i hi]
    exact sent i hi
  have first := L.first.image g.allowed.1 s o
    (A.t.table.ne_of_lt (g.map.strict (L.start.sep le_rfl le_rfl) live))
  have start := (L.start.image g.allowed.1 o t live).change_target go.dst.edge.target ties
  have other := (L.other.image g.allowed.1 u t live).change_target go.dst.edge.target ties
  have toS := g.sends_of_image s
  have toO := g.sends_of_image o
  have toU := g.sends_of_image u
  have av := L.av.image L.base g.allowed.1 g.fixed s (toS.live first.source)
  obtain ⟨i,fix,law⟩ := lift_word g f₀ L.av.start L.fixed
  have sends : i.Sends A.h O' U' := by
    intro k hk
    have e := i.map.tie (A.t.table.tie_symm (toO k hk))
    rw [law] at e
    exact A.t.table.tie_trans e (A.t.table.tie_trans (g.map.tie (L.sends k hk)) (toU k hk))
  let z := A.L.push g (point A.t O 0) (point A.t O' 0) p
  have le := (toO 0 zero_le).1
  have vz := first.target.start
  have vx := go.dst.edge.target.start
  have valid := A.L.push_valid g L.valid le vz
  have h₁ : A.L.push g (point A.t T 0) (point A.t X 0)
      (A.L.extend (point A.t O 0) (point A.t T 0) p) =
      A.L.extend (point A.t O' 0) (point A.t X 0) z := by
    rw [A.L.push_extend g L.valid (A.t.table.le_of_lt (L.start.sep zero_le zero_le))
      L.start.target.start go.le vx,A.L.extend_push g L.valid le vz
      (A.t.table.le_of_lt (start.sep zero_le zero_le)) vx]
  have h₂ : A.L.push g (point A.t T 0) (point A.t X 0)
      (A.L.push f₀ (point A.t O 0) (point A.t T 0) p) =
      A.L.push i (point A.t O' 0) (point A.t X 0) z := by
    obtain ⟨c,hc⟩ := f₀.compose g
    have hi : c.fn = i.fn ∘ g.fn := funext fun x => by rw [hc];exact (law x).symm
    have ft := A.t.table.le_trans (L.sends 0 zero_le).1
      (A.t.table.le_of_lt (L.other.sep zero_le zero_le))
    have ix := A.t.table.le_trans (sends 0 zero_le).1
      (A.t.table.le_of_lt (other.sep zero_le zero_le))
    exact (A.L.compose f₀ g c _ _ _ _ hc L.valid ft L.start.target.start go.le vx).trans
      (A.L.compose g i c _ _ _ _ hi L.valid le vz ix vx).symm
  have sm := next_mark A L.small go toS
  have lg := next_mark A L.large go toO
  rw [h₁] at sm
  rw [h₂] at lg
  exact ⟨S',O',U',z,i,⟨L.base,av,first,start,other,fix.mono (toS 0 zero_le).2,
    sends,valid,sm,lg,.nil go.dst.edge.target⟩,h₁,h₂⟩

theorem transport (pair : Paired A T a d) (go : Named.Move A T X g) :
    Paired A X (A.L.push g (point A.t T 0) (point A.t X 0) a)
      (A.L.push g (point A.t T 0) (point A.t X 0) d) := by
  obtain ⟨_,_,_,_,_,L,rfl,rfl⟩ := pair
  rcases go.how with ⟨edge,rfl⟩ | sent
  · exact along A L edge
  exact image_pair A L go sent

def pairedNames (m : V) (hi : i < s) (hj : j < s) : Named.Condition V m s where
  holds M _ _ F₀ := Paired M F₀.col (zget F₀.names i) (zget F₀.names j)
  carry go pair := by
    rw [go.names i hi,go.names j hj]
    exact transport _ pair go.move

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
