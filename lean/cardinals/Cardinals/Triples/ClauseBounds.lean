module

public import Cardinals.Triples.ClauseUniversal

/-!
# Transitive upper bounds on arbitrary pairs of addresses
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
    {P : V → Prop}
def Enclosures (P : V → Prop) := ∀ x y l, ∃ z ≥ l, HoldsBoth P x y z

theorem Active.forces_enclosure (act : Active R ar N D C v) (root : Rooted C)
    (room : probesFit N) (hx : x < a) (hy : y < a)
    (bd : encloseCode+2 ≤ N) (top : qqVerum+(0+1+1) ≤ N) :
    Tokens.sat N a v ⟪⟪encloseCode,2,prepend x (prepend y 0)⟫,0⟫ := by
  have pos := zero_le.trans_lt hx
  have allowed : allowedCode N qqVerum 0 := ⟨top,by simp⟩
  obtain ⟨_,w,_,same,next⟩ := act.extend allowed (trivialArgs pos)
  obtain ⟨P,real,sat,agree⟩ := next.complete_model (zero_le.trans_lt (lt_add_one a)) room
  have row := real.universal pos (fun M d b F₀ seen => root M d b F₀ seen.1) room sat top
  have part : HoldsBoth P x y a :=
    ⟨(row x 0).1 hx,(row y 0).1 hy,fun t j => (row j t).2⟩
  have holds := (sat.enclose_iff bd x y).mpr ⟨a,part⟩
  have fit : fitsAt N encloseCode 2 := ⟨bd,by simpa [encloseCode] using (enclose_form (V := V))⟩
  have lo := ((zero_below pos).cons hy).cons hx
  have ok := fit.legal lo
  have ok' := fit.legal (lo.enlarge (lt_add_one a).le)
  exact (same _ ok).1.mpr ((same_sat ok ok' w 0).mpr ((agree _ ok').mp holds))

theorem Realized.enclosures (real : Realized R ar N D C P)
    (tc : Test R ar N D C) (root : Rooted C) (size : Enough D N)
    (room : probesFit N) (sat : Compositional N P)
    (bd : encloseCode+2 ≤ N) (top : qqVerum+(0+1+1) ≤ N) : Enclosures P := by
  intro x y l
  let i := x+1+(y+1)
  have hx : x < a+i := (lt_add_one x).trans_le (le_self_add.trans le_add_self)
  have hy : y < a+i := (lt_add_one y).trans_le (le_add_self.trans le_add_self)
  obtain ⟨v,act,agree⟩ := real.active tc size i
  have hit := act.forces_enclosure root room hx hy bd top
  have fit : fitsAt N encloseCode 2 := ⟨bd,by simpa [encloseCode] using (enclose_form (V := V))⟩
  have lo := ((zero_below (zero_le.trans_lt hx)).cons hy).cons hx
  have yes := (agree _ (fit.legal lo)).mpr hit
  have op : Quant 0 encloseCode (encloseBody : V) := .inl ⟨rfl,rfl⟩
  obtain ⟨z,large,ok⟩ := sat.cofinal _ _ _ _ _ op fit enclose_form (iff_of_true yes rfl) l
  exact ⟨z,large,(sat.enclose_body (bindBudget bd op.lt) _ _ _).mp (ok.mpr rfl)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
