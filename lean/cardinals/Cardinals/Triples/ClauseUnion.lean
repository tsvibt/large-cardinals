module

public import Cardinals.Triples.ClauseBounds

/-!
# Union by separation inside a transitive set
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

variable {P : V → Prop}

def unionBody : V := qqAnd (edgeAt 1 0) (qqRel 2 1 ?[qqBvar 0,qqFvar 0])
def unionCode : V := qqExs unionBody

theorem union_form : IsSemiformula ℒₛₑₜ (1+1 : V) unionBody := by
  simp [unionBody,edgeAt,binary_rel (V := V) (r := 1) (.inr rfl)]

theorem Compositional.union_iff (sat : Compositional N P) (bd : unionCode+1 ≤ N) (j x : V) :
    P ⟪unionCode,1,prepend j (prepend x 0)⟫ ↔ ∃ t, interp P 1 j t ∧ interp P 1 t x := by
  have b : unionBody+(1+1) ≤ N := bindBudget bd (by simp [unionCode])
  refine (sat.quantifiers.exs _ _ _ bd union_form).trans (exists_congr fun t => ?_)
  have h1 := lt_add_one (1 : V)
  have h0 := _root_.zero_lt_one.trans h1
  have rel := binary_rel (V := V) (r := 1) (.inr rfl)
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) (1+1) ?[qqBvar 0,qqFvar 0] := by simp
  have atom := sat.atoms.rel _ _ _ _ (prepend t (prepend j (prepend x 0))) rel vec
    (subBudget b (by simp [unionBody]))
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,free_position,zero_add,
    tl_addr,hd_addr] at atom
  have eqx : zget (prepend t (prepend j (prepend x 0))) (1+1) = x := by
    rw [tl_addr,addr1]
  have h := sat.booleans.conj _ _ _ (prepend t (prepend j (prepend x 0))) b
    (edge_form h1 h0) (IsSemiformula.rel.mpr ⟨rel,vec⟩)
  rw [sat.edge h1 h0 (subBudget b (by simp [unionBody])),addr1,hd_addr] at h
  exact h.trans (and_congr Iff.rfl (by simpa only [tl_addr,addr1,eqx] using atom))

def Unions (P : V → Prop) :=
  ∀ x l, ∃ y ≥ l, ∀ j, interp P 1 j y ↔ ∃ t, interp P 1 j t ∧ interp P 1 t x

theorem unions_of_separation (sat : Compositional N P) (sep : Separation k P)
    (env : Enclosures P) (small : unionCode ≤ k) (bd : unionCode+1 ≤ N) : Unions P := by
  intro x l
  obtain ⟨z,_,xz,_,tr⟩ := env x x 0
  have sf : IsSemiformula ℒₛₑₜ (1 : V) unionCode := by
    simpa [unionCode] using (union_form (V := V))
  obtain ⟨y,high,hy⟩ := sep unionCode small sf z (prepend x 0) l
  refine ⟨y,high,fun j => ?_⟩
  rw [hy,sat.union_iff bd]
  refine and_iff_right_of_imp ?_
  rintro ⟨t,jt,tx⟩
  exact tr t j jt (tr x t tx xz)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
