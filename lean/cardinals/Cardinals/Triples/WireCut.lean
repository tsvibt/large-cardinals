module

public import Cardinals.Triples.WireBST

/-!
# A raw separation instance coding the numerical relation on ordered pairs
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

namespace Wire
open Profile

def Duo (E : V → V → Prop) (z x y : V) :=
  ∀ i, Profile.Good E i → (Member E i z ↔ Related E i x ∨ Related E i y)

def Ordered (E : V → V → Prop) (z x y : V) :=
  ∃ u v, Profile.Good E u ∧ Profile.Good E v ∧ Duo E u x x ∧ Duo E v x y ∧ Duo E z u v

def selected (P : V → Prop) (a z : V) :=
  ∃ y x, interp P 0 x y ∧
    (interp P 1 x a ∧ interp P 1 y a ∧ Ordered (interp P 1) z x y)

theorem pair_written :
    Written (fun (E : V → V → Prop) (ρ : V → V) =>
      E (ρ 0) (ρ 3) ∧ E (ρ 1) (ρ 3) ∧ Ordered E (ρ 2) (ρ 0) (ρ 1)) := by
  unfold Ordered Duo
  repeat' first
    | apply Written.good | apply Written.mem | apply Written.related | apply Written.edge
    | apply Written.conj | apply Written.disj | apply Written.both
    | apply Written.arrow | apply Written.univ | apply Written.someVar

def RecordsAtom (P : V → Prop) := ∀ a, Cuts (interp P 1) (selected P a)

theorem cut_available : ∃ k : V, ∀ N M (P : V → Prop), k ≤ N → N ≤ M →
    Compositional M P → Separation N P → RecordsAtom P := by
  obtain ⟨c,k,sf,_,p⟩ := pair_written (V := V) (1+1+1) id
  let b := qqAnd (probe 0) c
  let q := qqExs b
  have hv : IsSemitermVec ℒₛₑₜ (2 : V) (1+1+1) ?[qqBvar 0,qqBvar 1] := by simp
  have hr : IsSemiformula ℒₛₑₜ (1+1+1 : V) (probe 0) :=
    IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),hv⟩
  have hb : IsSemiformula ℒₛₑₜ (1+1+1 : V) b := IsSemiformula.and.mpr ⟨hr,sf⟩
  have hq : IsSemiformula ℒₛₑₜ (1+1 : V) q := by simpa [q] using hb
  refine ⟨qqExs q+1+k,?_⟩
  intro N M P h nm sat sep a r
  have bound : qqExs q+1 ≤ M := le_self_add.trans (h.trans nm)
  have qb : q+(1+1) ≤ M := bindBudget bound (by simp)
  have bb : b+(1+1+1) ≤ M := bindBudget qb (by simp [q])
  have pb : probe 0+(1+1+1) ≤ M := subBudget bb (by simp [b])
  obtain ⟨j,_,cut⟩ := sep (qqExs q) (le_self_add.trans (le_self_add.trans h))
    (by simpa using hq) r (prepend a 0) 0
  refine ⟨j,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
  rw [sat.quantifiers.exs _ _ _ bound hq]
  refine exists_congr fun y => ?_
  rw [sat.quantifiers.exs _ _ _ qb hb]
  refine exists_congr fun x => ?_
  refine (sat.booleans.conj _ _ _ _ bb hr sf).trans (and_congr ?_ ?_)
  · simpa only [probe,nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,addr1]
      using sat.atoms.rel _ _ _ _ (prepend x (prepend y (prepend i (prepend a 0))))
        (binary_rel (.inl rfl)) hv pb
  have third : zget (prepend x (prepend y (prepend i (prepend a 0)))) 3 = a := by
    rw [show (3 : V) = 2+1 by norm_num,tl_addr,addr2]
  simpa only [id_eq,hd_addr,addr1,addr2,third] using p M P (le_add_self.trans (h.trans nm))
    sat (prepend x (prepend y (prepend i (prepend a 0))))

end Wire

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
