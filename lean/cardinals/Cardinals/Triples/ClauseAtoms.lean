module

public import Cardinals.Triples.ClauseLiterals

/-!
# Two arithmetic binary relations interpret all the atomic requests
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
    {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}
variable {A : Trial V} {F₀ : Page V} {P : V → Prop}

def probe (r : V) := qqRel 2 r ?[qqBvar 0,qqBvar 1]
def probesFit (N : V) := ∀ r : V, (ℒₛₑₜ).IsRel (2 : V) r → probe r + 2 ≤ N
def withProbes (N : V) := N + ((probe 0 + 2) + (probe 1 + 2))

theorem probes_fit (N : V) : probesFit (withProbes N) := by
  intro r hr
  rcases (Selection.Names.rels hr).2 with rfl | rfl
  · exact le_self_add.trans le_add_self
  exact le_add_self.trans le_add_self

def interp (P : V → Prop) (r x y : V) :=
  P ⟪probe r,2,prepend x (prepend y 0)⟫

theorem interp_def (dp : ℒₒᵣ-predicate P) : ℒₒᵣ-relation₃ (interp P) := by
  have : ℒₒᵣ-function₃[V] qqRel := FFL.FirstOrder.Defined.to_definable ⟨qqRel_defined.df⟩
  unfold interp probe
  apply DefinablePred.comp (P := P)
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₃.comp (F := qqRel) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := prepend)
  · infer_instance
  apply DefinableFunction₂.comp (F := prepend) <;> infer_instance

theorem Seen.read_pair (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (hr : (ℒₛₑₜ).IsRel (2 : V) r) (hx : x < s) (hy : y < s) :
    interp P r x y ↔ rawAtom A F₀ r x y := by
  have zero : Below s 0 := fun i => (get_le 0 i).trans_lt (zero_le.trans_lt hx)
  have lo := (zero.cons hy).cons hx
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) 2 ?[qqBvar 0,qqBvar 1] := by simp
  have law := seen.atom run lo hr vec (room r hr)
  rw [nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero] at law
  have one (j I : V) : zget (prepend j I) 1 = zget I 0 := by simpa using tl_addr j I 0
  simp only [addrVal,bound_position,hd_addr,one] at law
  exact law

structure Atoms (N : V) (P : V → Prop) : Prop where
  rel : ∀ k r n v I, (ℒₛₑₜ).IsRel k r → IsSemitermVec ℒₛₑₜ k n v → qqRel k r v+n ≤ N →
    (P ⟪qqRel k r v,n,I⟫ ↔ interp P r (addrVal n I v.[0]) (addrVal n I v.[1]))
  nrel : ∀ k r n v I, (ℒₛₑₜ).IsRel k r → IsSemitermVec ℒₛₑₜ k n v → qqNRel k r v+n ≤ N →
    (P ⟪qqNRel k r v,n,I⟫ ↔ ¬interp P r (addrVal n I v.[0]) (addrVal n I v.[1]))

theorem Realized.common_atoms (real : Realized R ar N D C P) (room : probesFit N)
    (I : V) (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v) :
    (qqRel k r v+n ≤ N →
      (P ⟪qqRel k r v,n,I⟫ ↔ interp P r (addrVal n I v.[0]) (addrVal n I v.[1]))) ∧
    (qqNRel k r v+n ≤ N →
      (P ⟪qqNRel k r v,n,I⟫ ↔ ¬interp P r (addrVal n I v.[0]) (addrVal n I v.[1]))) := by
  have lo : Below (a+(I+1)) I := fun i =>
    ((get_le I i).trans_lt (lt_add_one I)).trans_le le_add_self
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real (I+1) 0 0
  have rel : (ℒₛₑₜ).IsRel (2 : V) r := (Selection.Names.rels hr).1 ▸ hr
  have view : Seen P N (a+(I+1)) D b F₀ := eq
  have pairLaw := view.read_pair run room rel (lo (position n v.[0])) (lo (position n v.[1]))
  constructor
  · exact fun bound => (view.atom run lo hr hv bound).trans pairLaw.symm
  intro bound
  have dual := (view.negAtom run lo hr hv bound).trans pairLaw.symm
  exact not_not.symm.trans (not_congr dual)

theorem Realized.atoms (real : Realized R ar N D C P) (room : probesFit N) : Atoms N P :=
  ⟨fun _ _ _ _ I hr hv => (real.common_atoms room I hr hv).1,
   fun _ _ _ _ I hr hv => (real.common_atoms room I hr hv).2⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
