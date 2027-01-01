module

public import Cardinals.Triples.PowerQuotient

/-!
# From Full-Domain Triples to the basic set axioms except Infinity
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


open FFL.FirstOrder.SetTheory

namespace Profile

/-- The original basic theory with just its Infinity sentence removed. -/
def WithoutInfinity : SetTheory :=
  {φ | φ ∈ 𝗕𝗦𝗧 ∧ φ ≠ “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧
    (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”}

theorem World.basic {α : Type*} {E : α → α → Prop} (w : World E) :
    w.Sets↓[ℒₛₑₜ] ⊧* WithoutInfinity := by
  constructor
  rintro φ ⟨ax,ne⟩
  cases ax with
  | equality σ hs =>
    have he : w.Sets↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
    simpa using models_theory_iff.mp he _ hs
  | empty_set => simpa [SetTheory.IsEmpty] using w.emptySet
  | extensionality => simpa using w.extensionality
  | pairing => simpa using w.pairing
  | union => simpa using w.unions
  | power_set => simpa using w.powerSet
  | infinity => exact (ne rfl).elim
  | foundation => simpa [isNonempty_def] using w.foundation

variable {R : V → V → Prop} {M : V} {P : V → Prop}

theorem of_fragment (frag : PowerFragment R N s M P) (basis : Basis (interp P 1)) :
    World (interp P 1) := by
  refine ⟨basis,⟨0,frag.empty⟩,?_,?_,?_⟩
  · intro x y
    obtain ⟨b,_,hx,hy,reg⟩ := frag.enclosures x y 0
    exact ⟨b,fun i j hi hj => reg i j hj hi,hx,hy⟩
  · intro x
    obtain ⟨y,_,hy⟩ := frag.unions x 0
    exact ⟨y,hy⟩
  intro b
  obtain ⟨p,_,hp⟩ := frag.power b 0
  exact ⟨p,hp.sound,hp.covers⟩

theorem restrict_fragment (frag : PowerFragment R k s M P) (h : N ≤ k) :
    PowerFragment R N s M P :=
  ⟨⟨(add_le_add h le_rfl).trans frag.large,frag.truth,frag.numerals,frag.empty,
    fun u hu => frag.separation u (hu.trans h),frag.enclosures,frag.unions⟩,frag.power⟩

theorem quotient_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s : V) :
    ∃ M, ∃ P : V → Prop, PowerFragment R N s M P ∧
      ∃ w : World (interp P 1), w.Sets↓[ℒₛₑₜ] ⊧* WithoutInfinity := by
  obtain ⟨k,basis⟩ := basis_available (V := V)
  obtain ⟨M,P,frag⟩ := power_in_model model R ar (N+k) s
  have w := of_fragment frag (basis (N+k) M P le_add_self
    ((lt_add_one _).le.trans frag.large) frag.truth frag.separation)
  exact ⟨M,P,restrict_fragment frag le_self_add,w,w.basic⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
