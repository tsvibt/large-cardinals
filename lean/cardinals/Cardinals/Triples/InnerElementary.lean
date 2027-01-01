module

public import Cardinals.Elementary
public import Cardinals.Triples.InnerCompare

/-!
# The smaller region is elementary in the larger region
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

namespace Profile.Bottom.Interior

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable {P : V → Prop} {C : Templates V}
variable (K : Interior P s a d b)

def Wide := {u : K.system.world.Sets // ∃ i, interp P 0 i d ∧
  ∃ h : Good (interp P 1) i, K.system.world.obj i h = u}

instance wideStructure : SetStructure K.Wide where
  mem u v := v.val ∈ u.val

def widePresentation : Matrix.Presentation (interp P 1) (Inside P d) K.Wide where
  obj x hx := ⟨K.system.world.obj x hx.2,x,hx.1,hx.2,rfl⟩
  onto u := by
    obtain ⟨x,o,g,e⟩ := u.property
    exact ⟨x,⟨o,g⟩,Subtype.ext e⟩
  obj_eq := ⟨fun e => K.system.world.obj_eq.mp (congrArg Subtype.val e),
    fun h => Subtype.ext (K.system.world.obj_eq.mpr h)⟩
  obj_mem := Iff.rfl

def into (u : K.Sets) : K.Wide :=
  ⟨u.val,by
    obtain ⟨x,o,g,e⟩ := u.property
    exact ⟨x,K.region.nested _ o,g,e⟩⟩

instance wideInhabited : Nonempty K.Wide := ⟨K.into K.zero⟩

theorem wide_transitive {u : K.Wide} {v : K.system.world.Sets} (h : v ∈ u.val) :
    ∃ z : K.Wide, z.val = v := by
  obtain ⟨x,o,g,e⟩ := u.property
  rw [← e] at h
  obtain ⟨i,gi,rfl⟩ := K.system.world.onto v
  obtain ⟨j,hj,ij⟩ := K.system.world.obj_mem.mp h
  exact ⟨⟨_,j,K.region.outer _ _ hj o,K.system.world.down g hj,
    K.system.world.obj_eq.mpr ij.symm⟩,rfl⟩

theorem into_transitive (u : K.Sets) (v : K.Wide) (h : v ∈ K.into u) :
    ∃ z, K.into z = v := ⟨⟨v.val,K.transitive u.property h⟩,rfl⟩

theorem into_subsets (u : K.Sets) (v : K.Wide) (h : v ⊆ K.into u) :
    ∃ z, K.into z = v := by
  have sub : v.val ⊆ u.val := by
    intro t ht
    obtain ⟨w,rfl⟩ := K.wide_transitive ht
    exact h w ht
  exact ⟨⟨v.val,K.subset u.property sub⟩,rfl⟩

theorem old_tuple {j : ℕ} (e : Fin j → K.Sets) :
    ∃ I, OldArgs P a I ∧ NamesFor K.presentation I e := by
  induction j with
  | zero =>
    refine ⟨0,?_,fun i => Fin.elim0 i⟩
    intro i
    rw [zget_far zero_le]
    exact K.region.numbers 0 zero_le
  | succ j ih =>
    obtain ⟨I,old,names⟩ := ih (Matrix.vecTail e)
    obtain ⟨x,hx,eq⟩ := K.presentation.onto (e 0)
    have more := names.push hx
    rw [eq,show (e 0 :> Matrix.vecTail e) = e from Matrix.cons_head_tail e] at more
    exact ⟨_,old.cons hx.1,more⟩

theorem elementary (tab : InnerTable C N T)
    (sat : Compositional B P) (big : T+(N+1) ≤ B) (agree : AgreesBelow B P a d)
    (room : ReopenRoom k N) (large : Large k) : Cardinals.Elementary K.into := by
  intro j φ e
  obtain ⟨I,old,names⟩ := K.old_tuple e
  have names' : NamesFor K.widePresentation I (K.into ∘ e) := by
    intro i
    obtain ⟨h,eq⟩ := names i
    refine ⟨⟨K.region.nested _ h.1,h.2⟩,?_⟩
    rw [Function.comp_apply,← eq]
    rfl
  have bd : (⌜φ⌝ : V)+j ≤ k := by
    rw [Sentence.quote_eq_encode,← Nat.cast_add]
    exact large _
  rw [← (tab.truth sat big a).read_standard φ names (bd.trans room.1),
    ← (tab.truth sat big d).read_standard φ names' (bd.trans room.1)]
  exact tab.compare sat big agree room (Language.IsSemisentence.quote φ) bd old

theorem wide_zf (el : Cardinals.Elementary K.into) (zf : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙) :
    K.Wide↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  apply models_theory_iff.mpr
  intro φ h
  have eq : (K.Sets↓[ℒₛₑₜ] ⊧ φ) ↔ (K.Wide↓[ℒₛₑₜ] ⊧ φ) := by
    simpa [Matrix.empty_eq] using el φ ![]
  exact eq.mp (models_theory_iff.mp zf _ h)

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
