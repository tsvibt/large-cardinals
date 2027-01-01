module

public import Cardinals.Triples.ReplBudget

/-!
# Reducing every internal Replacement axiom to boundedness of functional images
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

namespace Profile.Matrix

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

/-- This only asks for an enclosing raw row, for actual parameters and
total functions, on literal members of the input. -/
def BoundedImages (m : V) (E : V → V → Prop) (S : V → V → V → Prop) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → t+2 ≤ m →
    ∀ I, Admits E I → IsFunction E S t I → ∀ X, Good E X → ∃ b, Covers E S t I X b

theorem Model.cover_iff (A : Model N E S) (cut : Cuts E (Good E))
    (sf : IsSemiformula ℒₛₑₜ 2 t) (h : EnoughFor t N) (I : V) :
    S (replCode t) 0 I ↔
      (IsFunction E S t I → ∀ X, Good E X → ∃ b, Covers E S t I X b) := by
  obtain ⟨a,f,d,u,r,b⟩ := h
  rw [A.truth.replacement_iff sf a f d u r]
  constructor
  · exact fun g fn X hx => A.image_covers sf a fn hx (g fn X hx)
  intro g fn X hx
  obtain ⟨_,cov⟩ := g fn X hx
  exact A.filter_image sf a b fn cut cov

theorem Model.repl_valid (A : Model N E S) (cut : Cuts E (Good E))
    (images : BoundedImages m E S) (mn : m ≤ N) (bp : p ≤ m)
    (h : fitsReplacement p t) (hr : EnoughFor t m) :
    ∀ I, Admits E I → S p 0 I := by
  obtain ⟨sf,cl⟩ := h
  have hN := hr.weaken mn
  apply A.truth.close_good A.arithmetic cl (by rw [add_zero]; exact bp.trans mn) hN.2.2.2.2.1
  exact fun I ok => (A.cover_iff cut sf hN I).mpr (images t sf hr.1 I ok)

def ValidThrough (k : V) (E : V → V → Prop) (S : V → V → V → Prop) (T : SetTheory) [T.Presentation 𝚺 1] :=
  ∀ p ≤ k, p ∈ T.axiomClass → ∀ I, Admits E I → S p 0 I

theorem zf_budgets (k : V) : ∃ m ≥ k+1,
    ∀ N ≥ m, ∀ (E : V → V → Prop) (S : V → V → V → Prop), Model N E S →
    Cuts E (Good E) → BoundedImages m E S → ValidThrough k E S 𝗭𝗙 := by
  obtain ⟨u,hu,sep⟩ := budgets k
  obtain ⟨v,_,rep⟩ := replacement_budgets k
  have km : k+1 ≤ u+v := hu.trans le_self_add
  refine ⟨u+v,km,?_⟩
  intro N mn E S A cut images p hp ax I ok
  have pm := hp.trans ((lt_add_one _).le.trans km)
  rcases (Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).mp ax with z|repl
  · rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp z with basic|sp
    · obtain ⟨σ,mem,rfl⟩ := (Reflection.finite_iff _ basic_finite _).mp basic
      exact (A.truth.sentence A.world σ (pm.trans mn) I).mpr
        (models_theory_iff.mp A.basic σ mem)
    obtain ⟨t,⟨sf,cl⟩,a,b⟩ := sep p hp sp
    have un : u ≤ N := le_self_add.trans mn
    exact A.truth.close cl (by rw [add_zero]; exact pm.trans mn) (b.trans un)
      (A.body sf (a.trans un) (b.trans un)) I
  obtain ⟨t,h,r⟩ := rep _ hp repl
  exact A.repl_valid cut images mn pm h (r.weaken le_add_self) I ok

theorem Model.standard_zf (A : Model N E S) (big : Bottom.Large k) (kn : k ≤ N)
    (ax : ValidThrough k E S 𝗭𝗙) : A.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  apply models_theory_iff.mpr
  intro φ h
  have b : (⌜φ⌝ : V) ≤ k := by
    rw [Sentence.quote_eq_encode]
    exact big _
  exact (A.truth.sentence A.world φ (b.trans kn) 0).mp
    (ax _ b (Theory.quote_mem_axiomClass h) 0 A.admits_zero)

theorem Model.zf_proof (A : Model N E S) (r : Room D N)
    (ax : ValidThrough k E S 𝗭𝗙) (dk : D ≤ k)
    (hd : d ≤ D) (pr : Proof 𝗭𝗙 d p) : ∀ I, Admits E I → S p 0 I := by
  apply (A.evaluation r).proof_sound 𝗭𝗙 _ hd pr
  exact fun q hq _ a => ax q (hq.le.trans dk) a

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
