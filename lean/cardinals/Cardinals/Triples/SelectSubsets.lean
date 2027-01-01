module

public import Cardinals.Triples.SelectCopies
public import Cardinals.Triples.SelectImages

/-!
# The smaller region contains representatives of every ambient subset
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

variable {P : V → Prop} {t : V} {G : V → V → V → Prop}

open Profile

/-- All ambient subsets of x have representatives in a *single* old
row. Even if x has bad members, this still covers the good subsets. -/
theorem OldCollectors.quotient (env : OldCollectors P a) (w : World (interp P 1))
    (old : interp P 0 x a) :
    ∃ r, interp P 0 r a ∧ ∀ t, (∀ j, Member (interp P 1) j t → Member (interp P 1) j x) →
      Member (interp P 1) t r := by
  obtain ⟨r,hr,all⟩ := env.subsets old
  refine ⟨r,hr,fun t sub => ?_⟩
  obtain ⟨b,small,tb⟩ := w.pullback sub
  obtain ⟨z,hz,same⟩ := all b small
  exact ⟨z,hz,w.trans tb (w.twins same).symm⟩

theorem OldCollectors.represent (env : OldCollectors P a) (reg : Regions P s a d)
    (w : World (interp P 1)) (old : interp P 0 x a)
    (sub : ∀ i, Member (interp P 1) i t → Member (interp P 1) i x) :
    ∃ z, interp P 0 z a ∧ Related (interp P 1) t z := by
  obtain ⟨r,hr,all⟩ := env.quotient w old
  obtain ⟨z,hz,tz⟩ := all t sub
  exact ⟨z,reg.closed z r hz hr,tz⟩

/-- A power set computed in the ambient quotient has an old name.
The prospective subsets range over the full ambient model. -/
theorem OldCollectors.powerset (env : OldCollectors P a) (reg : Regions P s a d)
    (w : World (interp P 1)) (old : interp P 0 x a) (good : Profile.Good (interp P 1) x) :
    ∃ z, interp P 0 z a ∧ Profile.Good (interp P 1) z ∧
      ∀ t, Member (interp P 1) t z ↔ ∀ i, Member (interp P 1) i t → Member (interp P 1) i x := by
  obtain ⟨p,hp,mem⟩ := w.powerset good
  obtain ⟨r,hr,all⟩ := env.quotient w old
  obtain ⟨z,hz,pz⟩ := env.represent reg w hr (t := p) (fun i hi => all i ((mem i).mp hi))
  exact ⟨z,hz,w.respects hp pz,fun t => (w.congr (w.refl t) pz).symm.trans (mem t)⟩

theorem OldCollectors.separation (env : OldCollectors P a) (reg : Regions P s a d)
    (model : Matrix.Model N (interp P 1) G)
    (sf : IsSemiformula ℒₛₑₜ 1 c) (bd : c+1 ≤ N) (I : V)
    (old : interp P 0 x a) (good : Profile.Good (interp P 1) x) :
    ∃ z, interp P 0 z a ∧ Profile.Good (interp P 1) z ∧
      ∀ i, Member (interp P 1) i z ↔ Member (interp P 1) i x ∧ G c 1 (prepend i I) := by
  obtain ⟨t,ht,mem⟩ := model.separation c sf bd I x good
  have w := model.world
  obtain ⟨z,hz,tz⟩ := env.represent reg w old (t := t) (fun i hi => ((mem i).mp hi).1)
  exact ⟨z,hz,w.respects ht tz,fun i => (w.congr (w.refl i) tz).symm.trans (mem i)⟩

namespace Profile.Matrix

def OldImages (k : V) (P : V → Prop) (a : V) (G : V → V → V → Prop) :=
  ∀ t ≤ k, IsSemiformula ℒₛₑₜ 2 t → ∀ I, OldArgs P a I → IsFunction (interp P 1) G t I →
    ∀ X, interp P 0 X a → OldWitnesses P a G t I X →
      ∃ Y, interp P 0 Y a ∧ Profile.Good (interp P 1) Y ∧ ∀ y, Profile.Good (interp P 1) y →
        (Member (interp P 1) y Y ↔ Output (interp P 1) G t I X y)

theorem LocalImages.old (images : LocalImages k P a G) (env : OldCollectors P a)
    (reg : Regions P s a d) (model : Model N (interp P 1) G) (cost : ∀ t ≤ k, EnoughFor t N) :
    OldImages k P a G := by
  intro t ht sf I args fn X old total
  obtain ⟨⟨b,hb,cov⟩,Y,good,mem⟩ := images t ht sf I args fn X old total
  have w := model.world
  have sub (i) (hi : Member (interp P 1) i Y) : Member (interp P 1) i b := by
    obtain ⟨j,hj,ij⟩ := hi
    have gi := w.respects (w.down good hj) ij.symm
    exact model.contains_output sf (cost t ht).1 fn cov gi ((mem i gi).mp ⟨j,hj,ij⟩)
  obtain ⟨z,hz,Yz⟩ := env.represent reg w hb sub
  exact ⟨z,hz,w.respects good Yz,fun i gi => (w.congr (w.refl i) Yz).symm.trans (mem i gi)⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
