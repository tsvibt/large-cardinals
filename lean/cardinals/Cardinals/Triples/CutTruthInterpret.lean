module

public import Cardinals.Triples.CutTruthCatalog

/-!
# Classical evaluation on the named domain agrees with support
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

namespace Book
variable (B : Book M) (g s : M)

def interpret (R : M → M → M → Prop) : Interpretation M where
  named j := B.Chosen g s (den g j)
  rel r i j := (B.schedule g).Supports s (fun v =>
    R r (zget (π₂ (π₂ v)) i) (zget (π₂ (π₂ v)) j))

theorem existence (hs : (B.schedule g).Open s)
    (guard : B.row g = ⟨Test.declares,1⟩)
    {P : Test M} {d : ℕ} (child : B.Has P (d+1)) :
    B.seen g s P.someValue d e ↔
      ∃ j, B.Chosen g s (den g j) ∧ B.seen g s P (d+1) ⟪j,e⟫ := by
  constructor
  · intro hit
    obtain ⟨j,_,decl,body⟩ := (B.some_iff g s hs guard child 0).mp hit
    exact ⟨j,decl,body⟩
  rintro ⟨j,decl,body⟩
  have named := B.of_selected g s (e := ⟪j,0⟫) guard decl
  unfold seen at named body ⊢
  refine (named.and body).imp ?_
  intro v hv
  simp only [values_cons,Test.declares,pi₁_pair] at hv
  exact ⟨_,hv.1,hv.2⟩

variable (R : M → M → M → Prop) (ar : ℒₒᵣ-relation₃ R)

theorem truth_iff (hs : (B.schedule g).Open s) (guard : B.row g = ⟨Test.declares,1⟩)
    (f : Form M) (d : ℕ) (good : f.scopedAt d) (all : Form.Covers R ar B f d) (e : M) :
    B.seen g s (f.test R ar) d e ↔ f.truth (B.interpret g s R) e := by
  induction f generalizing d e with
  | atom r i j =>
    obtain ⟨hi,hj⟩ := good
    change (B.schedule g).Supports s (fun v =>
      R r (getVar i (values d (π₂ (π₂ v)) e)) (getVar j (values d (π₂ (π₂ v)) e))) ↔
      (B.schedule g).Supports s (fun v => R r
        (zget (π₂ (π₂ v)) (getVar i e)) (zget (π₂ (π₂ v)) (getVar j e)))
    simp only [get_values hi,get_values hj]
  | neg f ih =>
    have sub : Form.Covers R ar B f d := fun _ _ a => all _ _ (.neg a)
    rw [Form.truth,Form.test,B.negative_iff g s hs (sub f d (.self _ _)),ih d good sub e]
  | conj f q ih jh =>
    have lft : Form.Covers R ar B f d := fun _ _ a => all _ _ (.left a)
    have rgt : Form.Covers R ar B q d := fun _ _ a => all _ _ (.right a)
    rw [Form.truth,Form.test,B.conjuncts,ih d good.1 lft e,jh d good.2 rgt e]
  | ex f ih =>
    have sub : Form.Covers R ar B f (d+1) := fun _ _ a => all _ _ (.ex a)
    rw [Form.truth,Form.test,B.existence g s hs guard (sub f _ (.self _ _)).1]
    exact exists_congr fun j => and_congr_right fun _ => ih _ good sub ⟪j,e⟫

end Book

end Cardinals.Triples.Selection.CutTruth
end
