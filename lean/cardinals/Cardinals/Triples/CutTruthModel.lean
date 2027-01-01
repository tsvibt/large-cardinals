module

public import Cardinals.Triples.CutTruthResult

/-!
# End-to-end selected truth from full-domain triples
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

/-- All clauses use the same chosen tokens. The two tags of an
occurrence are fixed before any assignment of names is given. -/
structure Selected (B : Book M) (g : M) (R : M → M → M → Prop) (ar : ℒₒᵣ-relation₃ R)
    (f : Form M) (d : ℕ) : Prop where
  guard : B.row g = ⟨Test.declares,1⟩
  opened : (B.schedule g).Open (Book.start g)
  covers : Form.Covers R ar B f d
  defined : ℒₒᵣ-predicate (B.Chosen g (Book.start g))
  named : ℒₒᵣ-predicate (B.interpret g (Book.start g) R).named
  rel : ℒₒᵣ-relation₃ (B.interpret g (Book.start g) R).rel
  inhabited : (B.interpret g (Book.start g) R).named 0
  common : ∀ k h l, ∃ w S a, Space h l w S ∧ ∀ p < k,
    B.Chosen g (Book.start g) p → readRow B.row w S a p
  truth : ∀ q k, Form.Part f d q k → B.Correct g (Book.start g) R ar q k
  fresh : ∀ q k, Form.Part f d (.ex q) k → ∀ e,
    (Form.ex q).truth (B.interpret g (Book.start g) R) e →
      ∀ b, ∃ z, b < z ∧ (B.interpret g (Book.start g) R).named z ∧
        q.truth (B.interpret g (Book.start g) R) ⟪z,e⟫

theorem selected_in_model (model : M↓[ℒₒᵣ] ⊧ F) (R : M → M → M → Prop)
    (ar : ℒₒᵣ-relation₃ R) (f : Form M) (d : ℕ) (wf : f.scopedAt d) :
    ∃ B g, Selected B g R ar f d := by
  obtain ⟨C,make⟩ := Form.catalog R ar f d
  let D := Book.single (Test.declares (M := M)) 1
  let B := D.join C
  obtain ⟨g,guard⟩ := D.from_left C (Book.has_single Test.declares 1)
  let s := Book.start g
  let J := B.schedule g
  have hs : J.Open s := B.initial_open g guard model
  have cover := make B (D.right C)
  refine ⟨B,g,guard,hs,cover,J.selected_def s,B.names_ar g s R,B.relation_ar g s R ar,
    J.initial (s := s) (p := den g 0) (by simp [s,Book.start]),?_,?_,?_⟩
  · intro k h l
    obtain ⟨v,roomV,read⟩ := J.common_below hs k h l
    obtain ⟨w,S,a,rfl⟩ := unpack v
    exact ⟨w,S,a,(room_at _ _ _ _ _).mp roomV,
      fun p hp sel => (B.holds_at _ _ _ _).mp (read p hp sel)⟩
  · intro q k sub
    exact B.correct g s R ar hs guard q k (sub.scoped wf)
      (fun _ _ rel => cover _ _ (sub.trans rel))
  intro q k sub e yes b
  have good := sub.scoped wf
  have all : Form.Covers R ar B (.ex q) k := fun _ _ rel => cover _ _ (sub.trans rel)
  have child : Form.Covers R ar B q (k+1) := fun _ _ rel => all _ _ (.ex rel)
  have atEx := (B.truth_iff g s R ar hs guard _ _ good all e).mpr yes
  rw [Form.test] at atEx
  obtain ⟨j,big,decl,hit⟩ := (B.some_iff g s hs guard (child _ _ (.self _ _)).1 b).mp atEx
  exact ⟨j,big,decl,(B.truth_iff g s R ar hs guard q (k+1) good child _).mp hit⟩

end Cardinals.Triples.Selection.CutTruth
end
