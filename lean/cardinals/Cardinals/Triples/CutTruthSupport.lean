module

public import Cardinals.Triples.CutTruthCompress

/-!
# Selection decides the real rejection and agrees with common support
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
variable (B : Book M) (g s : M) {P : Test M} {d : ℕ}

def seen (P : Test M) (d : ℕ) (e : M) :=
  (B.schedule g).Supports s (fun v =>
    P.eval (π₁ v) (π₁ (π₂ v)) (values d (π₂ (π₂ v)) e))

def Paired (P : Test M) (d : ℕ) := B.Has P d ∧ B.Has P.reject d

theorem of_selected (row : B.row i = ⟨P,d⟩) (h : B.Chosen g s ⟪i,e⟫) :
    B.seen g s P d e := by
  apply Plan.supports_of_token h
  intro v hv
  change readRow B.row (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v)) ⟪i,e⟫ at hv
  simp only [readRow,pi₁_pair,pi₂_pair,row] at hv
  exact hv

theorem incompatible (hs : (B.schedule g).Open s)
    (yes : B.seen g s P d e) (no : B.seen g s P.reject d e) : False := by
  have high : (B.schedule g).Supports s (fun v => room (P.rank+1) 0 v) :=
    ⟨∅,by simp,P.rank+1,0,fun _ r _ => r⟩
  obtain ⟨v,cap,hit,bad⟩ := (high.and (Plan.Supports.and yes no)).realize hs
  obtain ⟨hi,t,av,_⟩ := space_iff.mp cap
  exact (P.view t).conflict (a := values d (π₂ (π₂ v)) e)
    (av.edge.target.truncate hi) trivial ((P.rejects_iff t).mp bad) hit

theorem selected_iff (hs : (B.schedule g).Open s)
    (row : B.row i = ⟨P,d⟩) (other : B.Has P.reject d) :
    B.Chosen g s ⟪i,e⟫ ↔ B.seen g s P d e := by
  refine ⟨B.of_selected g s row,?_⟩
  intro seen
  obtain ⟨j,opp⟩ := other
  rcases B.decide g hs (p := ⟪i,e⟫) (q := ⟪j,e⟫)
      (fun _ op => B.alternative g row opp op) with yes | no
  · exact yes
  exact (B.incompatible g s hs seen (B.of_selected g s opp no)).elim

theorem negative_iff (hs : (B.schedule g).Open s)
    (pairing : B.Paired P d) :
    B.seen g s P.reject d e ↔ ¬B.seen g s P d e := by
  refine ⟨fun no hit => B.incompatible g s hs hit no,?_⟩
  intro miss
  obtain ⟨⟨i,row⟩,j,opp⟩ := pairing
  rcases B.decide g hs (p := ⟪i,e⟫) (q := ⟪j,e⟫)
      (fun _ op => B.alternative g row opp op) with yes | no
  · exact (miss (B.of_selected g s row yes)).elim
  exact B.of_selected g s opp no

theorem conjuncts (P Q : Test M) (d : ℕ) (e : M) :
    B.seen g s (P.both Q) d e ↔ B.seen g s P d e ∧ B.seen g s Q d e := by
  unfold seen
  exact ⟨fun h => ⟨h.imp (fun _ a => a.1),h.imp (fun _ a => a.2)⟩,
    fun h => h.1.and h.2⟩

end Book

end Cardinals.Triples.Selection.CutTruth
end
