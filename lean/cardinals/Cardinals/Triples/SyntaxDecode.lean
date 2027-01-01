module

public import Cardinals.Triples.SyntaxLayout

/-!
# Decoding the eight tags of Foundation's internal syntax

The scalar code has a final successor. Tags 0 and 1 share the same
pair of literal tables, and 2 and 3 use the full and empty tables.
The remaining tags can only expand into actual matrix instructions.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs

variable {b p z n : V}

theorem Rows.rel (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 0) :
    LeafBlock b p (z+1) n (atomAt b n (π₂ z) 0) (atomAt b n (π₂ z) 1) := by
  constructor
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.nrel (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 1) :
    LeafBlock b p (z+1) n (atomAt b n (π₂ z) 1) (atomAt b n (π₂ z) 0) := by
  constructor
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.truth (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 2) :
    LeafBlock b p (z+1) n (allBits b z n (trial b)) 0 := by
  constructor
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.falsehood (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 3) :
    LeafBlock b p (z+1) n 0 (allBits b z n (trial b)) := by
  constructor
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,literalAt,literalPos,literalNeg,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.conjunction (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 4) :
    ConjBlock b p (z+1) n (π₁ (π₂ z)) (π₂ (π₂ z)) 11 12 := by
  constructor
  · have h := rows.get hz hn fit1
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit2
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit3
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit4
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit5
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit6
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit7
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit8
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit9
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.disjunction (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 5) :
    ConjBlock b p (z+1) n (π₁ (π₂ z)) (π₂ (π₂ z)) 12 11 := by
  constructor
  · have h := rows.get hz hn fit1
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit2
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit3
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit4
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit5
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit6
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit7
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit8
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit9
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,binaryAt,binaryAt5,binaryAt9,yesAt,noAt,leftCode,rightCode,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.universal (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 6) :
    BindBlock b p (z+1) n (π₂ z) 12 11 := by
  constructor
  · have h := rows.get hz hn fit1
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit2
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit3
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit4
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit5
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit6
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit7
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit8
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit9
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit10
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h

theorem Rows.existential (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    (tag : π₁ z = 7) :
    BindBlock b p (z+1) n (π₂ z) 11 12 := by
  constructor
  · have h := rows.get hz hn fit1
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit2
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit3
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit4
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit5
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit6
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit7
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit8
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit9
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit10
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit11
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h
  · have h := rows.get hz hn fit12
    norm_num [instruction,kindAt,binderAt,binderAt5,binderAt9,yesBody,noBody,widthAt,here,choose,mux,tag] at h
    exact h

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
