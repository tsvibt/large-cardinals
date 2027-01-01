module

public import Cardinals.Triples.CutTruthFormula

/-!
# Compile one book for a formula, every subformula and their rejections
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
variable (B C : Book M)

def Includes := ∀ P d, C.Has P d → B.Has P d

theorem includes_self : B.Includes B := fun _ _ h => h

theorem Includes.trans {B C D : Book M} (a : B.Includes C) (b : C.Includes D) :
    B.Includes D := fun _ _ h => a _ _ (b _ _ h)

theorem left : (B.join C).Includes B := fun _ _ => B.from_left C
theorem right : (B.join C).Includes C := fun _ _ => B.from_right C

def signs (P : Test M) (d : ℕ) := (single P d).join (single P.reject d)

theorem signed {P : Test M} {d : ℕ} (more : B.Includes (signs P d)) :
    B.Paired P d :=
  ⟨more _ _ ((single P d).from_left _ (has_single P d)),
    more _ _ ((single P d).from_right _ (has_single P.reject d))⟩

end Book

namespace Form

variable (R : M → M → M → Prop) (ar : ℒₒᵣ-relation₃ R)

/-- Depth is part of an occurrence. In particular a child under a
quantifier is compiled at one more slot. -/
inductive Part : Form M → ℕ → Form M → ℕ → Prop where
  | self (f d) : Part f d f d
  | neg {f d q k} : Part f d q k → Part (.neg f) d q k
  | left {f g d q k} : Part f d q k → Part (.conj f g) d q k
  | right {f g d q k} : Part g d q k → Part (.conj f g) d q k
  | ex {f d q k} : Part f (d+1) q k → Part (.ex f) d q k

variable {f q' u' : Form M} {d k' m : ℕ}

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Part.trans (a : Part f d q' k') (b : Part q' k' u' m) : Part f d u' m := by
  induction a with
  | self => exact b
  | neg _ ih => exact .neg (ih b)
  | left _ ih => exact .left (ih b)
  | right _ ih => exact .right (ih b)
  | ex _ ih => exact .ex (ih b)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Part.scoped (a : Part f d q' k') (h : f.scopedAt d) : q'.scopedAt k' := by
  induction a with
  | self => exact h
  | neg _ ih => exact ih h
  | left _ ih => exact ih h.1
  | right _ ih => exact ih h.2
  | ex _ ih => exact ih h

def Covers (B : Book M) (f : Form M) (d : ℕ) :=
  ∀ q k, Part f d q k → B.Paired (q.test R ar) k

theorem catalog (f : Form M) (d : ℕ) :
    ∃ C : Book M, ∀ B, B.Includes C → Covers R ar B f d := by
  induction f generalizing d with
  | atom r i j =>
    refine ⟨Book.signs ((Form.atom r i j).test R ar) d,?_⟩
    intro B more q k sub
    cases sub
    exact B.signed more
  | neg f ih =>
    obtain ⟨C,built⟩ := ih d
    let N := Book.signs (f.neg.test R ar) d
    refine ⟨N.join C,?_⟩
    intro B more q k sub
    cases sub with
    | self => exact B.signed (more.trans (N.left C))
    | neg p => exact built B (more.trans (N.right C)) _ _ p
  | conj f g ih jh =>
    obtain ⟨C,first⟩ := ih d
    obtain ⟨D,second⟩ := jh d
    let N := Book.signs ((f.conj g).test R ar) d
    refine ⟨N.join (C.join D),?_⟩
    intro B more q k sub
    have rest := more.trans (N.right (C.join D))
    cases sub with
    | self => exact B.signed (more.trans (N.left _))
    | left p => exact first B (rest.trans (C.left D)) _ _ p
    | right p => exact second B (rest.trans (C.right D)) _ _ p
  | ex f ih =>
    obtain ⟨C,built⟩ := ih (d+1)
    let N := Book.signs (f.ex.test R ar) d
    refine ⟨N.join C,?_⟩
    intro B more q k sub
    cases sub with
    | self => exact B.signed (more.trans (N.left C))
    | ex p => exact built B (more.trans (N.right C)) _ _ p

end Form

end Cardinals.Triples.Selection.CutTruth
end
