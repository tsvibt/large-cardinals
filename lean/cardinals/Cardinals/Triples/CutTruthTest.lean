module

public import Cardinals.Triples.CutTruthRoom

/-!
# Rank tests uniform in the entire table and column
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

/-- The values of an old arithmetic environment do not change under
an action. Availability of a new value is tested at its binding site. -/
def inert (t : Good w) : Slots t (root t) where
  valid _ _ := True
  send _ _ _ _ a := a
  defined := by definability
  send_defined := by infer_instance
  closed _ _ _ _ _ _ _ := trivial
  identity _ _ _ _ _ _ := rfl
  compose _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ _ _ _ := rfl

structure Test (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  rank : M
  eval : M → M → M → Prop
  ar : ℒₒᵣ-relation₃ eval
  image : ∀ {w S U x : M} (t : Good w), Column t rank S → Column t rank U →
    ∀ f : Action t (root t), f.Sends rank S U → eval w S x → eval w U x
  grow : ∀ {w S U x : M} (t : Good w), Column t rank S → Column t rank U →
    Raised t rank S U → eval w S x → eval w U x

namespace Test

def view (P : Test M) (t : Good w) : RankTest (inert t) P.rank where
  holds := P.eval w
  defined := by
    have := P.ar
    apply DefinableRel₃.comp (P := P.eval) <;> infer_instance
  image c d _ f s h := P.image t c d f s h
  grow c d _ r h := P.grow t c d r h

theorem pass (P : Test M) (t : Good w) (av : Active t S)
    (step : Edge t (π₁ w) S U) (high : P.rank ≤ π₁ w)
    (hit : P.eval w S x) : P.eval w U x :=
  (P.view t).pass (a := x) step high av.start trivial hit

def literal (R : M → Prop) (d : ℒₒᵣ-predicate R) : Test M where
  rank := 0
  eval _ _ x := R x
  ar := by apply DefinablePred.comp (P := R); infer_instance
  image _ _ _ _ _ h := h
  grow _ _ _ _ h := h

theorem carry (t : Good w) (le : t.table.le (point t S 0) (point t U 0))
    (p : here w S x) : here w U x :=
  (here_iff t).mpr (Present.mono (y := point t S 0) (y' := point t U 0)
    ((here_iff t).mp p) le)

def declares : Test M where
  rank := 0
  eval w S x := here w S (π₁ x)
  ar := by
    have := here_def (M := M)
    apply DefinableRel₃.comp (P := here)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  image t _ _ f s p := carry t (t.table.le_trans (f.grows _) (s 0 zero_le).1) p
  grow t _ _ r p := carry t (r.mono zero_le) p

def both (P Q : Test M) : Test M where
  rank := P.rank+Q.rank
  eval w S x := P.eval w S x ∧ Q.eval w S x
  ar := Definable.and P.ar Q.ar
  image t c d f s h :=
    ⟨P.image t (c.truncate le_self_add) (d.truncate le_self_add) f (s.mono le_self_add) h.1,
     Q.image t (c.truncate le_add_self) (d.truncate le_add_self) f (s.mono le_add_self) h.2⟩
  grow := by
    intro w S U x t c d r h
    exact ⟨((P.view t).raise le_self_add).grow (a := x) c d trivial r h.1,
      ((Q.view t).raise le_add_self).grow (a := x) c d trivial r h.2⟩

/-- Local existence quantifies only over the cut at the current column. -/
def someValue (P : Test M) : Test M where
  rank := P.rank
  eval w S x := ∃ z, here w S z ∧ P.eval w S ⟪z,x⟫
  ar := by
    have := P.ar
    have := here_def (M := M)
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := here) <;> infer_instance
    apply DefinableRel₃.comp (P := P.eval)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  image := by
    rintro w S U x t c d f s ⟨z,h,p⟩
    exact ⟨z,carry t (t.table.le_trans (f.grows _) (s 0 zero_le).1) h,P.image t c d f s p⟩
  grow := by
    rintro w S U x t c d r ⟨z,h,p⟩
    exact ⟨z,carry t (r.mono zero_le) h,P.grow t c d r p⟩

end Test

end Cardinals.Triples.Selection.CutTruth
end
