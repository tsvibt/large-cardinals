module

public import Cardinals.Triples.ClauseOrientation

/-!
# Conjunction is classical on a realized set of decisions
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

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L : Slots t (point t B H)} {ctx₀ : RankTest L h}
    {F G : Signs L r}

/-- With the three relevant signs decided, two compressions suffice.
A negative child prevents double rejection of the pair. If both children
are positive they force both rejections of the opposite children. -/
theorem pair_iff (base : Column t H B) (high : r+1+1 < h)
    (left : Safe ctx₀ F m) (right : Safe ctx₀ G m)
    (av : Available t H h B T) (path : Chain t h (m+1) T W)
    (valid : L.valid (point t T 0) q) (old : ctx₀.holds T q)
    (dl : ¬F.pos.holds T q → F.neg.holds T q)
    (dr : ¬G.pos.holds T q → G.neg.holds T q)
    (dp : ¬(F.conj G).pos.holds T q → (F.conj G).neg.holds T q) :
    (F.conj G).pos.holds T q ↔ F.pos.holds T q ∧ G.pos.holds T q := by
  have rh := (lt_add_one r).trans ((lt_add_one _).trans high)
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  have hv := L.extend_valid valid le path.target.start
  have col := path.target.truncate high.le
  let P := F.pos.both G.pos
  constructor
  · intro yes
    have two := P.K.K.pass path.edge high.le av.start valid yes
    have claim (X : RankTest L h) (no : Stops (ctx₀.both X) P m) (hit : X.holds T q) :
        False :=
      P.K.conflict col hv two (no.force base rh av path valid ⟨old,hit⟩)
    constructor
    · apply Classical.byContradiction
      intro bad
      exact claim (F.neg.raise rh.le)
        (fun _ _ _ av' path' ok kept both =>
          left.direct av' path' ok kept.1 ⟨both.1,kept.2⟩) (dl bad)
    apply Classical.byContradiction
    intro bad
    exact claim (G.neg.raise rh.le)
      (fun _ _ _ av' path' ok kept both =>
        right.direct av' path' ok kept.1 ⟨both.2,kept.2⟩) (dr bad)
  intro both
  apply Classical.byContradiction
  intro bad
  have joint := (Cross.pair left right base rh).advance av path valid old both
  let Q := F.neg.K.both G.neg.K
  exact Q.conflict col hv (Q.K.pass path.edge high.le av.start valid (dp bad)) joint

variable {A : Trial V} {F₀ : Page V} {P : V → Prop}

theorem exact_pair_at {Y₀ : Signs (par A D n) r}
    (fit : fitsAt N c n) (lo : Below s I) (read : Aligned D n I F₀.names q)
    (ok : readyAt A D F₀.col n q) (col : Column A.t A.h F₀.col)
    (low : r ≤ A.h) (out : PairAt (compile b) b c n (slot z) (slot (opposite z)) Y₀)
    (eq : ∀ x, Tokens.Legal N s x →
      (P x ↔ Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,0⟫) ∧
      (¬P x ↔ Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,1⟫)) :
    (Chosen P z c n I ↔ Y₀.pos.holds F₀.col q) ∧
    (¬Y₀.pos.holds F₀.col q → Y₀.neg.holds F₀.col q) := by
  have yes := (agreed_bit fit lo read z eq).trans (gives_bit out.1 col low ok.1)
  have no := (agreed_bit fit lo read (opposite z) eq).trans (gives_bit out.2 col low ok.1)
  exact ⟨yes,fun h => no.mp (not_chosen.mpr fun hit => h (yes.mp hit))⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
