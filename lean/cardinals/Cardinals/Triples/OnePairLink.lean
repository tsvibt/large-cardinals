module

public import Cardinals.Triples.OnePairBackward
public import Cardinals.Triples.OnePairInstall

/-!
# From the one-pair rule to installation

Use the same table, height, and pair slots throughout. The left slots
of an atomic reading contain a header, while the left slots of the
underlying formula contain just its parameters. Only evaluations on
the decoded past are required, not correctness of the recording.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h m r a T W z : V} {t : Valid q g e s}
    {L K F : Slots t (point t B H)}
    {past : RankTest L h} {G R N : RankTest (L.prod K) (1+1)}
    {A D : RankTest (L.prod K) r}

/-- Local meaning of one signed field, on arbitrary available
histories. A and D test the two formula signs on a header. The
underlying tests P and Q take the original parameter tuple. -/
structure Rule (past : RankTest L h) (G R : RankTest (L.prod K) (1+1))
    (A D : RankTest (L.prod K) r) (F : Slots t (point t B H)) (m : V) where
  low : RankTest K 1
  params : RankTest F r
  P : RankTest (F.prod K) r
  Q : RankTest (F.prod K) r
  order : Comparison K
  ir : 1+1 ≤ r
  rh : r < h
  base : Column t H B
  tr : TransitiveAt order
  up : Increasing order P
  down : Increasing order Q
  no : Excludes params low P Q h m
  decode : ∀ ⦃T W a z⦄, Chain t h (m+1) T W →
    L.valid (point t T 0) a → past.holds T a →
    K.valid (point t T 0) z → G.holds T ⟪a,z⟫ →
    ∃ (O U p : V) (c : Labels s), Available t H h B O ∧ Edge t h O U ∧ Edge t h U T ∧
      t.table.lt (point t B H) c ∧ t.table.le c (point t O 0) ∧ F.valid (point t O 0) p ∧
      Rollback order c (point t T 0) z ∧ low.holds T z ∧
      params.holds T (F.extend (point t O 0) (point t T 0) p) ∧
      (A.holds T ⟪a,z⟫ → P.holds T ⟪F.extend (point t O 0) (point t T 0) p,z⟫) ∧
      (D.holds T ⟪a,z⟫ → Q.holds T ⟪F.extend (point t O 0) (point t T 0) p,z⟫) ∧
      (R.holds T ⟪a,z⟫ → Read order low Q c O U p T z) ∧
      (Read order low Q c O U p W (K.extend (point t T 0) (point t W 0) z) →
        R.holds W ⟪L.extend (point t T 0) (point t W 0) a,
          K.extend (point t T 0) (point t W 0) z⟫)

namespace Rule

variable (u : Rule past G R A D F m)

include u in
theorem backward_clash : ClosesAt past (G.both R) D (m+1) := by
  intro T W a z path ha old hz ok opposite
  obtain ⟨O,U,p,c,_,first,last,ba,cut,hp,roll,good,_,_,neg,hit,_⟩ :=
    u.decode path ha old hz ok.1
  exact backward u.ir u.rh first last ba cut hp hz roll u.down good (neg opposite) (hit ok.2)

include u in
theorem forward_clash :
    ClosesAt past ((G.raise (lt_add_one (1+1)).le).both R.K) A (m+1) := by
  intro T W a z path ha old hz ok positive
  obtain ⟨O,U,p,c,av,first,last,_,cut,hp,roll,_,qual,pos,_,_,hit⟩ :=
    u.decode path ha old hz ok.1
  have yes := hit (forward u.ir u.rh.le u.base av first last cut hp hz roll u.tr
    u.up u.no qual (pos positive) path)
  have high := lt_iff_succ_le.mp (lt_of_le_of_lt u.ir u.rh)
  have no := R.K.pass path.edge high ((av.next first).next last).start
    ((L.prod_valid K _ _ _).mpr ⟨ha,hz⟩) ok.2
  rw [L.prod_extend] at no
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  exact R.conflict (path.target.truncate high) ((L.prod_valid K _ _ _).mpr
    ⟨L.extend_valid ha le path.target.start,K.extend_valid hz le path.target.start⟩) no yes

/-- The last premise is the guarded rejection bound. It involves
the underlying formula and its guard, with no reference to either
new reading or its bits. -/
theorem costs (pos : Rule past G R A D F m) (neg : Rule past G N D A F m)
    (room : OpenStart past)
    (both : ∀ ⦃T W a z⦄, Chain t h m T W → L.valid (point t T 0) a →
      past.holds T a → K.valid (point t T 0) z → G.holds T ⟪a,z⟫ →
      A.K.holds T ⟪a,z⟫ → D.K.holds T ⟪a,z⟫ → False) :
    Costs past G R N A D m :=
  ⟨room,neg.backward_clash,pos.backward_clash,pos.forward_clash,neg.forward_clash,both⟩

end Rule
end Cardinals.Triples.Code.Internal.OnePair
end
