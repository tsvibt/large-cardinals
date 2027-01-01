module

public import Cardinals.Triples.InternalCommandsBound

/-!
# Numerical slots and bottom induction

The bottom labels are the present numbers of the PA model. Their
values are unchanged at every slot. Given a base case and the command
denying a failed successor step, a rejection at any present index would
propagate down its support chain to a rejection at zero. No standardness
assumption is imposed on the index, the trial height or the test rank.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l i j k r S U W D X B n w a : V}
    {t : Valid q g e s} {b x y z : Labels s}

/-- Bottom labels require no assumptions about the positive labels. -/
def numbers (t : Valid q g e s) (B H : V) : Slots t (point t B H) where
  valid x a := Present t H B x a
  send _ _ _ _ a := a
  defined := by apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
  send_defined := by infer_instance
  closed f x y _ ha xy _ := Present.mono (y := x) (y' := y) ha
    (t.table.le_trans (f.grows x) xy)
  identity _ _ _ _ _ _ := rfl
  compose _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ _ _ _ := rfl

/-- A rank-zero numerical relation. -/
def numberTest (t : Valid q g e s) (B H : V) (R : V → Prop) (d : ℒₒᵣ-predicate R) :
    RankTest (numbers t B H) 0 where
  holds _ a := R a
  defined := by apply DefinablePred.comp (P := R); infer_instance
  image _ _ _ _ _ h := h
  grow _ _ _ _ h := h

theorem numberTest_K (R : V → Prop) (d : ℒₒᵣ-predicate R)
    (c : Column t 1 S) (ha : Present t H B (coord t S 0) a) :
    (numberTest t B H R d).K.holds S a ↔ ¬R a := by
  constructor
  · exact fun h => (numberTest t B H R d).conflict (by simpa using c) ha h
  · rintro h ⟨_,_,_,_,_,got⟩
    exact h got

/-- Numerical successor as an ordinary rank-zero test on coded pairs. -/
def successorTest (t : Valid q g e s) (B H : V) :
    RankTest ((numbers t B H).prod (numbers t B H)) 0 where
  holds _ a := π₂ a = π₁ a + 1
  defined := by
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · infer_instance
  image _ _ _ _ _ h := by simpa only [Slots.push,Slots.prod,numbers,pair_unpair] using h
  grow _ _ _ _ h := by simpa only [Slots.extend,Slots.push,Slots.prod,numbers,pair_unpair] using h

/-- A command tested with an extra coordinate at the source passes at
its ordinary rank to the target. This is the endpoint enlargement step.
The proof compresses the single edge itself, so no separate code for a
column with its last coordinate replaced is necessary. -/
theorem Premises.pass_enlarged {L : Slots t b} (P : Premises L r)
    (edge : Edge t h S U) (rh : r+1+1 ≤ h) (base : t.table.lt b (point t S 0))
    (ha : L.valid (point t S 0) a)
    (enlarged : (P.raise (lt_add_one r).le).command.holds S a) :
    P.command.holds U (L.extend (point t S 0) (point t U 0) a) := by
  intro bad
  have small : r < h := lt_iff_succ_le.mpr ((lt_add_one (r+1)).le.trans rh)
  obtain ⟨c,z,live,sat⟩ := Premises.Failure.compress (P := P) bad ha base edge edge small
  obtain ⟨X,col,sent⟩ := c.image edge.source live
  exact enlarged ⟨c,X,z,col.truncate rh,sent.mono rh,sat _ col sent⟩

namespace Bottom

variable {L : Slots t (point t B H)} (A : RankTest (L.prod (numbers t B H)) r)

/-- Bind the predecessor i and use the literal successor i+1. Presence
of the larger index includes presence of the smaller one. -/
def failedStep : Premises L (r+1) where
  sat S a i := Present t H B (coord t S 0) (i+1) ∧
    A.holds S ⟪a,i⟫ ∧ A.K.holds S ⟪a,i+1⟫
  defined := by
    have pos := A.defined
    have neg := A.K.defined
    apply Definable.and
    · apply DefinableRel₃.comp (P := Present t H)
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := A.holds)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel.comp (P := A.K.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  change {S U a i} c d ha eq h := by
    have big : Present t H B (point t S 0) (i+1) := h.1
    have small := big.down (lt_add_one i).le
    have vi := (L.prod_valid (numbers t B H) _ _ i).mpr ⟨ha,small⟩
    have vj := (L.prod_valid (numbers t B H) _ _ (i+1)).mpr ⟨ha,big⟩
    have le := (lt_add_one r).le
    exact ⟨big.mono (eq 0 zero_le).1,
      A.agree (c.truncate le) (d.truncate le) vi (fun j jr => eq j (jr.trans le)) h.2.1,
      A.K.agree c d vj eq h.2.2⟩

/-- At the enlarged endpoint, every possible positive instance would
violate the transported successor command. -/
theorem enlarged (c : Column t (r+1+1) S) (ha : L.valid (point t S 0) a)
    (big : Present t H B (point t S 0) (i+1))
    (cmd : (failedStep A).command.holds S a) (bad : A.K.holds S ⟪a,i+1⟫) :
    ((Premises.unbound A).raise (lt_add_one r).le).command.holds S ⟪a,i⟫ := by
  rintro ⟨f,U,_,d,move,yes⟩
  have cmd' := (failedStep A).command.image c d ha f move cmd
  have valid := L.push_valid f ha (move 0 zero_le).1 d.start
  have high := (L.prod_valid (numbers t B H) _ _ _).mpr ⟨ha,big⟩
  have le := (lt_add_one (r+1)).le
  have neg := A.K.image (c.truncate le) (d.truncate le) high f (move.mono le) bad
  have present := big.mono (t.table.le_trans (f.grows _) (move 0 zero_le).1)
  change A.holds U ((L.prod (numbers t B H)).push f (point t S 0) (point t U 0) ⟪a,i⟫) at yes
  rw [Slots.prod_push] at yes neg
  exact (failedStep A).deny d valid cmd' i ⟨present,yes,neg⟩

/-- Lower the rejected subscript by one when crossing one edge. -/
theorem step (edge : Edge t h S U) (rh : r+1+1 ≤ h)
    (base : t.table.lt (point t B H) (point t S 0)) (ha : L.valid (point t S 0) a)
    (big : Present t H B (point t S 0) (i+1))
    (cmd : (failedStep A).command.holds S a) (bad : A.K.holds S ⟪a,i+1⟫) :
    A.K.holds U ⟪L.extend (point t S 0) (point t U 0) a,i⟫ := by
  have ready := enlarged A (edge.source.truncate rh) ha big cmd bad
  have small := big.down (lt_add_one i).le
  have valid := (L.prod_valid (numbers t B H) _ _ i).mpr ⟨ha,small⟩
  have result := (Premises.unbound A).pass_enlarged edge rh base valid ready
  rw [Slots.prod_extend] at result
  exact result

/-- A counterexample carries the base, successor command and rejection
on one chain of the indicated length. -/
def Obstruction (h n : V) : Prop :=
  ∃ S W a, Chain t h n S W ∧ t.table.lt (point t B H) (point t S 0) ∧
    L.valid (point t S 0) a ∧ Present t H B (point t S 0) n ∧
      A.holds S ⟪a,0⟫ ∧ (failedStep A).command.holds S a ∧ A.K.holds S ⟪a,n⟫

theorem obstruction_arith (h : V) : ℒₒᵣ-predicate (Obstruction A h) := by
  have pos := A.defined
  have neg := A.K.defined
  have cmd := (failedStep A).command.defined
  have dom := L.defined
  have d : ℒₒᵣ-predicate[V] (fun n => ∃ S W a, Chain t h n S W ∧
      ¬cmp q g e (coord t S 0) (coord t B H) ∧ L.valid (coord t S 0) a ∧
      Present t H B (coord t S 0) n ∧ A.holds S ⟪a,0⟫ ∧
      (failedStep A).command.holds S a ∧ A.K.holds S ⟪a,n⟫) := by
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Chain t) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := L.valid)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Present t H)
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := A.holds)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (failedStep A).command.holds) <;> infer_instance
    apply DefinableRel.comp (P := A.K.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  exact d.of_iff fun _ => by simp only [Obstruction,Table.lt,coord,t.rep.le]

theorem impossible (rh : r+1+1 ≤ h) : ∀ n, ¬Obstruction A h n := by
  refine Descent.induction (Definable.not (obstruction_arith A h)) ?_ ?_
  · rintro ⟨S,W,a,chain,_,ha,zero,base,_,bad⟩
    have valid := (L.prod_valid (numbers t B H) _ _ 0).mpr ⟨ha,zero⟩
    exact A.conflict (chain.source.truncate ((lt_add_one (r+1)).le.trans rh)) valid bad base
  intro i ih
  rintro ⟨S,W,a,chain,above,ha,big,base,cmd,bad⟩
  obtain ⟨U,edge,tail⟩ := chain.split
  have lt := edge.sep zero_le zero_le
  have le := t.table.le_of_lt lt
  have new := L.extend_valid ha le edge.target.start
  have small := (big.down (lt_add_one i).le).mono le
  have zero := big.down (show 0 ≤ i+1 from zero_le)
  have valid := (L.prod_valid (numbers t B H) _ _ 0).mpr ⟨ha,zero⟩
  have rank := (lt_add_one r).le.trans ((lt_add_one (r+1)).le.trans rh)
  have passed := A.pass edge rank above valid base
  rw [Slots.prod_extend] at passed
  exact ih ⟨U,W,_,tail,t.table.lt_trans above lt,new,small,passed,
    (failedStep A).command.pass edge rh above ha cmd,step A edge rh above ha big cmd bad⟩

/-- The available column and presence of n supply exactly the length
needed for the numerical descent. All hypotheses refer to one table. -/
theorem no_rejection (prev : Available t H (h+1) B S) (rh : r+1+1 ≤ h)
    (ha : L.valid (point t S 0) a) (present : Present t H B (point t S 0) n)
    (base : A.holds S ⟪a,0⟫) (cmd : (failedStep A).command.holds S a) :
    ¬A.K.holds S ⟪a,n⟫ := by
  intro bad
  obtain ⟨W,chain,_,_⟩ := prev.restart present
  exact impossible A rh n ⟨S,W,a,chain,prev.start,ha,present,base,cmd,bad⟩

/-- A positive instance exists on a permitted image through rank r+1.
The test need not hold on the original column. -/
theorem positive_image (prev : Available t H (h+1) B S) (rh : r+1+1 ≤ h)
    (ha : L.valid (point t S 0) a) (present : Present t H B (point t S 0) n)
    (base : A.holds S ⟪a,0⟫) (cmd : (failedStep A).command.holds S a) :
    ∃ (f : Action t (point t B H)) (U : V), Column t (r+1) U ∧ f.Sends (r+1) S U ∧
      A.holds U ⟪L.push f (point t S 0) (point t U 0) a,n⟫ := by
  have witness : (Premises.unbound A).Failure S ⟪a,n⟫ :=
    Classical.byContradiction (no_rejection A prev rh ha present base cmd)
  obtain ⟨f,U,_,c,move,yes⟩ := witness
  rw [Slots.prod_push] at yes
  exact ⟨f,U,c,move,yes⟩

end Bottom
end Cardinals.Triples.Code.Internal
end
