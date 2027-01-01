module

public import Cardinals.Triples.InternalCommandsCompression

/-!
# Binding a tuple in an outer command

Arithmetic pairing combines old parameters with a newly supplied tuple.
Each component retains its own slot rules. This yields the nested
command used to recover witnesses, with an internal code for both tuples.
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

variable {L K : Slots t b} {v : V}

instance pair_fn_arith : ℒₒᵣ-function₂[V] pair :=
  FFL.FirstOrder.Defined.to_definable ⟨pair_defined.df⟩

instance fst_arith : ℒₒᵣ-function₁[V] pi₁ :=
  FFL.FirstOrder.Defined.to_definable ⟨pi₁_defined.df⟩

instance snd_arith : ℒₒᵣ-function₁[V] pi₂ :=
  FFL.FirstOrder.Defined.to_definable ⟨pi₂_defined.df⟩

namespace Slots

def prod (L K : Slots t b) : Slots t b where
  valid x a := L.valid x (π₁ a) ∧ K.valid x (π₂ a)
  send n w x y a := ⟪L.send n w x y (π₁ a), K.send n w x y (π₂ a)⟫
  defined := by
    have l := L.defined
    have k := K.defined
    apply Definable.and
    · apply DefinableRel.comp (P := L.valid)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁)
      infer_instance
    · apply DefinableRel.comp (P := K.valid)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
  send_defined := by
    have l := L.send_defined
    have k := K.send_defined
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₅.comp (F := L.send)
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁)
      infer_instance
    · apply DefinableFunction₅.comp (F := K.send)
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
  closed f x y a ha xy vy := by
    rw [pi₁_pair,pi₂_pair]
    exact ⟨L.closed f x y _ ha.1 xy vy, K.closed f x y _ ha.2 xy vy⟩
  identity x y a ha xy vy := by
    rw [L.identity x y _ ha.1 xy vy, K.identity x y _ ha.2 xy vy,pair_unpair]
  compose f d c x y z a eq ha xy vy yz vz := by
    rw [pi₁_pair,pi₂_pair,L.compose f d c x y z _ eq ha.1 xy vy yz vz,
      K.compose f d c x y z _ eq ha.2 xy vy yz vz]
  fixed f x y a ha fix xy vy := by
    rw [L.fixed f x y _ ha.1 fix xy vy, K.fixed f x y _ ha.2 fix xy vy]

@[simp] theorem prod_valid (L K : Slots t b) (x a v : V) :
    (L.prod K).valid x ⟪a,v⟫ ↔ L.valid x a ∧ K.valid x v := by
  simp only [prod,pi₁_pair,pi₂_pair]

theorem prod_push (L K : Slots t b) (f : Action t b) (x y : Labels s) (a v : V) :
    (L.prod K).push f x y ⟪a,v⟫ = ⟪L.push f x y a,K.push f x y v⟫ := by
  simp only [push,prod,pi₁_pair,pi₂_pair]

theorem prod_extend (L K : Slots t b) (x y : Labels s) (a v : V) :
    (L.prod K).extend x y ⟪a,v⟫ = ⟪L.extend x y a,K.extend x y v⟫ :=
  prod_push L K _ _ _ _ _

end Slots

/-- Retain an old test without allowing it to inspect the new tuple. -/
def RankTest.left (A : RankTest L r) (K : Slots t b) : RankTest (L.prod K) r where
  holds S a := A.holds S (π₁ a)
  defined := by
    have := A.defined
    apply DefinableRel.comp (P := A.holds)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    infer_instance
  image c d ha f eq h := by
    simpa only [Slots.push,Slots.prod,pi₁_pair] using A.image c d ha.1 f eq h
  grow c d ha up h := by
    simpa only [Slots.extend,Slots.push,Slots.prod,pi₁_pair] using A.grow c d ha.1 up h

/-- Bind the second component of an environment. Only a valid tuple at
the current time can be supplied. -/
def Premises.bind (A : RankTest (L.prod K) r) : Premises L r where
  sat S a v := K.valid (point t S 0) v ∧ A.holds S ⟪a,v⟫
  defined := by
    have k := K.defined
    have h := A.defined
    apply Definable.and
    · change Language.Definable ℒₒᵣ (fun u : Fin 3 → V => K.valid (coord t (u 0) 0) (u 2))
      apply DefinableRel.comp (P := K.valid)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
    · apply DefinableRel.comp (P := A.holds)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  change c d ha eq h := by
    have hv := K.extend_valid h.1 (eq 0 zero_le).1 d.start
    rw [K.extend_tied h.1 (eq 0 zero_le) d.start] at hv
    exact ⟨hv,A.agree c d ((L.prod_valid K _ _ _).mpr ⟨ha,h.1⟩) eq h.2⟩

namespace Premises

/-- The outer command [u; Γ(u), [w; Δ(u,w)]]. -/
def outer (P : Premises (L.prod K) r) (G : RankTest (L.prod K) (r+1)) : RankTest L (r+1+1) :=
  (bind (G.both P.command)).command

theorem force_bound (P : Premises (L.prod K) r) (G : RankTest (L.prod K) (r+1))
    (c : Column t (r+1+1) S) (ha : L.valid (point t S 0) a) (hv : K.valid (point t S 0) v)
    (cmd : (P.outer G).holds S a) (actual : G.holds S ⟪a,v⟫) : P.Failure S ⟪a,v⟫ := by
  by_contra bad
  exact (bind (G.both P.command)).deny c ha cmd v ⟨hv,actual,bad⟩

section Paired

variable {L K : Slots t (point t B H)} {x₀ : V}

/-- Advance the outer command and its actual premises to the last column.
There the command rules out the inner denial, hence there is an image
admitting a new witness. -/
theorem force_at_end (P : Premises (L.prod K) r) (G : RankTest (L.prod K) (r+1))
    (ha : L.valid (point t U 0) a) (hv : K.valid (point t U 0) v)
    (prev : Available t H h B S) (pair : Pair t h (l+1) S x₀ U W) (rh : r+1+1 ≤ h)
    (cmd : (P.outer G).holds U a) (actual : G.holds U ⟪a,v⟫) :
    P.Failure W ((L.prod K).extend (point t U 0) (point t W 0) ⟪a,v⟫) := by
  have chain := pair.future
  have start := (pair.available prev).start
  have valid := (L.prod_valid K _ _ _).mpr ⟨ha,hv⟩
  have actual' := G.pass_chain chain ((lt_add_one (r+1)).le.trans rh) start valid actual
  have cmd' := (P.outer G).pass_chain chain rh start ha cmd
  have le := t.table.le_of_lt (chain.edge.sep zero_le zero_le)
  have old := L.extend_valid ha le chain.target.start
  have bound := K.extend_valid hv le chain.target.start
  rw [L.prod_extend] at actual' ⊢
  exact P.force_bound G (chain.target.truncate rh) old bound cmd' actual'

/-- Executing the bound outer command costs one edge. The new instance of
the inner matrix coexists with both the unrelated old test and the same
outer command, which can be reused on another tuple. -/
theorem obtain_bound (P : Premises (L.prod K) r) (G : RankTest (L.prod K) (r+1))
    (A : RankTest (L.prod K) k) (ha : L.valid (point t U 0) a) (hv : K.valid (point t U 0) v)
    (base : Column t H B) (prev : Available t H h B S)
    (pair : Pair t h (l+1) S x₀ U W) (rh : r+1+1 ≤ h) (kh : k ≤ h)
    (old : A.holds U ⟪a,v⟫) (cmd : (P.outer G).holds U a) (actual : G.holds U ⟪a,v⟫) :
    Realized ((A.raise kh).both (((P.outer G).left K).raise rh)) P h l := by
  have bad := P.force_at_end G ha hv prev pair rh cmd actual
  have valid := (L.prod_valid K _ _ _).mpr ⟨ha,hv⟩
  have small := lt_iff_succ_le.mpr ((lt_add_one (r+1)).le.trans rh)
  apply bad.on_pair _ valid base prev pair small le_rfl
  refine ⟨old,?_⟩
  change (P.outer G).holds U (π₁ ⟪a,v⟫)
  rwa [pi₁_pair]

end Paired

end Premises

end Cardinals.Triples.Code.Internal
end
