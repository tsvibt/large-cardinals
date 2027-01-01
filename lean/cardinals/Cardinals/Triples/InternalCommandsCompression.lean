module

public import Cardinals.Triples.InternalCommandsRank

/-!
# Failed commands and one-edge compression

A failure is witnessed at an image of the end column, using only the
command's rank. After dropping one edge, a composite admissible word
moves the surviving configuration to a realization of the premises.
The bound tuple is fresh for the retained test and the earlier pair.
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

variable {L : Slots t b} {P : Premises L r} {p : Labels s}

theorem Action.sends_of_image (f : Action t b) (d : Image t h f.allowed.1 S U) :
    f.Sends h S U := by
  intro j hj
  rw [d j hj]
  exact t.table.tie_refl _

/-- A visible image cannot introduce a new tie. -/
theorem Action.reflect_tie (d : Action t b) (eq : t.table.tie (d.fn x) (d.fn y))
    (vy : d.fn y ≠ t.table.e) : t.table.tie x y := by
  constructor
  · by_contra bad
    exact d.map.strict (x := y) (y := x) bad (t.table.tie_ne eq vy) eq.1
  · by_contra bad
    exact d.map.strict (x := x) (y := y) bad vy eq.2

/-- The slot comparison in the compression calculation. The precomposed
word acts by extension on old parameters up to the old end time. -/
theorem Slots.factor (L : Slots t b) (f d c : Action t b) (eq : c.fn = d.fn ∘ f.fn)
    (ha : L.valid x a) (fix : t.table.Fix f.fn x)
    (first : t.table.tie (f.fn x) y) (vy : y ≠ t.table.e)
    (last : t.table.tie (d.fn y) z) (vz : z ≠ t.table.e)
    {v : Labels s} (end' : t.table.tie z v) (vv : v ≠ t.table.e) :
    L.push d y z (L.extend x y a) = L.push c x v a := by
  have cap : t.table.le (c.fn x) z := by
    rw [eq]
    exact t.table.le_trans (d.map.le first.1) last.1
  rw [← L.push_fixed f ha fix first.1 vy, ← L.push_tied c ha cap vz end' vv]
  exact L.compose f d c x y z a eq ha first.1 vy last.1 vz

/-- Only the image of the penultimate endpoint must survive. No
hypothesis of survival of the end column above rank r+1 is used. -/
theorem Premises.Failure.compress (bad : P.Failure W
      (L.extend (point t U 0) (point t W 0) a))
    (ha : L.valid (point t U 0) a) (base : t.table.lt b (point t U 0))
    (first : Edge t h U W) (last : Edge t h D W) (rh : r < h) :
    ∃ (c : Action t b) (z : V), c.fn (point t D h) ≠ t.table.e ∧
      ∀ U', Column t h U' → c.Sends h U U' →
        P.sat U' (L.push c (point t U 0) (point t U' 0) a) z := by
  obtain ⟨d,Y,z,col,sent,sat⟩ := bad
  have live := sent.live col
  obtain ⟨n,w,v,fix,eq,cap⟩ := first.pullback last rh d.allowed.1 live
  let f : Action t b := .of_fix v fix base
  obtain ⟨c,hc⟩ := f.compose d
  refine ⟨c,z,?_,?_⟩
  · rw [hc]
    exact t.table.ne_of_lt cap
  intro U' start moved
  have aligned (j) (jr : j ≤ r) : t.table.tie (point t Y j) (point t U' j) := by
    have y := sent j (jr.trans (lt_add_one r).le)
    have k := moved j (jr.trans rh.le)
    rw [hc] at k
    exact t.table.tie_trans (t.table.tie_symm y)
      (t.table.tie_trans (t.table.tie_symm (eq j jr)) k)
  have old := L.extend_valid ha (t.table.le_of_lt (first.sep zero_le zero_le)) first.target.start
  have valid := L.push_valid d old (sent 0 zero_le).1 col.start
  have holds := P.change (col.truncate (lt_add_one r).le) (start.truncate rh.le)
    valid aligned sat
  have fw : t.table.tie (f.fn (point t U 0)) (point t W 0) := by
    exact d.reflect_tie (eq 0 zero_le) (t.table.tie_ne (sent 0 zero_le) col.start)
  rwa [L.factor f d c hc ha fix fw first.target.start (sent 0 zero_le) col.start
    (aligned 0 zero_le) start.start] at holds

/-- Lift a lower rank test to any larger rank. An enlargement above the
original rank only changes that test's prefix up to ties. -/
def RankTest.raise (A : RankTest L i) (ir : i ≤ r) : RankTest L r where
  holds := A.holds
  defined := A.defined
  image c d ha f eq h := A.image (c.truncate ir) (d.truncate ir) ha f (eq.mono ir) h
  grow c d ha up v := A.grow (c.truncate ir) (d.truncate ir) ha
    ⟨fun _ ji => up.earlier _ (lt_of_lt_of_le ji ir), up.mono ir⟩ v

def RankTest.both (A C : RankTest L r) : RankTest L r where
  holds S a := A.holds S a ∧ C.holds S a
  defined := Definable.and A.defined C.defined
  image c d ha f eq h := ⟨A.image c d ha f eq h.1, C.image c d ha f eq h.2⟩
  grow c d ha up v := ⟨A.grow c d ha up v.1, C.grow c d ha up v.2⟩

/-- A realization on a chain of one fewer edge. This version does not
require the two past columns. -/
theorem Premises.Failure.on_chain (A : RankTest L k)
    (bad : P.Failure W (L.extend (point t U 0) (point t W 0) a))
    (ha : L.valid (point t U 0) a) (base : t.table.lt b (point t U 0))
    (chain : Chain t h (l+1) U W) (rh : r < h) (kh : k ≤ h) (old : A.holds U a) :
    ∃ U' D' a' z, Chain t h l U' D' ∧ L.valid (point t U' 0) a' ∧
      A.holds U' a' ∧ P.sat U' a' z := by
  obtain ⟨D,front,last⟩ := chain.unsnoc
  obtain ⟨c,z,live,sat⟩ := bad.compress ha base chain.edge last rh
  obtain ⟨U',D',short,sent,_⟩ := front.image c.allowed.1 live
  have move := c.sends_of_image sent
  have new := A.image (front.source.truncate kh) (short.source.truncate kh) ha c
    (move.mono kh) old
  exact ⟨U',D',_,z,short,L.push_valid c ha (move 0 zero_le).1 short.source.start,
    new,sat U' short.source move⟩

variable {x₀ : V}

theorem Pair.future (pair : Pair t h l S x₀ U W) : Chain t h l U W := by
  obtain ⟨_,_,_,_,_,_,_,_,_,chain⟩ := pair
  exact chain

theorem Pair.available (pair : Pair t h l S x₀ U W) (prev : Available t H h B S) :
    Available t H h B U := by
  obtain ⟨_,_,_,_,_,_,first,into,_⟩ := pair
  exact (prev.next first).next into

theorem Pair.source (pair : Pair t h l S x₀ U W) : Column t h S := by
  obtain ⟨_,_,_,_,_,_,first,_⟩ := pair
  exact first.source

section Paired
variable {L : Slots t (point t B H)} {P : Premises L r}

/-- Realization of a retained test and the new premises on the same
paired configuration. The retained test has no argument for the new
witness z. This enforces the freshness condition. -/
def Realized (A : RankTest L k) (P : Premises L r) (h l : V) : Prop :=
  ∃ S x U W a z, Available t H h B S ∧ Pair t h l S x U W ∧
    L.valid (point t U 0) a ∧ A.holds U a ∧ P.sat U a z

/-- The compression step with the earlier pair, availability and old
tests retained. The only use of the outside word on the end column W
is on the prefix through the command rank. -/
theorem Premises.Failure.on_pair (A : RankTest L k)
    (bad : P.Failure W (L.extend (point t U 0) (point t W 0) a))
    (ha : L.valid (point t U 0) a) (base : Column t H B) (prev : Available t H h B S)
    (pair : Pair t h (l+1) S x₀ U W) (rh : r < h) (kh : k ≤ h) (old : A.holds U a) :
    Realized A P h l := by
  obtain ⟨D,front,last⟩ := pair.future.unsnoc
  have atU := pair.available prev
  obtain ⟨c,z,live,sat⟩ := bad.compress ha atU.start pair.future.edge last rh
  let p : Labels s := ⟨x₀,pair.1⟩
  have shorter : Pair t h l S p U D := by
    obtain ⟨ok,tie,O,F,f,d,b,u,v,_⟩ := pair
    exact ⟨ok,tie,O,F,f,d,b,u,v,front⟩
  obtain ⟨S',U',D',moved,r,q,_⟩ := shorter.image c.allowed.1 live
  have active := prev.image base c.allowed.1 c.fixed r (by
    rw [← r h le_rfl]
    exact moved.source.visible)
  have send := c.sends_of_image q
  have start := moved.future.source
  exact ⟨S',_,U',D',_,z,active,moved,L.push_valid c ha (send 0 zero_le).1 start.start,
    A.image (front.source.truncate kh) (start.truncate kh) ha c (send.mono kh) old,
    sat U' start send⟩

/-- If simultaneous premises with a fresh tuple cannot be realized within
l edges, the command holds at the end of every matching chain of l+1 edges. -/
theorem Premises.abstract_command (P : Premises L r) (A : RankTest L k)
    (closed : ¬Realized A P h l)
    (ha : L.valid (point t U 0) a) (base : Column t H B) (prev : Available t H h B S)
    (pair : Pair t h (l+1) S x₀ U W) (rh : r < h) (kh : k ≤ h) (old : A.holds U a) :
    P.command.holds W (L.extend (point t U 0) (point t W 0) a) :=
  fun bad => closed (Premises.Failure.on_pair A bad ha base prev pair rh kh old)

/-- An outer denial together with its actual premises produces new
witnesses after one edge of compression. There is no bound variable in
the outer command here. The inner matrix may bind an arbitrary tuple. -/
theorem Premises.obtain_witness (P : Premises L r) (A : RankTest L k) (G : RankTest L (r+1))
    (ha : L.valid (point t U 0) a) (base : Column t H B) (prev : Available t H h B S)
    (pair : Pair t h (l+1) S x₀ U W) (rh : r+1+1 ≤ h) (kh : k ≤ h)
    (old : A.holds U a) (actual : G.holds U a)
    (outer : ((Premises.unbound G).both (.unbound P.command)).command.holds U a) :
    Realized A P h l := by
  have chain := pair.future
  have start := (pair.available prev).start
  have rh' := (lt_add_one (r+1)).le.trans rh
  have actual' := G.pass_chain chain rh' start ha actual
  let cmd := ((Premises.unbound G).both (.unbound P.command)).command
  have outer' := cmd.pass_chain chain rh start ha outer
  have le := t.table.le_of_lt (chain.edge.sep zero_le zero_le)
  have valid := L.extend_valid ha le chain.target.start
  have bad := P.force_failure G (chain.target.truncate rh) valid outer' actual'
  exact bad.on_pair A ha base prev pair (lt_iff_succ_le.mpr rh') kh old

theorem pair_component {N : ℕ} {h l S x U W : (Fin N → V) → V}
    (hh : Language.DefinableFunction ℒₒᵣ h) (hl : Language.DefinableFunction ℒₒᵣ l)
    (hs : Language.DefinableFunction ℒₒᵣ S) (hx : Language.DefinableFunction ℒₒᵣ x)
    (hu : Language.DefinableFunction ℒₒᵣ U) (hw : Language.DefinableFunction ℒₒᵣ W) :
    Language.Definable ℒₒᵣ (fun v => Pair t (h v) (l v) (S v) (x v) (U v) (W v)) :=
  Definable.substitution (f := ![h,l,S,x,U,W]) (pair_arith t)
    (by simp [Fin.forall_fin_succ,hh,hl,hs,hx,hu,hw])

/-- Both height and residual length can vary under PA induction. -/
theorem realized_arith (A : RankTest L k) (P : Premises L r) :
    ℒₒᵣ-relation (Realized A P) := by
  have dl := L.defined
  have da := A.defined
  have dp := P.defined
  unfold Realized
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
  apply Definable.and
  · apply pair_component <;> infer_instance
  apply Definable.and
  · change Language.Definable ℒₒᵣ (fun v : Fin 8 → V => L.valid (coord t (v 3) 0) (v 1))
    apply DefinableRel.comp (P := L.valid)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.holds) <;> infer_instance
  · apply DefinableRel₃.comp (P := P.sat) <;> infer_instance

end Paired

end Cardinals.Triples.Code.Internal
end
