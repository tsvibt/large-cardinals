module

public import Cardinals.Triples.BlockRestart
public import Cardinals.Triples.InternalCommandsBottom

/-!
# The limit rule as a bound command

A is the rank test for the failure sign with arguments (old environment,
state, blocks, residual). In the outer command the state and the number
of blocks are bound variables, so they need not be among the original
named inputs. At a positive limit the answer supplies a positive new
length, its actual support and the failure sign at the predecessor block.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Block
open Language Descent

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H B a b n m h l p S x U W base r u v : V}
    {t : Valid q g e s} {L K : Slots t (point t B H)}

variable (A : RankTest ((L.prod (K.prod (numbers t B H))).prod (numbers t B H)) r)

/-- A literal input to the outer command at a positive limit. -/
def guard : RankTest (L.prod (K.prod (numbers t B H))) (r+1) where
  holds S z := 0 < π₂ (π₂ z) ∧ A.holds S ⟪z,0⟫
  defined := by
    have := A.defined
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    apply DefinableRel.comp (P := A.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  image := by
    rintro S U z c d hz f eq ⟨pos,fail⟩
    have can := Present.down (y := point t S 0) (t := t) (H := H) (B := B)
      (n := π₂ (π₂ z)) hz.2.2 pos.le
    have valid := ((L.prod (K.prod (numbers t B H))).prod_valid (numbers t B H) _ z 0).mpr ⟨hz,can⟩
    have sr := (lt_add_one r).le
    have yes := A.image (c.truncate sr) (d.truncate sr) valid f (eq.mono sr) fail
    rw [Slots.prod_push] at yes
    exact ⟨by simpa only [Slots.push,Slots.prod,numbers,pi₂_pair] using pos,yes⟩
  grow := by
    rintro S U z c d hz up ⟨pos,fail⟩
    have can := Present.down (y := point t S 0) (t := t) (H := H) (B := B)
      (n := π₂ (π₂ z)) hz.2.2 pos.le
    have valid := ((L.prod (K.prod (numbers t B H))).prod_valid (numbers t B H) _ z 0).mpr ⟨hz,can⟩
    have sr := (lt_add_one r).le
    have yes := A.grow (c.truncate sr) (d.truncate sr) valid
      ⟨fun _ ij => up.earlier _ (ij.trans (lt_add_one _)),up.mono sr⟩ fail
    rw [Slots.prod_extend] at yes
    exact ⟨by simpa only [Slots.extend,Slots.push,Slots.prod,numbers,pi₂_pair] using pos,yes⟩

/-- The inner witness is m. Its predecessor-block index j is fixed by
literal successor. The presence test abbreviates the whole numerical
graph by budget_iff, including all intermediate bottom labels. -/
def answer (a : V) : Premises (L.prod (K.prod (numbers t B H))) r where
  sat S z m := ∃ j, j+1 = π₂ (π₂ z) ∧ 0 < m ∧
    Present t H B (coord t S 0) (support a m) ∧
    A.holds S ⟪⟪π₁ z,⟪π₁ (π₂ z),j⟫⟫,m⟫
  defined := by
    have := A.defined
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Present t H)
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      unfold support
      apply DefinableFunction₂.comp (F := (· * ·))
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableRel.comp (P := A.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂)
        infer_instance
      · infer_instance
    · infer_instance
  change := by
    rintro S U z m c d hz eq ⟨j,prev,pos,big,fail⟩
    have smaller : j ≤ π₂ (π₂ z) := by rw [← prev]; exact (lt_add_one _).le
    have pj := Present.down (y := point t S 0) (t := t) (H := H) (B := B) hz.2.2 smaller
    have pm := Present.down (y := point t S 0) big
      (le_self_add.trans (covers_inputs a m).2)
    have valid := ((L.prod (K.prod (numbers t B H))).prod_valid (numbers t B H) _ ⟪π₁ z,⟪π₁ (π₂ z),j⟫⟫ m).mpr
      ⟨(L.prod_valid (K.prod (numbers t B H)) _ _ _).mpr ⟨hz.1,(K.prod_valid (numbers t B H) _ _ _).mpr ⟨hz.2.1,pj⟩⟩,pm⟩
    exact ⟨j,prev,pos,Present.mono (y := point t S 0) (y' := point t U 0) big
      (eq 0 zero_le).1,A.agree c d valid eq fail⟩

def command (a : V) : RankTest L (r+1+1) :=
  (answer A a).outer (guard A)

/-- Data that stay in force through the limit move, such as the hit and
agreements. Allow dependence on the source and pairing row, which can
move with the state. Only require transport on the actual paired images. -/
structure Retained (L K : Slots t (point t B H)) (base : V) where
  holds : V → V → V → V → V → Prop
  defined : ℒₒᵣ-relation₅ holds
  image : ∀ {h l S U W u v S' U' W'} {x : Labels s}, base ≤ h →
    Available t H h B S → Pair t h l S x U W →
    L.valid (point t U 0) u → K.valid (point t U 0) v → holds S x U u v →
    ∀ f : Action t (point t B H), Image t h f.allowed.1 S S' → Image t h f.allowed.1 U U' →
    Pair t h l S' (f.fn x) U' W' →
    holds S' (f.fn x) U' (L.push f (point t U 0) (point t U' 0) u)
      (K.push f (point t U 0) (point t U' 0) v)

/-- Ordinary retained tests do not need a separate transport proof. -/
def Retained.ofTest {k : V} (T : RankTest (L.prod K) k) (kh : k ≤ base) :
    Retained L K base where
  holds _ _ U u v := T.holds U ⟪u,v⟫
  defined := by
    have := T.defined
    apply DefinableRel.comp (P := T.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  image := by
    intro h l S U W u v S' U' W' x hh _ start hu hv old f _ move finish
    have enough := kh.trans hh
    have got := T.image (start.future.source.truncate enough)
      (finish.future.source.truncate enough) ((L.prod_valid K _ _ _).mpr ⟨hu,hv⟩)
      f ((f.sends_of_image move).mono enough) old
    rwa [L.prod_push] at got

variable (F : Retained L K base)

/-- The outer command itself remains in the state after using it. -/
def state (a b n S x U : V) : Prop :=
  ∃ u v, L.valid (coord t U 0) u ∧ K.valid (coord t U 0) v ∧ F.holds S x U u v ∧
    (command A a).holds U u ∧ A.holds U ⟪⟪u,⟪v,b⟫⟫,n⟫

theorem state_defined (a : V) : ℒₒᵣ-relation₅ (state A F a) := by
  have f := F.defined
  have l := L.defined
  have k := K.defined
  have c := (command A a).defined
  have d := A.defined
  unfold state
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := L.valid)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := K.valid)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := F.holds) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (command A a).holds) <;> infer_instance
  apply DefinableRel.comp (P := A.holds)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  · infer_instance

/-- Execute the bound command on the end column, compress its witness
back to the start, and transport the surviving pair. Exactly one edge is
spent. The supplied m may depend on this entire configuration. -/
theorem limit (col : Column t H B) (rank : r+1+1 ≤ base) (high : base ≤ h)
    (active : Active t H B (state A F a) (b+1) 0 h (l+1)) :
    Reply t H B a (state A F a) (b+1) h l := by
  obtain ⟨S,x,U,W,av,pa,pb,_,u,v,hu,hv,keep,cmd,fail⟩ := active
  have hh := rank.trans high
  have arg := (K.prod_valid (numbers t B H) (point t U 0) v (b+1)).mpr ⟨hv,pb⟩
  have actual : (guard A).holds U ⟪u,⟪v,b+1⟫⟫ := by
    refine ⟨?_,fail⟩
    rw [pi₂_pair,pi₂_pair]
    exact lt_of_le_of_lt zero_le (lt_add_one _)
  have bad := (answer A a).force_at_end (guard A) hu arg av pa hh cmd actual
  have valid := (L.prod_valid _ _ _ _).mpr ⟨hu,arg⟩
  obtain ⟨D,front,last⟩ := pa.future.unsnoc
  have small := lt_iff_succ_le.mpr ((lt_add_one (r+1)).le.trans hh)
  obtain ⟨f,m,live,sat⟩ := bad.compress valid (pa.available av).start pa.future.edge last small
  let y : Labels s := ⟨x,pa.1⟩
  have shorter : Pair t h l S y U D := by
    obtain ⟨ok,tie,O,Z,o,z,first,second,third,_⟩ := pa
    exact ⟨ok,tie,O,Z,o,z,first,second,third,front⟩
  obtain ⟨S',U',W',moved,source,move,_⟩ := shorter.image f.allowed.1 live
  have av' := av.image col f.allowed.1 f.fixed source (by
    rw [← source h le_rfl]
    exact moved.source.visible)
  have send := f.sends_of_image move
  have start := moved.future.source
  have carried := F.image high av shorter hu hv keep f source move moved
  have command' := (command A a).image (front.source.truncate hh) (start.truncate hh) hu f
    (send.mono hh) cmd
  have atStart := sat U' start send
  rw [Slots.prod_push, Slots.prod_push] at atStart
  obtain ⟨j,eq,pos,paid,next⟩ := atStart
  rw [pi₂_pair,pi₂_pair] at eq
  rw [pi₁_pair,pi₂_pair,pi₁_pair] at next
  have first := (send 0 zero_le).1
  have old := Present.mono (y := point t U 0) (y' := point t U' 0) pb
    (t.table.le_trans (f.grows _) first)
  refine ⟨S',f.fn y,U',W',j,m,support a m,av',moved,eq,old,pos,?_,_,_,?_,?_,
    carried,command',next⟩
  · exact (budget_iff t H B a (point t U' 0) m _).mpr ⟨rfl,paid⟩
  · exact L.push_valid f hu first start.start
  · exact K.push_valid f hv first start.start

/-- A single limit move with a fresh future. The old length need only
be positive. The output length depends on the newly supplied m. -/
theorem limit_restart (col : Column t H B) (rank : r+1+1 ≤ base) (high : base ≤ h)
    (active : Active t H B (state A F a) (b+1) 0 (h+1) (l+1)) :
    ∃ m, 0 < m ∧ required a m + 1 < support a m ∧ support a m < s ∧
      Active t H B (state A F a) b m h (support a m) :=
  (limit A F col rank (high.trans (lt_add_one h).le) active).restart

/-- With the limit command retained, only the successor and terminal
transitions have to be provided to obtain the original descent rules. -/
def rules (col : Column t H B) (rank : r+1+1 ≤ base)
    (succ : ∀ b n h l, base ≤ h → 2*a+5 ≤ l → Active t H B (state A F a) b (n+1) h l →
      ∃ l', l ≤ l'+(2*a+5) ∧ Active t H B (state A F a) b n h l')
    (terminal : ∀ h l, base ≤ h → a+2 ≤ l → ¬Active t H B (state A F a) 0 0 h l) :
    Rules a base :=
  Steps.rules (t := t) (H := H) (B := B) (P := state A F a)
    ⟨state_defined A F a,succ,terminal,fun _ _ _ high => limit A F col rank high⟩

end Cardinals.Triples.Code.Internal.Block
end
