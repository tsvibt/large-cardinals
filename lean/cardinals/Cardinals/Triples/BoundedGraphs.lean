module

public import Cardinals.Triples.BoundedNames

/-!
# Addition and multiplication from records of trial graphs

For each fixed second operand, record the binary relation read
from numerical tests. There is no totality or functionality premise
and no comparison with the interpreted operations in the record
hypothesis. Induction on internal ω supplies all three.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace Names.Presents.BottomTests
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} {P : Plan M} {u : M} {d : s.BottomTests P u}
local notation "N" => translation.Model V

/-- The relation records the supported graph of an operation on trial
values, with a fixed parameter name. It may use set parameters. -/
def Recorded (d : s.BottomTests P u) (op : M → M → M) :=
  ∀ j, d.bot j → ∃ G : V → V → Prop, (ℒₛₑₜ-relation G) ∧
    ∀ i k, d.bot i → d.bot k → (G (s.view i) (s.view k) ↔ d.Graph op i j k)

/-- Only the inputs on which the trial equation agrees with the intended
result need to be recognizable. Nothing is required at other outputs. -/
def AgreementAt (d : s.BottomTests P u) (op : M → M → M) (j : M) (f : V → V) :=
  ∃ G : V → Prop, (ℒₛₑₜ-predicate G) ∧
    ∀ i k, d.bot i → d.bot k → s.view k = f (s.view i) →
      (G (s.view i) ↔ d.Graph op i j k)

def Agreement (d : s.BottomTests P u) (op : M → M → M) (f : V → V → V) :=
  ∀ j, d.bot j → d.AgreementAt op j (fun x => f x (s.view j))

theorem Recorded.agreement {op : M → M → M} (r : d.Recorded op)
    {f : V → V → V} (df : ℒₛₑₜ-function₂ f) : d.Agreement op f := by
  intro j hj
  obtain ⟨G,dG,spec⟩ := r j hj
  refine ⟨fun x => G x (f x (s.view j)),by definability,fun i k hi hk e => ?_⟩
  dsimp only at e ⊢
  rw [← e]
  exact spec i k hi hk

private theorem inductionOnGraph (f : V → V)
    (op : M → M → M) (j : M) (recG : d.AgreementAt op j f)
    (initial : ∀ i k, d.bot i → d.bot k → s.view i = 0 → s.view k = f 0 →
      d.Graph op i j k)
    (step : ∀ i k i' k', d.bot i → d.bot k → d.bot i' → d.bot k' →
      s.view i ∈ (ω : V) → s.view k = f (s.view i) →
      s.view i' = SetTheory.succ (s.view i) → s.view k' = f (s.view i') →
      d.Graph op i j k → d.Graph op i' j k')
    (closed : ∀ x ∈ (ω : V), f x ∈ (ω : V))
    (i k : M) (hi : d.bot i) (hk : d.bot k) (m : s.view i ∈ (ω : V))
    (e : s.view k = f (s.view i)) : d.Graph op i j k := by
  obtain ⟨G,dG,spec⟩ := recG
  have cover (x : V) (hx : x ∈ (ω : V)) : ∃ a, d.bot a ∧ s.view a = x :=
    d.cover ⟨x,(dom_iff _).mpr hx⟩
  apply (spec i k hi hk e).mp
  refine naturalNumber_induction G dG ?_ ?_ _ m
  · obtain ⟨a,ha,ea⟩ := cover 0 zero_mem_ω
    obtain ⟨b,hb,eb⟩ := cover _ (closed 0 zero_mem_ω)
    simpa only [ea] using (spec a b ha hb (by rwa [ea])).mpr (initial a b ha hb ea eb)
  intro x hx ih
  obtain ⟨a,ha,ea⟩ := cover x hx
  obtain ⟨b,hb,eb⟩ := cover _ (closed x hx)
  obtain ⟨a',ha',ea'⟩ := cover _ (ω_succ_closed hx)
  obtain ⟨b',hb',eb'⟩ := cover _ (closed _ (ω_succ_closed hx))
  have g := (spec a b ha hb (by rwa [ea])).mp (by rwa [ea])
  have g' := step a b a' b' ha hb ha' hb' (ea.symm ▸ hx)
    (by rwa [ea]) (by rwa [ea]) (by rwa [ea']) g
  simpa only [ea'] using (spec a' b' ha' hb' (by rwa [ea'])).mpr g'

variable {i j k : M} {x y : translation.Model V}

theorem Ordered.add_of_agreement (o : d.Ordered) (plusG : d.Agreement (· + ·) plus)
    (hi : d.Rep i x) (hj : d.Rep j y) (hk : d.Rep k (x+y)) :
    d.Graph (· + ·) i j k := by
  have hy := (dom_iff y.val).mp y.dom
  refine inductionOnGraph (fun z => plus z y.val) _ j (by rw [← hj.2]; exact plusG j hj.1)
    ?_ ?_ (fun _ hz => plus_mem hz hy) i k hi.1 hk.1 (o.lands _ hi.1) ?_
  · intro a b ha hb ea eb
    have h := o.same (i := b) (x := y) ⟨hb,by simpa using eb⟩ hj
    exact (h.and (d.zero a ha ea)).imp fun w t => by simp only [t.2,zero_add,t.1]
  · intro a b a' b' ha hb ha' hb' ma eb ea' eb' g
    have h := d.step a a' ha ha' ma ea'
    have h' := d.step b b' hb hb' (by rw [eb]; exact plus_mem ma hy)
      (by rw [eb',ea',plus_succ ma,eb])
    exact ((h.and h').and g).imp fun w t => by simp only [t.1.1,t.1.2,t.2,add_right_comm]
  rw [hi.2,hk.2,Omega.Internal.val_add]

theorem Ordered.mul_of_agreement (o : d.Ordered) (plusG : d.Agreement (· + ·) plus)
    (timesG : d.Agreement (· * ·) times) (hi : d.Rep i x) (hj : d.Rep j y) (hk : d.Rep k (x*y)) :
    d.Graph (· * ·) i j k := by
  have hy := (dom_iff y.val).mp y.dom
  refine inductionOnGraph (fun z => times z y.val) _ j (by rw [← hj.2]; exact timesG j hj.1)
    ?_ ?_ (fun _ hz => times_mem hz hy) i k hi.1 hk.1 (o.lands _ hi.1) ?_
  · intro a b ha hb ea eb
    have h := d.zero b hb (by simpa using eb)
    exact (h.and (d.zero a ha ea)).imp fun w t => by simp only [t.2,zero_mul,t.1]
  · intro a b a' b' ha hb ha' hb' ma eb ea' eb' g
    have h := d.step a a' ha ha' ma ea'
    obtain ⟨z,hz⟩ := o.rep hb
    have hz' : d.Rep b' (z + y) :=
      ⟨hb',by rw [eb',ea',times_succ ma,Omega.Internal.val_add,← hz.2,eb]⟩
    have add := o.add_of_agreement plusG hz hj hz'
    exact ((h.and add).and g).imp fun w t => by simp only [t.1.1,t.1.2,t.2,add_mul,one_mul]
  rw [hi.2,hk.2,Omega.Internal.val_mul]


theorem Ordered.arithmetic_of_agreement (o : d.Ordered) (plusG : d.Agreement (· + ·) plus)
    (timesG : d.Agreement (· * ·) times) : d.Arithmetic :=
  ⟨o,o.add_of_agreement plusG,o.mul_of_agreement plusG timesG⟩

theorem Ordered.add (o : d.Ordered) (plusG : d.Recorded (· + ·))
    (hi : d.Rep i x) (hj : d.Rep j y) (hk : d.Rep k (x+y)) :
    d.Graph (· + ·) i j k :=
  o.add_of_agreement (plusG.agreement (by infer_instance)) hi hj hk

theorem Ordered.mul (o : d.Ordered) (plusG : d.Recorded (· + ·))
    (timesG : d.Recorded (· * ·)) (hi : d.Rep i x) (hj : d.Rep j y) (hk : d.Rep k (x*y)) :
    d.Graph (· * ·) i j k :=
  o.mul_of_agreement (plusG.agreement (by infer_instance))
    (timesG.agreement (by infer_instance)) hi hj hk

theorem Ordered.arithmetic (o : d.Ordered) (plusG : d.Recorded (· + ·))
    (timesG : d.Recorded (· * ·)) : d.Arithmetic :=
  ⟨o,o.add plusG,o.mul plusG timesG⟩

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
