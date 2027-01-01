module

public import Cardinals.Triples.BoundedDecisions

/-!
# Recording trial graphs in the set quotient

Fix a name for the second argument. Take one label representing
ω × ω and filter its literal members by a selected numerical test.
This gives the binary relation used in internal induction. The
cutoff is chosen before either of the other two names.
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

theorem Ordered.replace (o : d.Ordered) {i i' : M} (hi : d.bot i) (hi' : d.bot i')
    (e : s.view i = s.view i') :
    P.Supports u (fun w => d.value w i = d.value w i') := by
  obtain ⟨x,hx⟩ := o.rep hi
  exact o.same hx ⟨hi',e.symm.trans hx.2⟩

theorem Ordered.replace_graph (o : d.Ordered) {op : M → M → M} {i j k i' k' : M}
    (hi : d.bot i) (hi' : d.bot i') (hk : d.bot k) (hk' : d.bot k')
    (ei : s.view i = s.view i') (ek : s.view k = s.view k') (g : d.Graph op i' j k') :
    d.Graph op i j k :=
  (((o.replace hi hi' ei).and (o.replace hk hk' ek)).and g).imp fun _ t =>
    t.1.2.trans (t.2.trans (congrArg (fun v => op v _) t.1.1.symm))

end Names.Presents.BottomTests

namespace Bounded
variable {Q : Requests M} {T : Trials M} {u : M}

/-- The decoder uses trial values alone. -/
structure GraphTests (Q : Requests M) (T : Trials M) (u : M)
    (bot : M → Prop) (value : M → M → M) (op : M → M → M) where
  token : M → M → M → M
  decide : ∀ i j k, bot i → bot j → bot k →
    Decision Q T u (token i j k) (fun w => value w k = op (value w i) (value w j))

variable {X C : Type*} {F : Rows X C} {h : F.Codes}
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {U : Names M} {R : M → M → M → Prop} {s : U.Presents R h.World}
    {d : s.BottomTests (Q.plan T) u} {op : M → M → M}

def pairFilter (h : F.Codes) [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : U.Presents R h.World} (d : s.BottomTests (Q.plan T) u)
    (g : GraphTests Q T u d.bot d.value op) (j : M) (b z : X) :=
  F.E z b ∧ ∃ i k, d.bot i ∧ d.bot k ∧ Q.chosen T u (g.token i j k) ∧
    ∃ hz : F.WF z, h.obj z hz = kpair (s.view i) (s.view k)

def PairRows (h : F.Codes) [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : U.Presents R h.World} (d : s.BottomTests (Q.plan T) u)
    (g : GraphTests Q T u d.bot d.value op) :=
  ∀ j, d.bot j → ∀ b (hb : F.WF b), h.obj b hb = SetTheory.prod ω ω →
    ∀ c, F.Low c b → F.Row c (pairFilter h d g j b)

theorem recorded (hs : T.Open u) (o : d.Ordered) (g : GraphTests Q T u d.bot d.value op)
    (rows : PairRows h d g) : d.Recorded op := by
  intro j hj
  obtain ⟨b,hb,eb⟩ := h.onto (SetTheory.prod ω ω)
  obtain ⟨c,l,_⟩ := F.upper (F.cell b) (F.cell b)
  obtain ⟨r,spec⟩ := h.collect (rows j hj b hb eb c l)
    (fun _ p => h.wf_down hb p.1)
  refine ⟨(fun x y => kpair x y ∈ r),by clear spec; definability,fun i k hi hk => ?_⟩
  change kpair (s.view i) (s.view k) ∈ r ↔ _
  rw [spec]
  constructor
  · rintro ⟨z,_,⟨_,i',k',hi',hk',sel,hz,eq⟩,ez⟩
    obtain ⟨ei,ek⟩ := kpair_inj (ez.trans eq)
    exact o.replace_graph hi hi' hk hk' ei ek ((g.decide i' j k' hi' hj hk').iff_support hs |>.mp sel)
  intro graph
  have pair : kpair (s.view i) (s.view k) ∈ h.obj b hb := by
    rw [eb,kpair_mem_iff]
    exact ⟨o.lands i hi,o.lands k hk⟩
  obtain ⟨z,edge,ez⟩ := (h.mem_iff _ hb).mp pair
  have sel := ((g.decide i j k hi hj hk).iff_support hs).mpr graph
  exact ⟨z,F.down edge l,⟨edge,i,k,hi,hk,sel,_,ez.symm⟩,ez⟩

end Bounded

end Cardinals.Triples.Selection
end
