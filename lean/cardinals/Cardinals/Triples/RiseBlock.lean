module

public import Cardinals.Triples.RiseRealization
public import Cardinals.Triples.LimitCommand

/-!
# Entering block descent on a selected trial

The obligation on the negative token is local to a table and its
paired columns. A prefix of at most cost + 2 edges may be spent
entering the failure state. We supply presence of the block index,
transport through the prefix, the limit rule, and the restart.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Code Code.Internal Language Descent

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {H l g e s B S x U W cost base b : M} {t : Valid false g e s}

/-- Rank test for failure, retained data, and the two remaining
transitions. The limit transition follows from the outer command. -/
structure Transitions (t : Valid false g e s) (H B cost base : M) where
  L : Slots t (point t B H)
  K : Slots t (point t B H)
  r : M
  A : RankTest ((L.prod (K.prod (numbers t B H))).prod (numbers t B H)) r
  kept : Block.Retained L K base
  rank : r+1+1 ≤ base
  succ : ∀ i j h k, base ≤ h → 2*cost+5 ≤ k →
    Block.Active t H B (Block.state A kept cost) i (j+1) h k →
    ∃ k', k ≤ k'+(2*cost+5) ∧ Block.Active t H B (Block.state A kept cost) i j h k'
  terminal : ∀ h k, base ≤ h → cost+2 ≤ k →
    ¬Block.Active t H B (Block.state A kept cost) 0 0 h k

def Entry (t : Valid false g e s) (H B cost base b l S x U W : M) :=
  ∃ k ≤ cost+2, ∃ V j, k+j = l ∧ Chain t H k U V ∧ Chain t H j V W ∧
    ∃ c : Transitions t H B cost base, Block.state c.A c.kept cost b 0 S x V

theorem Entry.active {height edges : M}
    (enter : Entry t H B cost base b l S x U W)
    (av : Available t H H B S) (pair : Pair t H l S x U W)
    (pb : Present t H B (coord t U 0) b) (high : height ≤ H) (long : edges ≤ l) :
    ∃ (r : Rules cost base) (j : M), edges ≤ j+(cost+2) ∧ r.active b 0 height j := by
  obtain ⟨k,paid,V,j,len,front,tail,c,entry⟩ := enter
  have now := Present.mono (y := point t U 0) (y' := point t V 0) pb
    (front.truncate (show (0 : M) ≤ H from zero_le)).end_le
  have moved : Pair t H j S x V W := by
    obtain ⟨ok,tie,O,P,f,d,one,two,three,_⟩ := pair
    exact ⟨ok,tie,O,P,f,d,one,front.next two,front.next three,tail⟩
  refine ⟨Block.rules c.A c.kept av.edge.source c.rank c.succ c.terminal,j,?_,
    S,x,V,W,av.truncate high,moved.truncate high,now,
    Present.down (y := point t V 0) now zero_le,entry⟩
  rw [← len,add_comm] at long
  exact long.trans (add_le_add_right paid j)

def OnTrial (n cost base b w : M) :=
  ∀ H l g e s B U S x Y A, w = Guard.pack H l g e s B U ⟪S,x,Y⟫ A →
    ∀ d : Ground.Admits g e s B (Ground.marks n H l), ∀ W, Available d.1 H H B S →
      Pair d.1 H l S x U W → Entry d.1 H B cost base b l S x U W

variable (a : Numeric.Extension n) (Q : Requests M)

/-- The negative-token argument may also use any bounded part of
the already selected diagram. No numerical presence premise is needed. -/
def LaunchToken (cost base b neg : M) :=
  ∃ m, ((requests a Q).plan a.backend.trials).Supports ∅ (fun w =>
    a.backend.trials.sat w neg → Diagram a Q m w → OnTrial n cost base b w)

theorem launch {neg : M} (st : Stable a) (hs : a.backend.trials.Open ∅)
    (run : LaunchToken a Q cost base b neg) (height edges : M) :
    ∃ g, (∀ q ∈ g, (requests a Q).chosen a.backend.trials ∅ q) ∧
      ∃ h l, ∀ w, a.backend.trials.room h l w → a.backend.trials.fits g w →
        a.backend.trials.sat w neg →
        ∃ (r : Rules cost base) (j : M), edges ≤ j+(cost+2) ∧ r.active b 0 height j := by
  obtain ⟨m,go⟩ := run
  obtain ⟨_,_,pin⟩ := (order a Q st hs).reserve (b+1)
  have live : ((requests a Q).plan a.backend.trials).Supports ∅
      (fun w => Guard.both (core w) b) := by
    refine pin.imp fun w ok => ?_
    rw [← st.live]
    exact (ok b (lt_add_one b)).1
  have diag : ((requests a Q).plan a.backend.trials).Supports ∅ (Diagram a Q m) :=
    a.diagram (input a Q) ∅ hs m
  obtain ⟨f,sel,u,v,good⟩ := go.and (diag.and live)
  refine ⟨f,sel,height+u,edges+v,?_⟩
  intro w room fits hn
  obtain ⟨act,agree,both⟩ := good w (a.backend.trials.shrink le_add_self le_add_self room) fits
  have hr : Ground.Room n height edges w := a.backend.trials.shrink le_self_add le_self_add room
  obtain ⟨H,l,g,e,s,B,U,S,x,Y,A,hH,ll,rfl,d,_,av,W,pair⟩ := Guard.decode hr both.1
  have pb := ((Guard.live_iff d.1).mp both.2).2.2.2
  exact (act hn agree H l g e s B U S x Y A rfl d W av pair).active av pair pb hH ll

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
