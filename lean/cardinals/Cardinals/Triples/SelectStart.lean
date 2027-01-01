module

public import Cardinals.Triples.SelectGap
public import Cardinals.Triples.RawCondition

/-!
# Obtaining certified trials with both markers and all requested numerals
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

/-- The initial names list the numerical segment, then the two markers. -/
def Marked (A : Trial V) (s T I : V) :=
  (∀ i ≤ s, A.Number T i (zget I i)) ∧
    Window.Paired A T (zget I (s+1)) (zget I (s+1+1)) ∧ Window.Gap A.w (zget I (s+1))

theorem mark_names (M : Trial V) {O : V} {g : Word M}
    (L : Window.Layout M S O U T W l p g)
    (gap : ∃ x, M.t.table.lt (point M.t M.B M.H) x ∧ M.t.table.lt x (point M.t S 0))
    (seen : Present M.t M.H M.B (coord M.t S 0) s) :
    ∃ I, Names M (s+1+1+1) T I ∧ Marked M s T I := by
  have past := Present.mono (y := point M.t S 0) (y' := point M.t T 0) seen
    (M.t.table.le_of_lt ((L.first.trans L.start).sep zero_le zero_le))
  obtain ⟨J,get⟩ := array_choice (n := s+1) (numbers_def M T)
    (fun i hl => M.number past (lt_succ_iff_le.mp hl))
  obtain ⟨K,pre,sm⟩ := append_value J (s+1) (M.L.extend (point M.t O 0) (point M.t T 0) p)
  obtain ⟨I,keep,lg⟩ := append_value K (s+1+1) (M.L.push g (point M.t O 0) (point M.t T 0) p)
  have nums (i) (hi : i < s+1) : M.Number T i (zget I i) := by
    rw [keep i (hi.trans (lt_add_one _)),pre i hi]
    exact get i hi
  have first := (keep _ (lt_add_one _)).trans sm
  refine ⟨I,?_,fun i le => nums i (lt_succ_iff_le.mpr le),⟨S,O,U,p,g,
    ⟨L.base,L.av,L.first,L.start,L.other,L.fixed,L.sends,L.valid,
      L.small,L.large,.nil L.start.target⟩,first,lg⟩,by rw [first]; exact (Window.gap_at M L.small).mpr gap⟩
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt|rfl
  · rcases (lt_succ_iff_le.mp lt).lt_or_eq with early|rfl
    · exact ⟨(nums i early).1,(nums i early).2.1⟩
    rw [first]
    exact L.small.1
  rw [lg]
  exact L.large.1

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D s : V)

theorem marked_path (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) (floor k : V) :
    ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
      Realizes R N (restrict R ar N D (freePage 0 (s+1+1+1))) A D b F₀ ∧
      Marked A s F₀.col F₀.names ∧ floor ≤ A.h ∧ Chain A.t A.h (blocks A.h k) F₀.col Y := by
  obtain ⟨bound,make⟩ := supplies R ar D N
  let h := bound+1+(5+1)+floor
  have high : (5+1 : V) ≤ h := le_add_self.trans le_self_add
  have more : bound < h := (lt_add_one _).trans_le (le_self_add.trans le_self_add)
  have large : floor ≤ h := le_add_self
  let l := blocks h k
  let K := lastMark h (l+1+1+1+(s+1))
  obtain ⟨_,g,_,e,_,s0,_,B,_,d⟩ := (sentence_iff false).mp model (K+1)
  obtain ⟨X,S,x,T,W,chain,xs,pr,_⟩ := prepended d h l (s+1) (lt_add_one K)
  let t := d.1
  have pack : ∃ o : V, graph (worldOf o) = g ∧ unit (worldOf o) = e ∧
      carrier (worldOf o) = s0 ∧ start o = B ∧ ht o = h ∧ base (worldOf o) = zget B h := by
    refine ⟨⟪h,B,g,e,s0,zget B h,(0 : V)⟫,?_⟩
    simp [worldOf,tail,start,ht,LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨o,rfl,rfl,rfl,rfl,eqH,eq⟩ := pack
  clear_value h
  subst h
  have hi : 5+1 ≤ ht o := high
  have hb : (point t (start o) (ht o)).val = base (worldOf o) := by
    rw [eq]
    exact chain.source.val le_rfl
  let M := trial R ar t hb hi
  obtain ⟨b,ok⟩ := make o t hb hi more
  have bank := sound R ar t hb hi size chain.source ok
  obtain ⟨O,U,p,f,L⟩ := Window.from_pair M chain.edge xs rfl pr
  obtain ⟨Z,past,last⟩ := chain.unsnoc
  have seen : Present M.t M.H M.B (coord M.t S 0) s :=
    (present_iff t (ht o) (start o) s (point t S 0)).mpr
      ⟨Z,past.truncate tsub_le_self,(last.trans xs).sep tsub_le_self zero_le⟩
  obtain ⟨I,names,marks⟩ := mark_names M L
    ⟨point t X 0,chain.edge.gap,xs.sep zero_le zero_le⟩ seen
  exact ⟨M,b,⟨T,0,0,I⟩,W,⟨rfl,chain.source,bank,(L.av.next L.first).next L.start,
    by simp [Ledger],by simp [TopsBelow],names,
    ⟨rfl,o,t,hb,hi,rfl,ok⟩,trivial⟩,marks,large,L.tail⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
