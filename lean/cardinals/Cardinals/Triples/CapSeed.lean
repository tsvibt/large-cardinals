module

public import Cardinals.Triples.CapPair

/-!
# Two cutoff markers with arbitrarily long future and numerical support below both
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

structure Layout (S O U T W l p : V) (f : Action A.t (point A.t A.B A.H)) : Prop where
  base : Column A.t A.H A.B
  av : Available A.t A.H A.h A.B S
  first : Edge A.t A.h S O
  start : Edge A.t A.h O T
  other : Edge A.t A.h U T
  fixed : A.t.table.Fix f.fn (point A.t S 0)
  sends : f.Sends A.h O U
  valid : A.L.valid (point A.t O 0) p
  small : Marks A T S (A.L.extend (point A.t O 0) (point A.t T 0) p)
  large : Marks A T O (A.L.push f (point A.t O 0) (point A.t T 0) p)
  tail : Chain A.t A.h l T W

theorem from_pair (xy : Edge A.t A.h A.B X) (xs : Edge A.t A.h X S)
    (eqh : A.H = A.h) (pr : Pair A.t A.h l S x T W) :
    ∃ O U p f, Layout A S O U T W l p f := by
  have av : Available A.t A.H A.h A.B S := by
    rw [eqh]
    exact ⟨le_rfl,(xy.trans xs).gap,xy.trans xs⟩
  let a : Labels (carrier A.w) := ⟨x,pr.1⟩
  have fixed := Pair.fix (p := a) pr
  obtain ⟨_,_,O,U,shift,twice,first,start,other,path⟩ := pr
  obtain ⟨_,word,eq⟩ := single A.t a
  rw [← eq] at fixed
  let f : Action A.t (point A.t A.B A.H) := .of_fix word fixed av.start
  have toO := Shift.as_image (p := a) shift word eq
  have toU := Shift.as_image (p := a) twice word eq
  have mid := first.image word toO toU (by rw [← toU _ le_rfl]; exact other.source.visible)
  obtain ⟨p,hp,sm,lg⟩ := markers A (point A.t X 0) (by rw [eqh];exact xy.gap)
    (xs.sep zero_le zero_le) first mid start other f
    (f.sends_of_image toO) (f.sends_of_image toU)
  exact ⟨O,U,p,f,by rw [eqh]; exact xy.source,av,first,start,other,fixed,f.sends_of_image toU,hp,sm,lg,path⟩

theorem in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N floor n : V) (future : V → V) :
    ∃ (A : Trial V), ∃ D b S O U T W p f, A.rel = R ∧ floor ≤ A.h ∧ Ordered A N D b ∧
      Layout A S O U T W (future A.h) p f ∧ Present A.t A.H A.B (coord A.t S 0) n := by
  obtain ⟨bound,make⟩ := build N
  let h := bound+floor+(5+1)+1
  have high : 5+1 ≤ h := le_add_self.trans le_self_add
  have hb : bound < h := lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_one _)
  let l := future h
  let k := lastMark h (l+1+1+1+(n+1))
  obtain ⟨_,g,_,e,_,s,_,B,_,d⟩ := (sentence_iff false).mp model (k+1)
  obtain ⟨X,S,x,T,W,chain,xs,pr,_⟩ := prepended d h l (n+1) (lt_add_one k)
  have pack : ∃ w : V, graph w = g ∧ unit w = e ∧ carrier w = s ∧ base w = zget B h := by
    refine ⟨⟪g,e,s,zget B h,(0 : V)⟫,?_⟩
    simp [LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨w,rfl,rfl,rfl,eq⟩ := pack
  have bottom : (point d.1 B h).val = base w := (chain.source.val le_rfl).trans eq.symm
  let M : Trial V := ⟨w,d.1,B,h,bottom,h,high,R,ar⟩
  obtain ⟨D,b,bank⟩ := make M hb chain.source
  obtain ⟨O,U,p,f,layout⟩ := from_pair M chain.edge xs rfl pr
  obtain ⟨Z,past,last⟩ := chain.unsnoc
  exact ⟨M,D,b,S,O,U,T,W,p,f,rfl,le_add_self.trans (le_self_add.trans le_self_add),bank,layout,(present_iff d.1 h B n (point d.1 S 0)).mpr
    ⟨Z,past.truncate tsub_le_self,(last.trans xs).sep tsub_le_self zero_le⟩⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
