module

public import Cardinals.Triples.SyntaxLeaves

/-!
# Joining and binding under a common allowance

Weakening a cost does not change either answer. An operand of lower
rank uses a copy instruction and the padding proof. The binder retains
the actual eligibility guard in the enlarged context.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}

variable {Z : Scope t B H (height b)} {P N : V}

def Oriented (b c n P N : V) (Z : Scope t B H (height b)) :=
  ∃ F : Signs Z.dom (rankAt b c), PairAt p b c n P N F ∧ Safe Z.ctx F (charge (allow b c))

theorem Oriented.swap (g : Oriented b c n P N Z) : Oriented b c n N P Z := by
  obtain ⟨F,atF,ok⟩ := g
  exact ⟨F.flip,atF.flip,ok.flip⟩

theorem Result.swap (g : Result b c n Z) : Oriented b c n 12 11 Z :=
  Oriented.swap (P := 11) (N := 12) g

theorem ConjBlock.combine (block : ConjBlock b p c n u v P N)
    (s : Site b c n Z) (base : Column t H B) (a : Room b) (fit : Fit b c n)
    (pol : Polarity P N) (uc : u < c) (vc : v < c)
    (left : Oriented b u n P N Z) (right : Oriented b v n P N Z) :
    Oriented b c n P N Z := by
  obtain ⟨F,l,ls⟩ := left
  obtain ⟨G,r,rs⟩ := right
  have ru := a.rank fit.code uc
  have rv := a.rank fit.code vc
  have high := s.high
  have mid := (lt_add_one (allow b c)).trans ((lt_add_one _).trans high)
  have fs := (ls.weaken (a.cost fit.code uc)).pad base ru mid
  have gs := (rs.weaken (a.cost fit.code vc)).pad base rv mid
  exact ⟨_,block.eval s.fr s.hb pol fit.depth uc vc ru rv l r,fs.conj gs base high⟩

def Scope.enlarge (Z : Scope t B H h) {K : Slots t (point t B H)}
    (E : RankTest (Z.dom.prod K) r) (rh : r ≤ h) : Scope t B H h :=
  ⟨Z.dom.prod K,(Z.ctx.left K).both (E.raise rh)⟩

def Extension (b c n : V) (Z W : Scope t B H (height b)) :=
  ∃ (K : Slots t (point t B H)) (E : RankTest (Z.dom.prod K) (allow b c))
    (le : allow b c ≤ height b),
    W = Z.enlarge E le ∧ Frame K (extra b n) ∧ Data E (guardAt b n c)

theorem BindBlock.combine {W : Scope t B H (height b)} (block : BindBlock b p c n u P N)
    (s : Site b c n Z) (base : Column t H B) (a : Room b) (fit : Fit b c n)
    (pol : Polarity P N) (uc : u < c) (ext : Extension b c n Z W)
    (fr : Frame W.dom (frame b (n+1))) (child : Oriented b u (n+1) P N W) :
    Oriented b c n P N Z := by
  obtain ⟨K,E,le,rfl,fx,g⟩ := ext
  obtain ⟨F,body,ok⟩ := child
  have ru := a.rank fit.code uc
  have high := s.high
  have mid := (lt_add_one (allow b c)).trans ((lt_add_one _).trans high)
  have pad := (ok.weaken (a.cost fit.code uc)).pad base ru mid
  refine ⟨_,block.eval s.fr fr fx s.hb pol (fit.body uc).depth uc ru g body,?_⟩
  apply Safe.weaken (mk := (charge_bounds (allow b c)).2)
  apply Safe.existential base high
  exact pad

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
