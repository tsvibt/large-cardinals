module

public import Cardinals.Triples.ClausePacked
public import Cardinals.Triples.ClauseCons

/-!
# Read a signed token on its actual tuple of names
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

variable {J : V} {A : Trial V}

def fitsAt (N c n : V) := c+n ≤ N ∧ IsSemiformula ℒₛₑₜ n c

theorem fitsAt.body (fit : fitsAt N c n) (uc : u < c) (sf : IsSemiformula ℒₛₑₜ (n+1) u) :
    fitsAt N u (n+1) := by
  refine ⟨?_,sf⟩
  rw [add_comm n,← add_assoc]
  exact (add_le_add (lt_iff_succ_le.mp uc) le_rfl).trans fit.1

theorem fitsAt.child (fit : fitsAt N c n) (uc : u < c) (sf : IsSemiformula ℒₛₑₜ n u) :
    fitsAt N u n := ⟨(add_le_add uc.le le_rfl).trans fit.1,sf⟩

theorem fitsAt.legal (fit : fitsAt N c n) (lo : Below s I) :
    Tokens.Legal N s ⟪c,n,I⟫ := by
  simp only [Tokens.Legal,pi₁_pair,pi₂_pair]
  exact ⟨fit.1,fit.2,lo⟩

theorem Below.enlarge (lo : Below s I) (larger : s ≤ k) : Below k I :=
  fun i => (lo i).trans_le larger

def Aligned (D n I J q : V) :=
  tailAt q (width D n) = 0 ∧ ∀ i < width D n, item q i = zget J (zget I i)

theorem Aligned.make (D n : V) (lo : Below s I) (names : Names A s T J) :
    ∃ q, readyAt A D T n q ∧ Aligned D n I J q := by
  let args : Args V s n := ⟨fun _ => I,fun _ i _ => lo i⟩
  obtain ⟨q,ready,read⟩ := args.prepare D names
  exact ⟨q,ready,ready.1.1,read⟩

theorem Aligned.move {g : Word A} (ok : Aligned D n I J q)
    (go : Move A T U g) (maps : Maps A s T J U X g) (lo : Below s I) (ready : readyAt A D T n q) :
    Aligned D n I X ((par A D n).push g (point A.t T 0) (point A.t U 0) q) := by
  refine ⟨(go.tuple ready).1.1,?_⟩
  intro i hi
  rw [par,push_item _ _ _ _ _ hi,ok.2 i hi,maps _ (lo i)]

theorem Aligned.cons (ok : Aligned D n I J q) (j : V) :
    Aligned D (n+1) (prepend j I) J ⟪q,zget J j⟫ := by
  unfold Aligned
  rw [width_next,tail_shift,pi₁_pair,split_all]
  exact ⟨ok.1,fun i hi => by rw [item_shift,pi₁_pair,tl_addr,ok.2 i hi],
    by rw [item_zero,pi₂_pair,hd_addr]⟩

theorem Aligned.copy (ok : Aligned D n I J q) (lo : Below s I)
    (same : ∀ i < s, zget X i = zget J i) : Aligned D n I X q :=
  ⟨ok.1,fun i hi => (ok.2 i hi).trans (same _ (lo i)).symm⟩

open Classical in
def slot (z : V) : V := if z = 0 then 11 else 12

def Chosen (P : V → Prop) (z c n I : V) := P ⟪c,n,I⟫ ↔ z = 0

theorem on_tuple (fit : fitsAt N c n) (lo : Below s I) (al : Aligned D n I J q) (b T z : V) :
    Tokens.sat N s (Tokens.frame D b T J) ⟪⟪c,n,I⟫,z⟫ ↔
      bitAt b (slot z) ⟪c,n,T,q⟫ := by
  have ok := fit.legal lo
  have read (p : V) : Tokens.assignment D J ⟪c,n,I⟫ p ↔ Aligned D n I J p := by
    simp only [Tokens.assignment,pi₁_pair,pi₂_pair,Aligned]
  rw [Tokens.sat_frame,pi₁_pair,pi₂_pair,and_iff_right ok]
  have hit : Tokens.accepts b T ⟪c,n,I⟫ z q ↔ bitAt b (slot z) ⟪c,n,T,q⟫ := by
    by_cases hz : z = 0 <;> simp [Tokens.accepts,slot,hz]
  rw [← hit]
  constructor
  · rintro ⟨p,hp,pos⟩
    have match' := (read _).mp hp
    have eq := unique _ _ _ match'.1 al.1
      (fun i hi => (match'.2 i hi).trans (al.2 i hi).symm)
    rwa [eq] at pos
  exact fun h => ⟨q,(read _).mpr al,h⟩

theorem agreed_bit {P : V → Prop} (fit : fitsAt N c n)
    (lo : Below s I) (al : Aligned D n I J q) (z : V)
    (eq : ∀ x, Tokens.Legal N s x →
      (P x ↔ Tokens.sat N s (Tokens.frame D b T J) ⟪x,0⟫) ∧
      (¬P x ↔ Tokens.sat N s (Tokens.frame D b T J) ⟪x,1⟫)) :
    Chosen P z c n I ↔ bitAt b (slot z) ⟪c,n,T,q⟫ := by
  rw [← on_tuple fit lo al,tag_normal]
  have sides := eq _ (fit.legal lo)
  by_cases hz : z = 0
  · simpa only [Chosen,hz,ite_true,iff_true] using sides.1
  simp only [Chosen,hz,ite_false,iff_false]
  exact sides.2

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
