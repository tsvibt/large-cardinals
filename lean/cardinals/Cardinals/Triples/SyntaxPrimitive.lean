module

public import Cardinals.Triples.SyntaxSelect
public import Cardinals.Triples.SyntaxSupply

/-!
# A single primitive qualification at each depth

The provider is indexed by depths, atomic payloads and sign bits.
No compound formula needs its own input. In particular
all binders at a depth share a guard of rank at most six and one product frame.
The compiler pads that same guard to the required parent rank.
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
variable {Z : V → Scope t B H (height b)}
open scoped Cardinals.Triples.Reflection


def share (g : V → V) (z : V) := g (mux (π₁ z) 3 ⟪3,π₁ (π₂ z)⟫ z)

theorem share_def {g : V → V} (dg : ℒₒᵣ-function₁[V] g) : ℒₒᵣ-function₁ (share g) := by
  unfold share
  apply DefinableFunction₁.comp (F := g)
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def UniformData {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {o : Labels (carrier w)} {L : Slots t o} {r : V} (A : RankTest L r) (h v : V) :=
  ∀ j ≤ h, ∀ le : r ≤ j, Data (A.raise le) v

structure Primitives (N : V) (g : V → V) (Z : V → Scope t B H h) : Prop where
  baseColumn : Column t H B
  basePoint : (point t B H).val = base (world p)
  domain : ∀ n ≤ N, Frame (Z n).dom (g ⟪0,n⟫)
  context : ∀ n ≤ N, Data (Z n).ctx (g ⟪2,n⟫)
  atom : ∀ n ≤ N, ∀ k R v, (ℒₛₑₜ).IsRel k R → IsSemitermVec ℒₛₑₜ k n v →
    ⟪k,R,v⟫ ≤ N → ∃ F : Signs (Z n).dom (1+1), Safe (Z n).ctx F (0+1) ∧
      UniformData F.pos h (g ⟪4,n,⟪k,R,v⟫,0⟫) ∧ UniformData F.neg h (g ⟪4,n,⟪k,R,v⟫,1⟫)
  extendScope : ∀ n < N, ∃ (K : Slots t (point t B H))
      (r : V) (E : RankTest ((Z n).dom.prod K) r) (le : r ≤ h),
    r ≤ 1+1+1+1+1+1 ∧
    Z (n+1) = (Z n).enlarge E le ∧ Frame K (g ⟪1,n⟫) ∧ UniformData E h (g ⟪3,n⟫)

variable {N : V} {g : V → V}

/-- A binder has a nonzero body. The schedule pays for the entry at
zero, then for the body, before it reaches this binder. -/
theorem Room.six (room : Room b) (fit : Fit b c n)
    (sf : IsSemiformula ℒₛₑₜ (n+1) u) (uc : u < c) :
    1+1+1+1+1+1 ≤ allow b c := by
  have hu : 0 < u := by
    obtain ⟨v,hv⟩ := successor_code sf
    rw [hv]
    exact zero_le.trans_lt (lt_add_one _)
  have base := (two_le b 0).trans (room.rank (fit.child uc).code hu)
  have step {i j : V} (ij : i ≤ j) : i+1 ≤ 0+1+j := by
    rw [zero_add,add_comm (1 : V) j]
    exact add_le_add_left ij 1
  have five : 1+1+1+1+1 ≤ unary (0+1+allow b u) :=
    add_le_add_left (step (step base)) 1
  have mid : unary (0+1+allow b u) ≤ unary (0+1+allow b u)+(0+1+allow b u) := le_self_add
  exact (add_le_add_left (five.trans mid) 1).trans (room.cost fit.code uc)

theorem Primitives.inputs (a : Primitives N g Z) (bankOk : Packed b N h (share g))
    (rows : Rows b p) : Inputs b Z := by
  have room := bankOk.2.2.1
  have cap : ∀ j, j ≤ limit b → j ≤ N := fun _ hj => hj.trans bankOk.1.le
  refine ⟨rows,a.baseColumn,a.basePoint,room,?_,?_,?_,?_⟩
  · intro m hm
    unfold frame
    rw [bankOk.field zero_le (cap m hm)]
    norm_num [share,mux]
    exact a.domain m (cap m hm)
  · intro m hm
    unfold hold
    rw [bankOk.field ((lt2.trans lt3).trans lt4).le (cap m hm)]
    norm_num [share,mux]
    exact a.context m (cap m hm)
  · intro m k R v c hr hv tag fit
    have small : ⟪k,R,v⟫ ≤ c := by
      rcases tag with rfl | rfl
      · exact (le_pair_right 0 _).trans (lt_add_one _).le
      exact (le_pair_right 1 _).trans (lt_add_one _).le
    have payload := cap _ (small.trans fit.code)
    have depth := cap _ fit.depth
    obtain ⟨F,ok,pos,neg⟩ := a.atom m depth k R v hr hv payload
    refine ⟨F,ok,fun le => ?_⟩
    rw [bankOk.atom depth payload zero_le,bankOk.atom depth payload le_rfl]
    norm_num [share,mux]
    have top := (room.high fit.code).le
    exact ⟨pos _ top le,neg _ top le⟩
  intro m u c sf tag fit
  have uc : u < c := by rcases tag with rfl | rfl <;> simp
  have depth := cap _ fit.depth
  obtain ⟨K,r,E,le,small,ctx,fr,tab⟩ := a.extendScope m (lt_iff_succ_le.mpr (cap _ (fit.body uc).depth))
  have low := small.trans (room.six fit sf uc)
  have high : allow b c ≤ height b := ((lt_add_one (allow b c)).le.trans (lt_add_one _).le).trans (room.high fit.code).le
  refine ⟨K,E.raise low,high,ctx,?_,?_⟩
  · unfold extra
    rw [bankOk.field (((lt1.trans lt2).trans lt3).trans lt4).le depth]
    norm_num [share,mux]
    exact fr
  rw [bankOk.guard depth (cap _ fit.code)]
  norm_num [share,mux]
  exact tab _ high low

theorem compile_all (N : V) :
    ∃ bound, ∀ h : V, bound < h → ∀ g : V → V, (ℒₒᵣ-function₁[V] g) →
      ∃ b : V, limit b = N ∧ height b = h ∧ world (compile b) = g ⟪5,0⟫ ∧
        ∀ (B H : V) (t : Valid false (graph (world (compile b))) (unit (world (compile b)))
          (carrier (world (compile b)))) (Z : V → Scope t B H (height b)),
          Primitives N g Z → Inputs b Z ∧
          ∀ c n, c+n ≤ N → IsSemiformula ℒₛₑₜ n c → Result b c n (Z n) := by
  obtain ⟨bound,build⟩ := supply N
  refine ⟨bound,fun h hi g dg => ?_⟩
  obtain ⟨b,ok⟩ := build h hi (share g) (share_def dg)
  refine ⟨b,ok.1,ok.2.1,?_,?_⟩
  · rw [ok.trial_eq]
    norm_num [share,mux]
  intro B H t Z a
  have inputs := a.inputs ok (compiled b)
  exact ⟨inputs,fun c n fit sf => inputs.correct (fit.trans ok.1.ge) sf⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
