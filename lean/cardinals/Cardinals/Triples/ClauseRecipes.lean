module

public import Cardinals.Triples.RawFair

/-!
# Recover the exact signed operations, including their input guards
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

set_option maxHeartbeats 1200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L : Slots t (point t B H)} {E : RankTest L r} {le : r ≤ h}

def Tags (i j : V) := (i = 11 ∧ j = 12) ∨ (i = 12 ∧ j = 11)

theorem Tags.pol (tags : Tags i j) : Polarity i j := by
  rcases tags with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact normal
  exact dual

abbrev enlarged (E : RankTest L r) (le : r ≤ h) (D n : V) :=
  (((allTest E (width D n)).raise le).left L).both ((fresh (domain L (width D n)) E).raise le)

/-- In the quantified clause, Y acts on precisely the old tuple paired
with one label. The body guard reads the qualification of that label. -/
structure Recipes (E : RankTest L r) (le : r ≤ h) (D b : V) : Prop where
  verum : ∀ {n T q}, Fit b qqVerum n → Column t (rankAt b qqVerum) T →
    (domain L (width D n)).valid (point t T 0) q → bitAt b 11 ⟪qqVerum,n,T,q⟫
  falsum : ∀ {n T q}, Fit b qqFalsum n → Column t (rankAt b qqFalsum) T →
    (domain L (width D n)).valid (point t T 0) q → bitAt b 12 ⟪qqFalsum,n,T,q⟫
  binder : ∀ {c n u i j}, Fit b c n → BindBlock b (compile b) c n u i j →
    Tags i j → u < c → IsSemiformula ℒₛₑₜ (n+1) u →
    ∃ (Y : Signs ((domain L (width D n)).prod L) (rankAt b u))
      (ru : rankAt b u ≤ allow b c) (lo : r ≤ allow b c),
      PairAt (compile b) b u (n+1) i j Y ∧ Safe (enlarged E le D n) Y (charge (allow b u)) ∧
      PairAt (compile b) b c n i j ((Y.raise ru).existential ((fresh (domain L (width D n)) E).raise lo))
  binary : ∀ {c n u v i j}, Fit b c n → ConjBlock b (compile b) c n u v i j →
    Tags i j → u < c → v < c → IsSemiformula ℒₛₑₜ n u → IsSemiformula ℒₛₑₜ n v →
    ∃ (Y : Signs (domain L (width D n)) (rankAt b u))
      (Z : Signs (domain L (width D n)) (rankAt b v))
      (ru : rankAt b u ≤ allow b c) (rv : rankAt b v ≤ allow b c),
      PairAt (compile b) b u n i j Y ∧ PairAt (compile b) b v n i j Z ∧
      Safe ((allTest E (width D n)).raise le) Y (charge (allow b u)) ∧
      Safe ((allTest E (width D n)).raise le) Z (charge (allow b v)) ∧
      PairAt (compile b) b c n i j ((Y.raise ru).conj (Z.raise rv))

section
variable {t' : Valid false (graph (world (compile b))) (unit (world (compile b)))
    (carrier (world (compile b)))} {L' : Slots t' (point t' B H)}
    {E' : RankTest L' r} {h' : r ≤ Syntax.height b}
    {F G : Signs (L'.prod L') (1+1)} {R : Comparison L'}

theorem orient_result {Z : Scope t' B H (Syntax.height b)}
    (ok : Result b c n Z) (tags : Tags i j) :
    Oriented b c n i j Z := by
  rcases tags with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok
  exact ok.swap

theorem kit_recipes (A : Kit b D E' h' F G R) : Recipes E' h' D b := by
  constructor
  · intro n T q fit col valid
    have fr : Frame (domain L' (width D n)) (frame b n) := A.ins.domain n fit.depth
    have w := (compiled b).truth (z := ⟪2,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have out := w.pos.load fr (full_data fr (compiled b).1 ⟪2,0⟫)
    simp only [bitAt,pi₁_pair,pi₂_pair]
    exact (out.2.2.2 col valid).mpr rfl
  · intro n T q fit col valid
    have fr : Frame (domain L' (width D n)) (frame b n) := A.ins.domain n fit.depth
    have w := (compiled b).falsehood (z := ⟪3,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have out := w.neg.load fr (full_data fr (compiled b).1 ⟪3,0⟫)
    simp only [bitAt,pi₁_pair,pi₂_pair]
    exact (out.2.2.2 col valid).mpr rfl
  · intro c n u i j fit block tags uc hu
    have child := orient_result (A.ins.correct (fit.body uc) hu) tags
    rw [width_next,scope_next] at child
    obtain ⟨Y,body,safe⟩ := child
    have fr : Frame (domain L' (width D n)) (frame b n) := A.ins.domain n fit.depth
    have fp : Frame (domain L' (width D (n+1))) (frame b (n+1)) :=
      A.ins.domain _ (fit.body uc).depth
    rw [width_next,domain_next] at fp
    have low := A.small.trans (A.ins.room.six fit hu uc)
    have ru := A.ins.room.rank fit.code uc
    exact ⟨Y,ru,low,body,safe,block.eval fr fp (A.one n fit.depth) A.ins.basePoint tags.pol
      (fit.body uc).depth uc ru (A.guard c n fit (fit.body uc).depth low) body⟩
  intro c n u v i j fit block tags uc vc hu hv
  obtain ⟨Y,l,ys⟩ := orient_result (A.ins.correct (fit.child uc) hu) tags
  obtain ⟨Z,rgt,zs⟩ := orient_result (A.ins.correct (fit.child vc) hv) tags
  have ru := A.ins.room.rank fit.code uc
  have rv := A.ins.room.rank fit.code vc
  have fr : Frame (domain L' (width D n)) (frame b n) := A.ins.domain n fit.depth
  exact ⟨Y,Z,ru,rv,l,rgt,ys,zs,block.eval fr A.ins.basePoint tags.pol fit.depth uc vc ru rv l rgt⟩

end

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
