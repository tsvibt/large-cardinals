module

public import Cardinals.Triples.SyntaxAllowances
public import Cardinals.Triples.SyntaxGates
public import Cardinals.Triples.SyntaxLayout

/-!
# Packing the primitive inputs

One bounded bit table for an atom suffices for every permitted
padding of its rank, including both polarities of the relation.
The numeric bank can be built from any arithmetic field provider.
The height threshold depends only on the requested syntax cutoff.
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
    {o : Labels (carrier (world p))} {L K : Slots t o}
    {A C : RankTest L r}


theorem pack_all (A : RankTest L r) (fr : Frame L d) (h : V) :
    ∃ v, ∀ j ≤ h, ∀ le : r ≤ j, Data (A.raise le) v := by
  have := A.defined
  have ar : ℒₒᵣ-predicate[V] (fun v => A.holds (π₁ v) (π₂ v)) := by
    apply DefinableRel.comp (P := A.holds)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨v,hv⟩ := finite_part ar (⟪under (⟪h,carrier (world p)⟫+1),π₁ d⟫+1)
  refine ⟨v,fun j jh _ S u clean _ hu => ?_⟩
  have grow : under (⟪j,carrier (world p)⟫+1) ≤ under (⟪h,carrier (world p)⟫+1) := by
    apply below_bound
    exact fun _ hx => (lt_succ_iff_le.mp (mem_under_iff.mp hx)).trans (pair_le_pair jh le_rfl)
  rw [hv,pi₁_pair,pi₂_pair]
  exact and_iff_right (lt_succ_iff_le.mpr (pair_le_pair ((clean_le clean).trans grow)
    (lt_of_mem_rng ((fr.valid _ _).mpr hu)).le))

def capacity (N : V) := ⟪(5 : V),N,N,1⟫

def Packed (b N h : V) (g : V → V) :=
  limit b = N ∧ height b = h ∧ Room b ∧ ∀ i ≤ capacity N,
    zget (π₂ (π₂ (π₂ b))) i = g i

theorem supply (N : V) : ∃ H, ∀ h : V, H < h →
    ∀ g : V → V, (ℒₒᵣ-function₁[V] g) → ∃ b, Packed b N h g := by
  obtain ⟨Y,H,s⟩ := schedule_exists N
  refine ⟨H,fun h high g dg => ?_⟩
  have ar : ℒₒᵣ-relation[V] (fun i z => z = g i) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := g); infer_instance
  obtain ⟨R,hR⟩ := array_choice (n := capacity N+1) ar (fun _ _ => ⟨_,rfl⟩)
  refine ⟨⟪N,Y,h,R⟫,?_,?_,?_,?_⟩
  · simp only [limit,pi₁_pair]
  · simp only [height,pi₁_pair,pi₂_pair]
  · simpa only [Room,limit,height,pi₁_pair,pi₂_pair] using s h high
  intro i hi
  simp only [pi₂_pair]
  exact hR i (le_iff_lt_succ.mp hi)

variable {N : V} {g : V → V}

theorem Packed.trial_eq (a : Packed b N h g) : world (compile b) = g ⟪5,0⟫ :=
  (compiled b).1.trans (a.2.2.2 _ (pair_le_pair le_rfl zero_le))

theorem Packed.field (a : Packed b N h g) (hi : i ≤ 5) (hn : n ≤ N) :
    bank b i n = g ⟪i,n⟫ :=
  a.2.2.2 _ (pair_le_pair hi (hn.trans (le_pair_left _ _)))

theorem Packed.guard (a : Packed b N h g) (hn : n ≤ N) (hc : c ≤ N) :
    guardAt b n c = g ⟪3,n,c⟫ :=
  a.2.2.2 _ (pair_le_pair (lt3.trans lt4).le
    (pair_le_pair hn (hc.trans (le_pair_left _ _))))

theorem Packed.atom (a : Packed b N h g) (hn : n ≤ N) (hv : v ≤ N) (hj : j ≤ 1) :
    atomAt b n v j = g ⟪4,n,v,j⟫ :=
  a.2.2.2 _ (pair_le_pair lt4.le (pair_le_pair hn (pair_le_pair hv hj)))

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
