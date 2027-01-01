module

public import Cardinals.Triples.RecordBoundary

/-!
# Storage capacity for both signed tables

The inputs of a stored entry occur earlier than the proposed top.
Their codes therefore fit even before the header has an index.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

theorem decompose (i : V) :
    ∃ j r s u v, i = ⟪j,r,s,u,v⟫ := by
  refine ⟨π₁ i,π₁ (π₂ i),π₁ (π₂ (π₂ i)),π₁ (π₂ (π₂ (π₂ i))),π₂ (π₂ (π₂ (π₂ i))),?_⟩
  simp only [pair_unpair]

theorem earlier (fields : M.Fields) (ok : M.src.ok x p)
    (hu : (pool t k B H hb d h).valid w x u)
    (below : ¬leq w (boundary (M.template x p)) (π₁ u)) :
    ⟪x,u⟫ ∈ (pool t k B H hb d h).prior w x (M.template x p) := by
  have legal : Legal w (key ⟪x,M.template x p⟫) := by
    simp only [Legal,key,pi₁_pair,pi₂_pair]
    exact M.legal ok
  refine ((pool t k B H hb d h).prior_iff t legal ?_).mpr hu
  simp only [Earlier,key,pi₁_pair,pi₂_pair]
  have hx := (M.legal ok).1
  have selfLe := (t.2.1 _ hx).2.2
  have mem := (((pool t k B H hb d h).valid_iff _ _ _).mp hu).2.1
  exact .inr ⟨⟨selfLe,selfLe⟩,fun lo => below (before_trans t (fields.address _ _ ok)
    (M.legal ok).2 mem (M.boundary_le fields ok) lo)⟩

theorem table_bound (fields : M.Fields) (ok : M.src.ok x p) {i : V}
    (tag : π₁ i = 2 ∨ π₁ i = 3) (hit : i ∈ data (M.template x p)) :
    i ≤ cap (size w ((pool t k B H hb d h).prior w x (M.template x p))) := by
  obtain ⟨j,r,s,u,v,rfl⟩ := decompose i
  rw [pi₁_pair] at tag
  obtain ⟨hr,hs,hu,hv,low⟩ := fields.support _ _ ok j r s u v tag hit
  simp only [Outside,pi₁_pair,pi₂_pair] at low
  have left := M.earlier fields ok hu (fun eq => low (.inl eq))
  have right := M.earlier fields ok hv (fun eq => low (.inr eq))
  let A := (pool t k B H hb d h).prior w x (M.template x p)
  have car : carrier w ≤ size w A := le_self_add.trans le_self_add
  have tab : A ≤ size w A := by
    unfold size
    rw [add_comm (carrier w) (A + reserveSpine w)]
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have small : j ≤ 3 := tag.elim (fun e => e.le.trans Syntax.lt2.le) (fun e => e.le)
  have three : (3 : V) ≤ 16 := by
    rw [show (16 : V) = 3+13 by norm_num]
    exact le_self_add
  have tags : (16 : V) ≤ size w A := by unfold size; rw [add_comm]; exact le_self_add
  exact pair_le_pair (small.trans (three.trans tags))
    (pair_le_pair ((lt_of_mem hr).le.trans car)
      (pair_le_pair ((lt_of_mem hs).le.trans car)
        (pair_le_pair ((lt_of_mem_rng left).le.trans tab) ((lt_of_mem_rng right).le.trans tab))))

theorem large_tag {i : V} (big : 2 ≤ i) : (i = 2 ∨ i = 3) ∨ 4 ≤ i := by
  rcases big.eq_or_lt with eq|lt
  · exact .inl (.inl eq.symm)
  have three : (3 : V) ≤ i := by
    rw [show (3 : V) = 2+1 by norm_num]
    exact lt_iff_succ_le.mp lt
  rcases three.eq_or_lt with eq|lt
  · exact .inl (.inr eq.symm)
  right
  rw [show (4 : V) = 3+1 by norm_num]
  exact lt_iff_succ_le.mp lt

theorem fits (fields : M.Fields) (ok : M.src.ok x p) (e : M.Shows x p a) :
    ∀ i ∈ data a, i ≤ cap (size w ((pool t k B H hb d h).prior w x a)) := by
  have eq : (pool t k B H hb d h).prior w x a =
      (pool t k B H hb d h).prior w x (M.template x p) := by
    simp only [LabelsPA.Filter.prior,LabelsPA.rank,key,pi₁_pair,pi₂_pair,(M.split e).1]
  rw [eq,(M.split e).2]
  let A := (pool t k B H hb d h).prior w x (M.template x p)
  have tag : (1 : V) ≤ size w A := by
    unfold size
    rw [add_comm,show (16 : V) = 1+15 by norm_num]
    exact le_self_add.trans le_self_add
  intro i hi
  rcases (M.written _ _ _).mp hi with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨lo,data'⟩
  · exact pair_le_pair zero_le zero_le
  · exact pair_le_pair tag zero_le
  rw [← M.obs] at data'
  exact (large_tag lo).elim (fun side => M.table_bound fields ok side data')
    (fun high => fields.metadata _ _ ok _ high data')

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
