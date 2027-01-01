module

public import Cardinals.Triples.CutTruthSupport

/-!
# One fixed witness name works at arbitrarily large heights and lengths
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

/-- Copying finitely many names is a PA construction even when j is
nonstandard. The new value only has to work in this trial. -/
theorem extend_values (a j z : M) :
    ∃ b, (∀ i < j, zget b i = zget a i) ∧ zget b j = z := by
  let R (i y : M) := (i = j → y = z) ∧ (i ≠ j → y = zget a i)
  have ar : ℒₒᵣ-relation R := by unfold R; definability
  have ex (i : M) (_ : i < j+1) : ∃ y, R i y := by
    by_cases eq : i = j
    · exact ⟨z,fun _ => rfl,fun h => (h eq).elim⟩
    exact ⟨zget a i,fun h => (eq h).elim,fun _ => rfl⟩
  obtain ⟨b,hb⟩ := array_choice ar ex
  exact ⟨b,fun i hi => (hb i (hi.trans (lt_add_one j))).2 hi.ne,
    (hb j (lt_add_one j)).1 rfl⟩

namespace Book
variable (B : Book M) (g s : M) {P : Test M} {d : ℕ}

theorem retain (copy : ∀ i < j, zget b i = zget a i) (small : p < j)
    (hit : B.holds ⟪w,S,a⟫ p) : B.holds ⟪w,S,b⟫ p := by
  rw [holds_at,readRow] at hit ⊢
  rwa [values_local (a := a) (b := b) (e := π₂ p) _
    (fun k hk => copy _ ((hk.trans (pi₂_le_self p)).trans_lt small))]

/-- The request parameters include an arbitrary lower bound k for the
fresh name. The old finite condition chooses the index before the two
bounds on realizing trials are supplied. -/
theorem witness (hs : (B.schedule g).Open s) (guard : B.row g = ⟨Test.declares,1⟩)
    (child : B.row i = ⟨P,d+1⟩) (hit : B.seen g s P.someValue d e) (k : M) :
    ∃ j, k < j ∧ B.Chosen g s (den g j) ∧ B.Chosen g s ⟪i,j,e⟫ := by
  obtain ⟨u,ready,H,L,localHit⟩ := hit
  let J := B.schedule g
  have dense : ∀ x, J.Open x → Extends u x → ∃ y, J.option ⟪1,k,i,e⟫ x y := by
    intro x op inc
    let j := x+(e+k)+1
    have xj : x < j := le_self_add.trans_lt (lt_add_one _)
    have ej : e < j := (le_self_add.trans le_add_self).trans_lt (lt_add_one _)
    have kj : k < j := (le_add_self.trans le_add_self).trans_lt (lt_add_one _)
    let y := insert (den g j) (insert ⟪i,j,e⟫ x)
    refine ⟨y,fun p hp => mem_bitInsert_iff.mpr (.inr (mem_bitInsert_iff.mpr (.inr hp))),?_,?_⟩
    · intro h l
      obtain ⟨v,cap,old⟩ := op (H+h) (L+l)
      obtain ⟨w,U,a,rfl⟩ := unpack v
      have yes := localHit _ (J.shrink le_self_add le_self_add cap) (fun p hp => old p (inc p hp))
      simp only [pi₁_pair,pi₂_pair] at yes
      obtain ⟨z,present,body⟩ := yes
      obtain ⟨b,copy,fresh⟩ := extend_values a j z
      have room' := less_space (show h ≤ H+h from le_add_self) (show l ≤ L+l from le_add_self)
        ((room_at _ _ _ _ _).mp cap)
      refine ⟨⟪w,U,b⟫,(room_at _ _ _ _ _).mpr room',?_⟩
      intro p hp
      rcases mem_bitInsert_iff.mp hp with rfl | m
      · apply (B.declares_iff g guard).mpr
        rwa [fresh]
      rcases mem_bitInsert_iff.mp m with rfl | m
      · apply (B.read child).mpr
        rwa [values_cons,fresh,values_local (a := a) (b := b) (e := e) d
          (fun _ he => copy _ (he.trans_lt ej))]
      exact B.retain copy ((lt_of_mem m).trans xj) (old _ m)
    change done g ⟪1,k,i,e⟫ x y
    simp only [done,pi₁_pair,pi₂_pair]
    exact ⟨fun bad => (_root_.one_ne_zero bad).elim,fun _ => ⟨j,kj,by simp [y],by simp [y]⟩⟩
  obtain ⟨m,sol⟩ := J.fair hs ready dense
  have take := sol.2 (by simp)
  simp only [pi₁_pair,pi₂_pair] at take
  obtain ⟨j,large,decl,body⟩ := take
  exact ⟨j,large,⟨m+1,decl⟩,⟨m+1,body⟩⟩

theorem some_iff (hs : (B.schedule g).Open s) (guard : B.row g = ⟨Test.declares,1⟩)
    (child : B.Has P (d+1)) (k : M) :
    B.seen g s P.someValue d e ↔
      ∃ j, k < j ∧ B.Chosen g s (den g j) ∧ B.seen g s P (d+1) ⟪j,e⟫ := by
  constructor
  · intro h
    obtain ⟨i,row⟩ := child
    obtain ⟨j,big,decl,body⟩ := B.witness g s hs guard row h k
    exact ⟨j,big,decl,B.of_selected g s row body⟩
  rintro ⟨j,_,decl,body⟩
  have named := B.of_selected g s (e := ⟪j,0⟫) guard decl
  unfold seen at named body ⊢
  refine (named.and body).imp ?_
  intro v hv
  simp only [values_cons,Test.declares,pi₁_pair] at hv
  exact ⟨_,hv.1,hv.2⟩

end Book

end Cardinals.Triples.Selection.CutTruth
end
