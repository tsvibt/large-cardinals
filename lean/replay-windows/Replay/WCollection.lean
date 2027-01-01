module
public import Replay.WInternal

@[expose] public section

/-! Check the two set-theoretic schemes for every assignment and every
predicate of the coded satisfaction table, including nonstandard codes. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Product.Family Host Schemas

variable {X S : Type} [LinearOrder X] {M : Model X S}
  (ι : InitialMap natOps M.ops)
  {v e g r : S} {σ : X → X → X} (F : Frame M v e g r σ) (T : Satisfaction M v e)

/-- Uniform Separation and Collection for the predicates represented
by the satisfaction relation, with the assignment w giving parameters. -/
structure Schemes (v r : S) (σ : X → X → X) : Prop where
  separate : ∀ c w a, ∃ b, ∀ x, relation M r x b ↔
    relation M r x a ∧ slice ι v σ c w x (σ w (ι.embed 1))
  collect : ∀ c w a, (∀ x, relation M r x a → ∃ y, slice ι v σ c w x y) →
    ∃ b, ∀ x, relation M r x a → ∃ y, relation M r y b ∧ slice ι v σ c w x y

include T in
private theorem neg_at (p : Template) (c w : X) :
    truth M v (instanceAt ι c (neg p)) w ↔ ¬ truth M v (instanceAt ι c p) w := by
  rw [neg,instanceAt,T.impl,instanceAt]
  exact ⟨fun h x => T.reject w (h x),fun h x => (h x).elim⟩

include T in
private theorem both_at (p q : Template) (c w : X) :
    truth M v (instanceAt ι c (both p q)) w ↔
      truth M v (instanceAt ι c p) w ∧ truth M v (instanceAt ι c q) w := by
  rw [both,neg_at ι T,instanceAt,T.impl,neg_at ι T]
  tauto

include T in
private theorem equiv_at (p q : Template) (c w : X) :
    truth M v (instanceAt ι c (equiv p q)) w ↔
      (truth M v (instanceAt ι c p) w ↔ truth M v (instanceAt ι c q) w) := by
  rw [equiv,both_at ι T,instanceAt,instanceAt,T.impl,T.impl]
  exact iff_iff_implies_and_implies.symm

include T in
private theorem some_at (i : ℕ) (p : Template) (c w : X) :
    truth M v (instanceAt ι c (someAt i p)) w ↔
      ∃ t, edge M e w (ι.embed i) t ∧ truth M v (instanceAt ι c p) t := by
  simp only [someAt,neg_at ι T,instanceAt,T.all,not_forall,exists_prop,not_not]

include F in
private theorem move {w t u : X} {i : ℕ} (h : close ι w t σ)
    (a : edge M e t (ι.embed i) u) (hi : i ≤ 3) :
    close ι w u σ := by
  intro j h₀ h₁ h₂ h₃
  have ne : j ≠ ι.embed i := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl <;> assumption
  exact ((F.ed _ _ _).mp a _ ne).trans (h _ h₀ h₁ h₂ h₃)

private theorem start (w : X) : close ι w w σ := fun _ _ _ _ _ => rfl

variable (U : Schemes ι v r σ)
include F T U

theorem separation_valid (c w : X) : truth M v (instanceAt ι c separation) w := by
  rw [separation,instanceAt,T.all]
  intro a ha
  obtain ⟨b,hb⟩ := U.separate c w (σ a (ι.embed 2))
  obtain ⟨u,hu,ub⟩ := F.onto a (ι.embed 3) b
  rw [some_at ι T]
  refine ⟨u,hu,?_⟩
  rw [instanceAt,T.all]
  intro t ht
  have ca := move ι F (start ι w) ha (by decide)
  have cu := move ι F ca hu (by decide)
  have ct := move ι F cu ht (by decide)
  rw [equiv_at ι T,both_at ι T,Coded.body ι F T c ct,instanceAt,instanceAt,F.mem,F.mem,
    along ι F ht 3 (by decide),ub,along ι F ht 2 (by decide),along ι F hu 2 (by decide),
    along ι F ht 1 (by decide),along ι F hu 1 (by decide),along ι F ha 1 (by decide)]
  exact hb _

theorem collection_valid (c w : X) : truth M v (instanceAt ι c collection) w := by
  rw [collection,instanceAt,T.all]
  intro a ha
  rw [instanceAt,T.impl,instanceAt,T.all]
  intro hyp
  have ca := move ι F (start ι w) ha (by decide)
  obtain ⟨b,hb⟩ := U.collect c w (σ a (ι.embed 2)) (by
    intro x hx
    obtain ⟨t,ht,tx⟩ := F.onto a (ι.embed 0) x
    have need := hyp t ht
    rw [instanceAt,T.impl,instanceAt,F.mem,tx,along ι F ht 2 (by decide),some_at ι T] at need
    obtain ⟨z,hz,q⟩ := need hx
    have cz := move ι F (move ι F ca ht (by decide)) hz (by decide)
    rw [Coded.body ι F T c cz,along ι F hz 0 (by decide),tx] at q
    exact ⟨_,q⟩)
  obtain ⟨u,hu,ub⟩ := F.onto a (ι.embed 3) b
  rw [some_at ι T]
  refine ⟨u,hu,?_⟩
  rw [instanceAt,T.all]
  intro t ht
  rw [instanceAt,T.impl,instanceAt,F.mem,along ι F ht 2 (by decide),
    along ι F hu 2 (by decide),some_at ι T]
  intro hx
  obtain ⟨y,hy,py⟩ := hb _ hx
  obtain ⟨z,hz,zy⟩ := F.onto t (ι.embed 1) y
  refine ⟨z,hz,?_⟩
  have ct := move ι F (move ι F ca hu (by decide)) ht (by decide)
  have cz := move ι F ct hz (by decide)
  rw [both_at ι T,Coded.body ι F T c cz,instanceAt,F.mem,zy,along ι F hz 3 (by decide),
    along ι F ht 3 (by decide),ub,along ι F hz 0 (by decide)]
  exact ⟨hy,py⟩

end Replay.Refutation.Hilbert.Coded
