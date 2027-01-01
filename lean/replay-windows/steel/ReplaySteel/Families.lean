module
public import ReplaySteel.Limits

@[expose] public section

/-! Internal analogue of Replay.Upper.ready. Tail moves now range over
families of finite words, one per horizon. Test recurrence on the limit of
the actual clipped outputs. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {U : V}

def families (V : Type u) [L.Structure V] [IsZFC V] : V :=
  bigU omega fun k => repl (funcs omega (states k)) fun q => opair k q

theorem starts_mem {x y : V} (hx : x ∈ words V) (hy : y ∈ words V) :
    starts x y ∈ funcs omega (states (∅ : V)) := by
  rw [words,mem_sep] at hx hy
  unfold starts
  refine mem_funcs.2 ((isFn_lam _).isFunc fun n hn => ?_)
  rw [app_lam hn]
  exact start_mem ((mem_funcs.1 hx.1).app_mem hn) ((mem_funcs.1 hy.1).app_mem hn)

theorem pushes_mem {k q z : V} (hk : k ∈ (omega : V)) (hq : q ∈ funcs omega (states k))
    (hz : z ∈ words V) : pushes q z ∈ funcs omega (states (succ k)) := by
  rw [words,mem_sep] at hz
  unfold pushes
  refine mem_funcs.2 ((isFn_lam _).isFunc fun n hn => ?_)
  rw [app_lam hn]
  exact push_mem hk ((mem_funcs.1 hq).app_mem hn) ((mem_funcs.1 hz.1).app_mem hn)

def familyMove (_ S : V) : V := sep (families V) fun t =>
  (pfst t ∈ (evs : V) ∧ ∃ z, z ∈ words V ∧ opair (succ (pfst t)) (pushes (psnd t) z) ∈ S) ∨
  (pfst t ∉ (evs : V) ∧ ∀ z, z ∈ words V → opair (succ (pfst t)) (pushes (psnd t) z) ∈ S)

def familyGame (U F i : V) : V :=
  natRec (sep (families V) fun t => Often (limit U (outputs F (psnd t)))) familyMove i

theorem family_mem {k q : V} (hk : k ∈ (omega : V)) (hq : q ∈ funcs omega (states k)) :
    opair k q ∈ families V := by
  rw [families,mem_bigU]
  exact ⟨k,hk,mem_repl_of_mem hq⟩

theorem family_step {k q i F : V} (hk : k ∈ (omega : V)) (hq : q ∈ funcs omega (states k))
    (hi : i ∈ (omega : V)) :
    opair k q ∈ familyGame U F (succ i) ↔
    (k ∈ (evs : V) ∧ ∃ z, z ∈ words V ∧ opair (succ k) (pushes q z) ∈ familyGame U F i) ∨
    (k ∉ (evs : V) ∧ ∀ z, z ∈ words V → opair (succ k) (pushes q z) ∈ familyGame U F i) := by
  rw [familyGame,natRec_succ (H := familyMove) (by unfold familyMove; prove_def) hi,
    familyMove,mem_sep,and_iff_right (family_mem hk hq),pfst_opair,psnd_opair]
  rfl

theorem family_iff (h : Free U) (F : V) {i : V} (hi : i ∈ (omega : V)) :
    ∀ k q p, k ∈ (omega : V) → q ∈ funcs omega (states k) → p ∈ states k → Tracks U q p →
      (opair k q ∈ familyGame U F i ↔ opair k p ∈ binary (tableLimit U F) i) := by
  refine omega_induction (P := fun j => ∀ k q p, k ∈ (omega : V) →
    q ∈ funcs omega (states k) → p ∈ states k → Tracks U q p →
    (opair k q ∈ familyGame U F j ↔ opair k p ∈ binary (tableLimit U F) j))
    (by unfold familyGame familyMove; prove_def) ?_ ?_ hi
  · intro k q p hk hq hp t
    rw [familyGame,natRec_empty (H := familyMove) (by unfold familyMove; prove_def),
      mem_sep,and_iff_right (family_mem hk hq),psnd_opair,output_limit h F t,binary_zero hk hp]
  intro j hj ih k q p hk hq hp t
  have next (z : V) (hz : z ∈ words V) :=
    ih _ _ _ (succ_mem_omega hk) (pushes_mem hk hq hz)
      (push_mem hk hp (limit_mem U z)) (tracks_push h t z)
  rw [family_step hk hq hj,binary_step hk hp hj]
  constructor
  · rintro (⟨e,z,hz,r⟩ | ⟨e,r⟩)
    · exact .inl ⟨e,_,limit_mem U z,(next z hz).1 r⟩
    refine .inr ⟨e,fun a ha => ?_⟩
    obtain ⟨z,hz,rfl⟩ := limit_onto h ha
    exact (next z hz).1 (r z hz)
  · rintro (⟨e,a,ha,r⟩ | ⟨e,r⟩)
    · obtain ⟨z,hz,rfl⟩ := limit_onto h ha
      exact .inl ⟨e,z,hz,(next z hz).2 r⟩
    exact .inr ⟨e,fun z hz => (next z hz).2 (r _ (limit_mem U z))⟩

theorem family_payoff (h : Free U) (F : V) {d x y : V} (hd : d ∈ (omega : V))
    (hx : x ∈ words V) (hy : y ∈ words V) :
    opair ∅ (starts x y) ∈ familyGame U F d ↔
      payoff (tableLimit U F) d (limit U x) (limit U y) :=
  family_iff h F hd _ _ _ empty_mem_omega (starts_mem hx hy)
    (start_mem (limit_mem U x) (limit_mem U y)) (tracks_start h x y)

/-- A single policy works by restriction for any family of public plays.
This is an alternating assertion on limit outputs, before inspections. -/
theorem ready {f d : V} (hf : WoodinSequence f) (h : Free U) (hd : d ∈ (omega : V)) (F : V) :
    (∃ σ, σ ⊆ entries ∅ omega ∧ ∀ y, y ∈ words V →
      opair ∅ (starts (responses ∅ σ y) y) ∈ familyGame U F d) ∨
    (∃ σ, σ ⊆ entries (succ ∅) omega ∧ ∀ x, x ∈ words V →
      opair ∅ (starts x (responses (succ ∅) σ x)) ∉ familyGame U F d) := by
  rcases binary_causal hf hd (tableLimit U F) with ⟨σ,hs,win⟩ | ⟨σ,hs,win⟩
  · refine .inl ⟨σ,hs,fun y hy => ?_⟩
    rw [family_payoff h F hd (responses_mem _ _ _) hy,reply_limit h]
    exact win _ (limit_mem U y)
  · refine .inr ⟨σ,hs,fun x hx => ?_⟩
    rw [family_payoff h F hd hx (responses_mem _ _ _),reply_limit h]
    exact win _ (limit_mem U x)

end
end ReplaySteel.Internal
