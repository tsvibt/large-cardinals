module
public import ReplaySteel.Sequence
public import SetModel.Determinacy.Lipschitz

@[expose] public section

/-! Projectivity and determinacy for an internally finite sequence of real
quantifiers over a recurring prefix test. No external fullness is used. -/

open FirstOrder FirstOrder.Language SetModel
open DerivedModel (IsProj exRl)
namespace ReplaySteel.Internal
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The hit positions are unbounded. A mark at length j depends on the
first j moves of the joint real. -/
def recurring (T : V) : V :=
  sep (Rl V) fun x => ∀ i, i ∈ (omega : V) →
    ∃ j, j ∈ (omega : V) ∧ i ∈ j ∧ rst x j ∈ T

/-- The first digit of the auxiliary real bounds all hits. -/
def quiet (T z : V) : Prop :=
  ∀ j, j ∈ (omega : V) → app (odd z) ∅ ∈ j → rst (evn z) j ∉ T

def stopped (T : V) : V := sep (Rl V) (quiet T)

theorem mem_stopped {T z : V} : z ∈ stopped T ↔ z ∈ Rl V ∧ quiet T z :=
  mem_sep (by unfold quiet; prove_def)

theorem stopped_projective (T : V) : IsProj (stopped T) := by
  let S := sep (FinSeq (omega : V)) fun s =>
    ∃ z, z ∈ stopped T ∧ rst z (dom s) = s
  have prefix_iff (x : V) (hx : x ∈ Rl V) (n : V) (hn : n ∈ (omega : V)) :
      rst x n ∈ S ↔ ∃ z, z ∈ stopped T ∧ rst z n = rst x n := by
    unfold S
    rw [mem_sep,and_iff_right ((mem_Rl.1 hx).rst_mem_FinSeq hn),
      ((mem_Rl.1 hx).rst (mem_omega_subset hn)).dom_eq]
  have eq : stopped T = sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → rst x n ∈ S) := by
    apply SetModel.ext
    intro x
    rw [mem_stopped,mem_sep]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun n hn => (prefix_iff x hx n hn).2 ⟨x,mem_stopped.2 ⟨hx,h⟩,rfl⟩⟩
    rintro ⟨hx,hs⟩
    refine ⟨hx,fun j hj hj' => ?_⟩
    have hd := dbl_mem hj
    obtain ⟨z,hz,he⟩ := (prefix_iff x hx _ hd).1 (hs _ hd)
    obtain ⟨hzr,hq⟩ := mem_stopped.1 hz
    have same (k : V) (hk : k ∈ dbl j) : app z k = app x k := by
      rw [← (mem_Rl.1 hzr).app_rst (mem_omega_subset hd) hk,he,
        (mem_Rl.1 hx).app_rst (mem_omega_subset hd) hk]
    have zero : (∅ : V) ∈ j :=
      isOrd_empty.mem_of_subset_of_mem (isOrd_of_mem_omega hj)
        (fun a ha => (notMem_empty a ha).elim) hj'
    have bound : app (odd z) ∅ = app (odd x) ∅ := by
      rw [app_odd empty_mem_omega,app_odd empty_mem_omega,same _ (dbl_lt hj _ zero)]
    have left : rst (evn z) j = rst (evn x) j := by
      have f := mem_Rl.1 (evn_mem hzr)
      have g := mem_Rl.1 (evn_mem hx)
      have sub := mem_omega_subset hj
      apply (f.rst sub).ext (g.rst sub)
      intro k hk
      rw [f.app_rst sub hk,g.app_rst sub hk,app_evn (sub k hk),app_evn (sub k hk),
        same _ (dbl_lt' hj hk)]
    rw [← left]
    exact hq j hj (bound.symm ▸ hj')
  intro C c _ _
  rw [eq]
  exact c S

theorem recurring_eq (T : V) : recurring T = Rl V \ exRl (stopped T) := by
  apply SetModel.ext
  intro x
  rw [recurring,mem_sep,mem_sdiff,DerivedModel.exRl,mem_sep]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro ⟨-,y,hy,hz⟩
    have q := (mem_stopped.1 hz).2
    unfold quiet at q
    rw [evn_jn hx hy,odd_jn hx hy] at q
    obtain ⟨j,hj,hi,hh⟩ := h _ ((mem_Rl.1 hy).app_mem empty_mem_omega)
    exact q _ hj hi hh
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun i hi => ?_⟩
    by_contra none
    let y := lam omega (fun _ : V => i)
    have val (k : V) (hk : k ∈ (omega : V)) : app y k = i :=
      app_lam (F := fun _ : V => i) hk
    have hy : y ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
      rw [val k hk]; exact hi)
    apply h
    refine ⟨hx,y,hy,mem_stopped.2 ⟨jn_mem hx hy,?_⟩⟩
    unfold quiet
    rw [evn_jn hx hy,odd_jn hx hy,val _ empty_mem_omega]
    exact fun j hj hij hh => none ⟨j,hj,hij,hh⟩

theorem recurring_projective (T : V) : IsProj (recurring T) := by
  rw [recurring_eq]
  exact fun C c n p => n _ (p _ (stopped_projective T C c n p))

/-- Quantifiers are indexed from the inside out. E specifies the existential steps. -/
def quantify (E i A : V) : V :=
  sep (Rl V) fun x => (i ∈ E ∧ ∃ y, y ∈ Rl V ∧ jn x y ∈ A) ∨
    (i ∉ E ∧ ∀ y, y ∈ Rl V → jn x y ∈ A)

theorem existential {E i A : V} (hi : i ∈ E) : quantify E i A = exRl A := by
  apply SetModel.ext
  intro x
  rw [quantify,mem_sep,DerivedModel.exRl,mem_sep]
  simp only [hi,not_true_eq_false,false_and,or_false,true_and]

theorem universal {E i A : V} (hi : i ∉ E) :
    quantify E i A = Rl V \ exRl (Rl V \ A) := by
  apply SetModel.ext
  intro x
  rw [quantify,mem_sep,mem_sdiff,DerivedModel.exRl,mem_sep]
  constructor
  · rintro ⟨hx,⟨h,_⟩ | ⟨-,all⟩⟩
    · exact (hi h).elim
    · exact ⟨hx,fun ⟨_,y,hy,h⟩ => (mem_sdiff.1 h).2 (all y hy)⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,.inr ⟨hi,fun y hy => ?_⟩⟩
    by_contra hn
    exact h ⟨hx,y,hy,mem_sdiff.2 ⟨jn_mem hx hy,hn⟩⟩

def levels (T E d : V) : V := natRec (recurring T) (quantify E) d

theorem levels_zero (T E : V) : levels T E ∅ = recurring T :=
  natRec_empty (H := quantify E) (by unfold quantify; prove_def)

theorem levels_step (T E : V) {i : V} (hi : i ∈ (omega : V)) :
    levels T E (succ i) = quantify E i (levels T E i) :=
  natRec_succ (H := quantify E) (by unfold quantify; prove_def) hi

/-- Induction belongs to the model. Membership in a candidate pointclass C
is definable even when the depth is nonstandard. -/
theorem levels_projective (T E : V) {d : V} (hd : d ∈ (omega : V)) :
    IsProj (levels T E d) := by
  intro C c n p
  refine omega_induction (P := fun i => levels T E i ∈ C)
    (by unfold levels quantify; prove_def) ?_ ?_ hd
  · rw [levels_zero]
    exact recurring_projective T C c n p
  · intro i hi ih
    rw [levels_step T E hi]
    by_cases e : i ∈ E
    · rw [existential e]
      exact p _ ih
    · rw [universal e]
      exact n _ (p _ (n _ ih))

theorem determined {f : V} (hf : WoodinSequence f) (T E : V)
    {d : V} (hd : d ∈ (omega : V)) : IsDet omega evs (levels T E d) :=
  hf.internal_PD _ (levels_projective T E hd)

/-- Causality at the model's own natural numbers, with no translation to
external streams or assumption about the model's subsets of ω. -/
theorem causal {f : V} (hf : WoodinSequence f) (T E : V)
    {d : V} (hd : d ∈ (omega : V)) :
    (∃ g, IsContr g ∧ ∀ y, y ∈ Rl V → jn (app g y) y ∈ levels T E d) ∨
    ∃ g, IsLip g ∧ ∀ x, x ∈ Rl V → jn x (app g x) ∉ levels T E d :=
  (determined hf T E hd).lip

end
end ReplaySteel.Internal
