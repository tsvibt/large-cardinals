module
public import Replay.WEmbedSound
public import Replay.WRankLaws

@[expose] public section

/-! In the actual set theory under consideration, the two tuple
constructions needed for preservation follow from the axioms.
Collection bounds the constant graph. Separation removes one entry
before insertion of a new pair. No external powerset is used. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

variable {D : Type} {R : D → D → Prop} {j a b o s i x : D}

private theorem constant_graph (Z : Sets.Axioms R) (hx : R x a) (o : D) :
    ∃ s, FunTo R s o a ∧ ∀ i, R i o → App R s i x := by
  let σ := fun _ : ℕ => x
  have pc (i z : D) : (pair 0 2 1 3).eval R (assign (assign σ 0 i) 1 z) ↔ Pair R i x z := by
    rw [pair_eval R _ (by decide) (by decide) (by decide)]
    rfl
  obtain ⟨g,hg⟩ := Z.collect (pair 0 2 1 3) σ o (by
    intro i _
    obtain ⟨z,hz⟩ := pair_exists Z i x
    exact ⟨z,(pc _ _).mpr hz⟩)
  let check := exP fun i => conj (mem i 1) (pair i 2 0)
  let τ := fun l : ℕ => if l = 1 then o else x
  obtain ⟨f,hf⟩ := Z.separate (check 3) τ g
  have ef (z : D) : R z f ↔ R z g ∧ ∃ i, R i o ∧ Pair R i x z := by
    rw [hf]
    simp (disch := omega) only [check,exP_eval,conj_eval,mem_eval,pair_eval,assign_lt,assign_same]
    rfl
  have tot (i : D) (hi : R i o) : App R f i x := by
    obtain ⟨z,hz,h⟩ := hg i hi
    exact ⟨z,(ef z).mpr ⟨hz,i,hi,(pc _ _).mp h⟩,(pc _ _).mp h⟩
  have value (i y : D) (h : App R f i y) : y = x := by
    obtain ⟨z,hz,h⟩ := h
    obtain ⟨k,_,p⟩ := ((ef z).mp hz).2
    exact (h.inj p).2
  refine ⟨f,⟨⟨?_,fun i hi => ⟨x,tot _ hi,fun y h => value i y h⟩⟩,?_⟩,tot⟩
  · intro z hz
    obtain ⟨i,hi,p⟩ := ((ef z).mp hz).2
    exact ⟨i,hi,x,p⟩
  exact fun i y h => (value i y h).symm ▸ hx

private theorem insert (Z : Sets.Axioms R) (x s : D) :
    ∃ t, ∀ z, R z t ↔ R z s ∨ z = x := by
  obtain ⟨u,hu⟩ := Z.pairing x x
  obtain ⟨p,hp⟩ := Z.pairing s u
  obtain ⟨t,ht⟩ := Z.union p
  refine ⟨t,fun z => (ht z).trans ?_⟩
  simp only [hp]
  constructor
  · rintro ⟨_,rfl|rfl,h⟩
    · exact .inl h
    exact .inr (((hu z).mp h).elim id id)
  rintro (h|rfl)
  · exact ⟨_,.inl rfl,h⟩
  exact ⟨_,.inr rfl,(hu _).mpr (.inl rfl)⟩

private theorem change_graph (Z : Sets.Axioms R) (hs : FunTo R s o a)
    (hi : R i o) (hx : R x a) :
    ∃ t, FunTo R t o a ∧ Cyl.Away R o s t i ∧ App R t i x := by
  let remove := neg (exP fun y => pair 1 y 0)
  obtain ⟨g,hg⟩ := Z.separate (remove 2) (fun _ => i) s
  obtain ⟨p,hp⟩ := pair_exists Z i x
  obtain ⟨t,ht⟩ := insert Z p g
  have et (z : D) : R z t ↔ (R z s ∧ ¬ ∃ y, Pair R i y z) ∨ z = p := by
    rw [ht,hg]
    simp (disch := omega) only [remove,neg_eval,exP_eval,pair_eval,assign_lt,assign_same]
    rfl
  have ei : App R t i x := ⟨p,(et _).mpr (.inr rfl),hp⟩
  have e (k y : D) (h : App R t k y) :
      (k ≠ i ∧ App R s k y) ∨ (k = i ∧ y = x) := by
    obtain ⟨z,hz,q⟩ := h
    rcases (et z).mp hz with ⟨hz,hno⟩|rfl
    · exact .inl ⟨fun eq => hno ⟨y,eq ▸ q⟩,z,hz,q⟩
    exact .inr (q.inj hp)
  have away : Cyl.Away R o s t i := by
    rintro k _ hne y ⟨z,hz,q⟩
    exact ⟨z,(et z).mpr (.inl ⟨hz,fun ⟨_,r⟩ => hne (q.inj r).1⟩),q⟩
  refine ⟨t,⟨⟨?_,?_⟩,?_⟩,away,ei⟩
  · intro z hz
    rcases (et z).mp hz with ⟨h,_⟩|rfl
    · exact hs.1.1 z h
    exact ⟨i,hi,x,hp⟩
  · intro k hk
    by_cases hki : k = i
    · subst k
      exact ⟨x,ei,fun y h => ((e i y h).resolve_left (fun h => h.1 rfl)).2⟩
    obtain ⟨y,hy,un⟩ := hs.1.2 _ hk
    exact ⟨y,away _ hk hki _ hy,fun z hz =>
      un _ ((e k z hz).resolve_right (fun h => hki h.1)).2⟩
  intro k y hy
  rcases e _ _ hy with ⟨_,h⟩|⟨_,rfl⟩
  · exact hs.2 _ _ h
  exact hx

theorem Cyl.Patches.of_axioms (Z : Sets.Axioms R) (o a : D) : Cyl.Patches R o a :=
  ⟨fun _ h => constant_graph Z h o,fun _ hs _ hi _ hx => change_graph Z hs hi hx⟩

/-- This applies even in an externally ill-founded, non-omega-standard
model of the axioms. The formula and its finitely many parameters are
arbitrary standard external data. -/
theorem Elementary.preserves_of_axioms (h : Elementary R j a b) (Z : Sets.Axioms R)
    (f : Form) (σ : ℕ → Points R a) :
    f.eval (induced R a) σ ↔ f.eval (induced R b) (h.1.atPoint ∘ σ) :=
  h.preserves (mem_irrefl Z) (fun w _ => Cyl.Patches.of_axioms Z w a)
    (fun w _ => Cyl.Patches.of_axioms Z w b) f σ

end Replay.Refutation.Hilbert.W
