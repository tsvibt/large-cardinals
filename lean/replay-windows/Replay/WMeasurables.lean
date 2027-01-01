module
public import Replay.WMeasure

@[expose] public section

/-! Measurables cofinal in a Woodin. Choosing the singleton of the
requested lower bound as the predicate forces the critical point to
exceed that bound. This works for each internal index in omega. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {A k a t u v m j d b : D}

theorem Segment.above_singleton {φ : Points R u → Points R m}
    (S : Segment R A k a t u v m j φ) (Z : Sets.Axioms R)
    (single : Unordered R b b A) (ba : R b a) (od : Ordinal R d)
    (kd : R k d) (ad : R a d) : R b k := by
  have bd := od.1 _ ad _ ba
  have bv := (S.strength.ordinals Z (od.mem bd)).mpr ba
  have hA := (single b).mpr (.inl rfl)
  let p : Points R u := ⟨A,S.parameter⟩
  let q : Points R u := ⟨b,S.source.transitive Z _ S.parameter _ hA⟩
  let z : Points R m := ⟨b,S.contains _ bv⟩
  let c : Points R u := ⟨k,S.critical⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then p else q
  have h := S.elementary (allP (fun x => imp (mem x 0) (eqv x 1)) 2) σ
  simp (disch := omega) only [allP_eval,imp_eval,mem_eval,eqv_eval,assign_same,assign_lt] at h
  have unique : ∀ x : Points R u, R x.val A → x = q := by
    intro x hx
    exact Subtype.ext (((single _).mp hx).elim id id)
  have hz : z = φ q := h.mp unique z ((S.agreement b bv).mp hA)
  have eb : (φ q).val = b := congrArg Subtype.val hz.symm
  have lt : R b (φ c).val := S.image_ordinal.1 _ S.above _ ba
  rcases (od.2 _ bd).2 _ kd with bk|e|kb
  · exact bk
  · have same : q = c := Subtype.ext e
    rw [same] at eb
    rw [eb] at lt
    exact (mem_irrefl Z b lt).elim
  have gt := (S.maps_mem c q).mp kb
  rw [eb] at gt
  exact (mem_irrefl Z _ (S.image_ordinal.1 _ lt _ gt)).elim

theorem Woodin.measurable_above (w : Woodin R d) (Z : Sets.Axioms R) (bd : R b d) :
    ∃ k, R b k ∧ R k d ∧ Measurable R k := by
  obtain ⟨l,ld,_⟩ := w.2.2.2
  obtain ⟨o,ho,od⟩ := w.2.2.1
  obtain ⟨A,e⟩ := Z.pairing b b
  have bl := (ld.ordinals Z (ld.1.mem bd)).mpr bd
  have sub : SubsetOf R A l := by
    intro x hx
    rcases (e _).mp hx with rfl|rfl <;> exact bl
  obtain ⟨k,kd,card,_,high,_,segments⟩ := w.segments Z ld sub
  obtain ⟨a,t,ad,_,ba,st,u,v,m,j,φ,S⟩ := segments b bd
  exact ⟨k,S.above_singleton Z e ba ld.1 kd ad,kd,card,⟨o,ho,high o ho od⟩,
    S.measure Z w.2.1 kd ld st.self⟩

/-- The same internally coded sequence supplies the lower Woodins for
each bound. There is a measurable strictly above even its last entry. -/
theorem resources [Nonempty D] (h : Models R omegaAxioms) :
    ∃ o f, Omega R o ∧ Sequence R o f ∧
      ∀ i, R i o → ∃ k, Measurable R k ∧
        ∀ j, R j i ∨ j = i → ∃ a, App R f j a ∧ Woodin R a ∧ R a k := by
  have Z := ((omega_models R).mp h).1
  obtain ⟨o,f,ho,hf,step⟩ := omega_pair R h
  refine ⟨o,f,ho,hf,fun i hi => ?_⟩
  obtain ⟨a,b,ha,wa,ab,wb⟩ := step i hi
  obtain ⟨k,ak,_,mk⟩ := wb.measurable_above Z ab
  refine ⟨k,mk,fun j hj => ?_⟩
  rcases hj with ji|rfl
  · obtain ⟨x,hx,_⟩ := hf.1.2 j (ho.1.1.1 _ hi _ ji)
    exact ⟨x,hx,hf.2.2 j x hx,mk.1.1.1 _ ak _ (hf.2.1 _ _ ji _ hx _ ha)⟩
  exact ⟨a,ha,wa,ak⟩

end Replay.Refutation.Hilbert.W
