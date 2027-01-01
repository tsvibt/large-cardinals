module

public import Cardinals.Triples.TreeComparison
public import Cardinals.Triples.UltraHereditary

/-!
# Absoluteness of mask crossing at the old widths

The enumeration domain is contained in ν. For the finite orbit we copy
only the graph on positions through the stopping time. Both graphs are
available by sequence closure, even for nonstandard stopping times.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V} (H : Witness k l d U)
  {A B r t : ↥H.Target}

theorem val_omega : (ω : ↥H.Target).val = (ω : V) := by
  rw [← H.elem.omega_map]
  exact H.fixed _ H.first.2.1

/-- Restrict an evaluation in the source to a small domain in the
target. The original function need not belong to the target. -/
private theorem lift_table {f : V} (small : A.val ⊆ d)
    (into : ∀ i ∈ A.val, f ‘ i ∈ B.val) :
    ∃ g ∈ B ^ A, ∀ i ∈ A, f ‘ i.val = (g ‘ i).val := by
  let F (i : V) := f ‘ i
  have defF : ℒₛₑₜ-function₁ F := by unfold F; definability
  have inside : history F defF A.val ∈ H.Target := by
    apply H.covered_mem (fun i => ⟨i,F i⟩ₖ) (by definability)
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := (mem_history _ _).mp hz
      exact ⟨i,small i hi,rfl⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (mem_history _ _).mp hz
    exact H.ultra.pair_mem H.well (H.ultra.transitive H.well A.property hi)
      (H.ultra.transitive H.well B.property (into _ hi))
  let G : ↥H.Target := ⟨_,inside⟩
  have pair (i z : ↥H.Target) : ⟨i,z⟩ₖ ∈ G ↔ i ∈ A ∧ z.val = f ‘ i.val := by
    change (⟨i,z⟩ₖ : ↥H.Target).val ∈ history F defF A.val ↔ _
    rw [H.val_pair]
    exact pair_history F defF
  have hit : ∀ i ∈ A, ∃ z ∈ B, ⟨i,z⟩ₖ ∈ G := by
    intro i hi
    obtain ⟨z,hz,e⟩ := H.val_mem.mp (into i.val hi)
    exact ⟨z,hz,(pair _ _).mpr ⟨hi,e⟩⟩
  obtain ⟨g,hg,ev⟩ := bounded_choice A B (fun i z => ⟨i,z⟩ₖ ∈ G)
    (by aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])) hit
  exact ⟨g,hg,fun i hi => ((pair _ _).mp (ev i hi)).2.symm⟩

/-- The target contains the same increasing enumeration of an old mask. -/
theorem lift_mask_enum {a : V} (small : r.val ⊆ d) (e : MaskEnum a r.val A.val) :
    ∃ b : ↥H.Target, MaskEnum b r A ∧ ∀ i ∈ r, a ‘ i.val = (b ‘ i).val := by
  obtain ⟨b,hb,eval⟩ := H.lift_table (B := A) (f := a) small (fun _ hi => e.bij.into hi)
  refine ⟨b,⟨⟨hb,?_,?_⟩,?_⟩,eval⟩
  · intro i j z p q
    have hi := (mem_of_mem_functions hb p).1
    have hj := (mem_of_mem_functions hb q).1
    apply Subtype.ext
    apply inj_eval e.bij.1 e.bij.2.1 hi hj
    rw [eval i hi,eval j hj,value_eq hb p,value_eq hb q]
  · apply subset_antisymm (range_subset_of_mem_function hb)
    intro z hz
    obtain ⟨i,hi,m⟩ := e.bij.onto (show z.val ∈ A.val from hz)
    obtain ⟨j,hj,rfl⟩ := H.val_mem.mp hi
    have eq : b ‘ j = z := Subtype.ext ((eval j hj).symm.trans m)
    rw [← eq]
    exact value_mem_range hb hj
  intro i hi j hj
  have h := e.order i.val hi j.val hj
  rw [eval i hi,eval j hj] at h
  exact h

private theorem cross_zero {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {m : W} (hm : m ∈ (ω : W)) : (0 : W) ∈ succ m := by
  have o := IsOrdinal.nat hm
  have os : IsOrdinal (succ m) := IsOrdinal.succ
  exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨m,mem_succ_self m⟩

/-- Reading an orbit in the source uses only transitivity and the fact
that the elementary map fixes ω. -/
theorem val_flight {a x n f : ↥H.Target} (e : MaskEnum a r A) (p : MaskFlight a r x n f) :
    MaskFlight a.val r.val x.val n.val f.val := by
  have on := IsOrdinal.nat p.nat
  have funf := isFunction_iff.mp p.graph
  have g := H.val_function funf
  have read (j : ↥H.Target) (hj : j ∈ succ n) : f.val ‘ j.val = (f ‘ j).val :=
    H.val_apply funf (p.positions _ hj)
  refine ⟨?_,IsFunction.of_mem g,?_,?_,?_,?_⟩
  · rw [← H.val_omega]
    exact p.nat
  · rw [← H.val_succ,domain_eq_of_mem_function g]
    exact H.val_subset p.positions
  · have eq : (0 : ↥H.Target).val = (0 : V) := H.val_empty
    rw [← eq,read 0 (cross_zero p.nat),p.start]
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hj
    obtain ⟨u,v⟩ := p.step i hi
    rw [read _ (mem_subset_refl _ _ hi),← H.val_succ,read _ (WindowInduction.next_mem hi),
      H.val_apply e.bij.1 u,v]
    exact ⟨u,rfl⟩
  rw [read _ (mem_succ_self _)]
  exact p.stop

private theorem lift_flight {a f : V} {b x n : ↥H.Target}
    [ot : IsOrdinal t] (rt : r ∈ t) (sub : A.val ⊆ t.val)
    (e : MaskEnum a r.val A.val) (xt : x ∈ t) (hn : n ∈ (ω : ↥H.Target))
    (read : ∀ i ∈ r, a ‘ i.val = (b ‘ i).val) (flight : MaskFlight a r.val x.val n.val f) :
    ∃ g : ↥H.Target, MaskFlight b r x n g := by
  have on := IsOrdinal.nat hn
  have small : (succ n).val ⊆ d := by
    rw [H.val_succ]
    exact H.last.1.transitive _ (H.last.1.transitive _ H.last.2.1 _ (ω_succ_closed flight.nat))
  have into : ∀ i ∈ (succ n).val, f ‘ i ∈ t.val := by
    rw [H.val_succ]
    intro i hi
    rcases mem_succ_iff.mp hi with eq | lt
    · subst i
      exact flight.bounded t.val xt (fun _ u _ => sub _ (e.bij.into u))
    exact H.val_subset (ot.transitive _ rt) _ (flight.step i lt).1
  obtain ⟨g,hg,eval⟩ := H.lift_table (f := f) (B := t) small into
  refine ⟨g,hn,IsFunction.of_mem hg,by rw [domain_eq_of_mem_function hg],?_,?_,?_⟩
  · have eq : (0 : ↥H.Target).val = (0 : V) := H.val_empty
    apply Subtype.ext
    rw [← eval _ (cross_zero hn),eq,flight.start]
  · intro j hj
    obtain ⟨u,v⟩ := flight.step j.val hj
    rw [eval _ (mem_subset_refl _ _ hj)] at u v
    have m : g ‘ j ∈ r := u
    refine ⟨m,Subtype.ext ?_⟩
    rw [← eval _ (WindowInduction.next_mem hj),H.val_succ,v,read _ m]
  intro m
  apply flight.stop
  rw [eval _ (mem_succ_self _)]
  exact m

/-- At every old width, source and target agree on the entire crossing
test. Only the enumeration length and the internal stopping time
enter the closure argument. -/
theorem val_cross (ht : t ∈ succ H.oldWidth) (rt : r ∈ t) :
    MaskCross A r t ↔ MaskCross A.val r.val t.val := by
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have ot := IsOrdinal.of_mem ht
  have or' := IsOrdinal.of_mem rt
  constructor
  · rintro ⟨ord,sub,a,x,e,xt,low,miss,n,f,p⟩
    exact ⟨H.val_ordinal ord,H.val_subset sub,a.val,x.val,H.val_enum e,xt,
      H.val_subset low,miss,n.val,f.val,H.val_flight e p⟩
  rintro ⟨_,sub,a,x,e,xt,low,miss,n,f,p⟩
  have small : r.val ⊆ d := by
    have ts := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp ht)
    have hr : r.val ∈ succ d := by rw [← H.val_old]; exact ts _ rt
    have ov := H.val_ordinal or'
    have od := H.last.1
    exact IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hr)
  obtain ⟨b,en,read⟩ := H.lift_mask_enum small e
  obtain ⟨y,hy,rfl⟩ := H.val_mem.mp xt
  have mem := p.nat
  rw [← H.val_omega] at mem
  obtain ⟨m,hm,rfl⟩ := H.val_mem.mp mem
  obtain ⟨g,u⟩ := H.lift_flight rt sub e hy hm read p
  exact ⟨or',fun i hi => sub i.val hi,b,y,en,hy,fun i hi => low i.val hi,miss,m,g,u⟩

end Cardinals.Triples.Huge.Witness
end
