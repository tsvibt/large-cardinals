module

public import Cardinals.Triples.UltraHereditary

/-!
# Pointwise control of raw nodes

The two sizes have different jobs. Closure at the last cardinal puts
nodes into the target. A cover of size strictly below the first cardinal
lets us prove fixation. Both arguments use only the local branching set.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l n U A e f x y r D b : V} (W : Witness k l n U)
include W

/-- No extra members of the image of a set enumerated below k. -/
theorem short_image (hb : b ∈ k) (cover : ∀ a ∈ A, ∃ i ∈ b, e ‘ i = a) (z : V) :
    z ∈ W.J A ↔ ∃ a ∈ A, W.J a = z := by
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := (W.ultra.collapse_down W.well _ _).mp hz
    have t := W.ultra.elementary
      (f“A b e. ∀ a ∈ A, ∃ i ∈ b, !value.dfn e i = a”) ![A,b,e]
    simp [Function.comp_def] at t
    obtain ⟨v,hv,rfl⟩ := t.mp cover u hu
    obtain ⟨i,_,rfl⟩ := (W.critical.1 b hb v).mp hv
    rw [W.ultra.j_eval] at hu ⊢
    exact ⟨_,(W.ultra.elementary.mem_iff _ _).mpr hu,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact (W.ultra.image_mem W.well _ _).mpr ha

theorem short_fixed (hb : b ∈ k) (cover : ∀ a ∈ A, ∃ i ∈ b, e ‘ i = a)
    (fix : ∀ a ∈ A, W.J a = a) : W.J A = A := by
  ext z
  rw [W.short_image hb cover]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [fix _ ha]
  exact fun hz => ⟨z,hz,fix _ hz⟩

theorem hereditary_fixed (hb : b ∈ k) (cover : ∀ a ∈ D, ∃ i ∈ b, e ‘ i = a)
    (down : ∀ i ∈ D, ∀ z ∈ f ‘ i, ∃ j ∈ D, f ‘ j = z)
    (hx : ∃ i ∈ D, f ‘ i = x) : W.J x = x := by
  obtain ⟨p,hp⟩ := Graph.exists_of_def b (fun i => f ‘ (e ‘ i)) (by definability)
  refine set_induction (fun y => (∃ i ∈ D, f ‘ i = y) → W.J y = y)
    (by unfold J; definability) ?_ x hx
  rintro _ ih ⟨i,hi,rfl⟩
  apply W.short_fixed (e := p.code) hb
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := down i hi z hz
    obtain ⟨j,hj,rfl⟩ := cover a ha
    exact ⟨j,hj,hp _ hj⟩
  exact fun z hz => ih z hz (down i hi z hz)

theorem fixed_pair (hx : W.J x = x) (hy : W.J y = y) : W.J ⟨x,y⟩ₖ = ⟨x,y⟩ₖ := by
  have p := W.ultra.elementary kpair.dfn ![⟨x,y⟩ₖ,x,y]
  have eq : W.ultra.j ⟨x,y⟩ₖ = ⟨W.ultra.j x,W.ultra.j y⟩ₖ := by
    simpa [Function.comp_def,eq_comm] using p
  unfold J Ultra.image at *
  rw [eq,W.ultra.collapse_kpair,hx,hy]

theorem fixed_graph (hb : b ∈ k) (cover : ∀ a ∈ D, ∃ i ∈ b, e ‘ i = a)
    (hf : IsFunction f) (dom : domain f = D) (args : ∀ i ∈ D, W.J i = i)
    (vals : ∀ i ∈ D, W.J (f ‘ i) = f ‘ i) : W.J f = f := by
  obtain ⟨p,hp⟩ := Graph.exists_of_def b (fun i => ⟨e ‘ i,f ‘ (e ‘ i)⟩ₖ) (by definability)
  have graph : f ∈ range f ^ D := dom ▸ isFunction_iff.mp hf
  apply W.short_fixed (e := p.code) hb
  · intro z hz
    obtain ⟨a,ha,y,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
    obtain ⟨i,hi,rfl⟩ := cover a ha
    exact ⟨i,hi,(hp _ hi).trans (by rw [value_eq graph hz])⟩
  intro z hz
  obtain ⟨a,ha,y,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
  rw [← value_eq graph hz]
  exact W.fixed_pair (args _ ha) (vals _ ha)

theorem fixed_node (hr : r ∈ k) (mask : OrderType A r) (sub : A ⊆ k)
    (hb : b ∈ k) (cover : ∀ a ∈ D, ∃ i ∈ b, e ‘ i = a)
    (hf : IsFunction f) (dom : domain f = D) (args : ∀ i ∈ D, W.J i = i)
    (vals : ∀ i ∈ D, W.J (f ‘ i) = f ‘ i) :
    W.J ⟨A,⟨r,f⟩ₖ⟩ₖ = ⟨A,⟨r,f⟩ₖ⟩ₖ := by
  obtain ⟨u,enum,_⟩ := mask
  have ma := W.short_fixed (e := u) (A := A) hr (fun _ ha => enum.onto ha)
    (fun _ ha => W.fixed _ (sub _ ha))
  exact W.fixed_pair ma (W.fixed_pair (W.fixed _ hr) (W.fixed_graph hb cover hf dom args vals))

theorem ordinal_mem (hx : x ∈ succ n) : x ∈ W.ultra.target W.well := by
  have last : n ∈ W.ultra.target W.well :=
    (W.ultra.collapse_onto W.well _).mpr ⟨W.ultra.j l,W.image_middle⟩
  rcases mem_succ_iff.mp hx with rfl|h
  · exact last
  exact W.ultra.transitive W.well last h

/-- Even the case r = n needs just n indices. The mask enumeration
handles a mask containing the endpoint n without a larger domain. -/
theorem node_mem (hr : r ∈ succ n) (mask : OrderType A r) (sub : A ⊆ succ n)
    (cover : ∀ a ∈ D, ∃ i ∈ n, e ‘ i = a)
    (hf : IsFunction f) (dom : domain f = D) (args : ∀ i ∈ D, i ∈ W.ultra.target W.well)
    (vals : ∀ i ∈ D, f ‘ i ∈ W.ultra.target W.well) :
    ⟨A,⟨r,f⟩ₖ⟩ₖ ∈ W.ultra.target W.well := by
  obtain ⟨u,enum,_⟩ := mask
  have bound : r ⊆ n := by
    rcases mem_succ_iff.mp hr with rfl|h
    · exact subset_refl _
    exact W.last.1.transitive _ h
  have ma : A ∈ W.ultra.target W.well := by
    apply W.covered_mem (fun i => u ‘ i) (by definability)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := enum.onto ha
      exact ⟨i,bound _ hi,rfl⟩
    exact fun _ ha => W.ordinal_mem (sub _ ha)
  exact W.ultra.pair_mem W.well ma (W.ultra.pair_mem W.well (W.ordinal_mem hr)
    (W.graph_covered cover args hf dom vals))

end Cardinals.Triples.Huge.Witness
end
