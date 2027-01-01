module

public import Cardinals.Triples.RowBisimulation

/-!
# Sets represented by well-founded labels

First restrict to internally well-founded labels, then quotient by
coded bisimilarity. Every membership statement has a witness on the
literal row of any chosen representative of the parent.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace Rows.Codes
variable {F : Rows X C} (h : F.Codes) {x y z : X}

def equiv : Setoid {x // F.WF x} where
  r x y := F.Same x.1 y.1
  iseqv := ⟨fun x => h.refl x.1,fun p => h.symm p,fun a b => h.trans a b⟩

def World := Quotient h.equiv

def obj (x : X) (hx : F.WF x) : h.World := Quotient.mk h.equiv ⟨x,hx⟩

theorem onto (u : h.World) : ∃ x, ∃ hx : F.WF x, h.obj x hx = u := by
  obtain ⟨⟨x,hx⟩,e⟩ := Quotient.exists_rep (s := h.equiv) u
  exact ⟨x,hx,e⟩

theorem obj_eq {hx : F.WF x} {hy : F.WF y} :
    h.obj x hx = h.obj y hy ↔ F.Same x y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

instance worldMem : SetStructure h.World where
  mem u v := Quotient.lift₂ (s₁ := h.equiv) (s₂ := h.equiv)
    (fun a b => F.Has a.1 b.1) (fun _ _ _ _ p q => propext (h.has_congr p q)) v u

theorem obj_mem {hx : F.WF x} {hy : F.WF y} :
    h.obj x hx ∈ h.obj y hy ↔ F.Has x y := Iff.rfl

theorem mem_of_edge (hy : F.WF y) (e : F.E x y) :
    h.obj x (h.wf_down hy e) ∈ h.obj y hy :=
  h.obj_mem.mpr (h.has_of_mem e)

theorem mem_iff (u : h.World) (hx : F.WF x) :
    u ∈ h.obj x hx ↔ ∃ y, ∃ e : F.E y x, u = h.obj y (h.wf_down hx e) := by
  obtain ⟨z,hz,rfl⟩ := h.onto u
  rw [h.obj_mem]
  exact ⟨fun ⟨y,e,p⟩ => ⟨y,e,h.obj_eq.mpr p⟩,fun ⟨y,e,p⟩ => ⟨y,e,h.obj_eq.mp p⟩⟩

theorem obj_subset {hx : F.WF x} {hy : F.WF y} :
    h.obj x hx ⊆ h.obj y hy ↔ F.Sub x y := by
  constructor
  · intro g z e
    exact h.obj_mem.mp (g _ (h.mem_of_edge hx e))
  intro p u t
  obtain ⟨z,hz,rfl⟩ := h.onto u
  exact h.obj_mem.mpr ((h.sub_iff _ _).mp p z (h.obj_mem.mp t))

theorem extensionality (u v : h.World) :
    u = v ↔ ∀ w, w ∈ u ↔ w ∈ v := by
  constructor
  · rintro rfl w
    rfl
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨y,hy,rfl⟩ := h.onto v
  intro e
  exact h.obj_eq.mpr ((h.same_iff _ _).mpr
    ⟨h.obj_subset.mp (fun w => (e w).mp),h.obj_subset.mp (fun w => (e w).mpr)⟩)

theorem foundation (u : h.World) (ne : ∃ v, v ∈ u) :
    ∃ v ∈ u, ∀ w ∈ u, w ∉ v := by
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨v,hv⟩ := ne
  obtain ⟨y,e,_⟩ := (h.mem_iff v hx).mp hv
  obtain ⟨z,f,p⟩ := h.minimal hx e
  refine ⟨_,h.mem_of_edge hx f,?_⟩
  intro w
  obtain ⟨a,ha,rfl⟩ := h.onto w
  exact p a

/-- Form a set from a single bounded record. No closure of the domain
under an external predicate is needed beyond the stated record. -/
theorem collect {P : X → Prop} {c : C} (r : F.Row c P)
    (safe : ∀ z, P z → F.WF z) :
    ∃ u : h.World, ∀ v, v ∈ u ↔ ∃ z, F.Low c z ∧ ∃ p : P z, v = h.obj z (safe z p) := by
  obtain ⟨x,_,spec⟩ := r
  have hx : F.WF x := wf_of_members fun y e => safe y ((spec y).mp e).2
  refine ⟨h.obj x hx,fun v => ?_⟩
  rw [h.mem_iff]
  constructor
  · rintro ⟨z,e,rfl⟩
    obtain ⟨l,p⟩ := (spec _).mp e
    exact ⟨z,l,p,rfl⟩
  rintro ⟨z,l,p,rfl⟩
  exact ⟨z,(spec z).mpr ⟨l,p⟩,rfl⟩

end Rows.Codes
end Cardinals.Triples.Selection
end
