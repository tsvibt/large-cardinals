module

public import Cardinals.Triples.RowQuotient

/-!
# Pairing, union and the uniform bound for power sets

One cell strictly above a representative of x works for every subset
of x. Copy only literal members of x to that cell, then collect the
well-founded subset representatives at a higher cell.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace Rows.Codes
variable {F : Rows X C} (h : F.Codes) {x y z : X}

theorem pairing (u v : h.World) :
    ∃ w : h.World, ∀ t, t ∈ w ↔ t = u ∨ t = v := by
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨y,hy,rfl⟩ := h.onto v
  obtain ⟨c,l,r⟩ := F.upper (F.cell x) (F.cell y)
  have safe : ∀ z, z = x ∨ z = y → F.WF z := by
    rintro z (rfl | rfl) <;> assumption
  obtain ⟨w,spec⟩ := h.collect (h.row (.pair x y) c) safe
  refine ⟨w,fun t => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨z,_,p,rfl⟩
    rcases p with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  rintro (rfl | rfl)
  · exact ⟨x,l,.inl rfl,rfl⟩
  · exact ⟨y,r,.inr rfl,rfl⟩

theorem union (u : h.World) :
    ∃ w : h.World, ∀ t, t ∈ w ↔ ∃ v ∈ u, t ∈ v := by
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨c,l,_⟩ := F.upper (F.cell x) (F.cell x)
  have safe : ∀ z, (∃ y, F.E y x ∧ F.E z y) → F.WF z := by
    rintro z ⟨y,p,q⟩
    exact h.wf_down (h.wf_down hx p) q
  obtain ⟨w,spec⟩ := h.collect (h.row (.union x) c) safe
  refine ⟨w,fun t => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨z,_,p,rfl⟩
    obtain ⟨y,e,f⟩ := p
    exact ⟨_,h.mem_of_edge hx e,h.mem_of_edge (h.wf_down hx e) f⟩
  rintro ⟨v,p,q⟩
  obtain ⟨y,e,rfl⟩ := (h.mem_iff _ hx).mp p
  obtain ⟨z,f,rfl⟩ := (h.mem_iff _ _).mp q
  exact ⟨z,F.down f (F.down e l),⟨y,e,f⟩,rfl⟩

include h in
theorem copy {c : C} (l : F.Low c x) (hx : F.WF x) (sub : F.Sub y x) :
    ∃ r, F.cell r = c ∧ F.WF r ∧ F.Same r y := by
  obtain ⟨r,cell,spec⟩ := h.row (.copy x y) c
  have safe : F.WF r := wf_of_members fun _ e => h.wf_down hx ((spec _).mp e).2.1
  refine ⟨r,cell,safe,(h.same_iff r y).mpr ⟨fun z e => ((spec z).mp e).2.2,?_⟩⟩
  intro z e
  obtain ⟨t,ht,p⟩ := sub z e
  have ty := h.transport p (h.refl y) (h.has_of_mem e)
  exact ⟨t,(spec t).mpr ⟨F.down ht l,ht,ty⟩,p⟩

theorem uniform_subsets (u : h.World) :
    ∃ c, ∀ v : h.World, v ⊆ u → ∃ r, ∃ hr : F.WF r, F.cell r = c ∧ h.obj r hr = v := by
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨c,l,_⟩ := F.upper (F.cell x) (F.cell x)
  refine ⟨c,?_⟩
  intro v sub
  obtain ⟨y,hy,rfl⟩ := h.onto v
  obtain ⟨r,cell,safe,p⟩ := h.copy l hx (h.obj_subset.mp sub)
  exact ⟨r,safe,cell,h.obj_eq.mpr p⟩

theorem power (u : h.World) : ∃ w : h.World, ∀ v, v ∈ w ↔ v ⊆ u := by
  obtain ⟨c,all⟩ := h.uniform_subsets u
  obtain ⟨x,hx,rfl⟩ := h.onto u
  obtain ⟨d,l,_⟩ := F.upper c c
  obtain ⟨w,spec⟩ := h.collect (h.row (.subsets x c) d) (fun _ p => p.2.1)
  refine ⟨w,fun v => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨z,_,p,rfl⟩
    exact h.obj_subset.mpr p.2.2
  intro sub
  obtain ⟨r,hr,cell,rfl⟩ := all v sub
  exact ⟨r,by rw [Rows.Low,cell]; exact l,⟨cell,hr,h.obj_subset.mp sub⟩,rfl⟩

end Rows.Codes
end Cardinals.Triples.Selection
end
