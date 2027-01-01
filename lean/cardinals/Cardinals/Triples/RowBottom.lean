module

public import Cardinals.Triples.RowPower

/-!
# The bottom cell and the basic axioms

Induction is required for coded rows only. Apply it first to a row
recording internal well-foundedness and then to the saturated row of
each inductive set. This also identifies ω in any resulting Zermelo
model without an assumption about its external natural numbers.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace Rows

structure Bottom (F : Rows X C) where
  index : C
  zero : X
  next : X → X
  origin : F.cell zero = index
  empty : ∀ x, ¬ F.E x zero
  closed : ∀ x, F.cell x = index → F.cell (next x) = index
  successor : ∀ x, F.cell x = index → ∀ y, F.E y (next x) ↔ y = x ∨ F.E y x
  induction : ∀ r, F.below index (F.cell r) → F.E zero r →
    (∀ x, F.cell x = index → F.E x r → F.E (next x) r) →
    ∀ x, F.cell x = index → F.E x r

end Rows

namespace Rows.Bottom
variable {F : Rows X C} (B : F.Bottom) (h : F.Codes) {x : X}

theorem zero_wf : F.WF B.zero :=
  wf_of_members fun y e => (B.empty y e).elim

include h in
theorem wf (hx : F.cell x = B.index) : F.WF x := by
  obtain ⟨c,l,_⟩ := F.upper B.index B.index
  obtain ⟨r,cell,spec⟩ := h.row .well c
  have low (y : X) (hy : F.cell y = B.index) : F.Low c y := by
    rw [Low,hy]
    exact l
  have hr : F.E B.zero r := (spec _).mpr ⟨low _ B.origin,B.zero_wf⟩
  refine ((spec _).mp (B.induction r (by rw [cell]; exact l) hr ?_ x hx)).2
  intro y hy ey
  have good := ((spec y).mp ey).2
  refine (spec _).mpr ⟨low _ (B.closed y hy),wf_of_members ?_⟩
  intro z hz
  rcases (B.successor y hy z).mp hz with rfl | f
  · exact good
  exact h.wf_down good f

def val (B : F.Bottom) (h : F.Codes) (x : X) (hx : F.cell x = B.index) : h.World :=
  h.obj x (B.wf h hx)

theorem zero_empty (u : h.World) : u ∉ B.val h B.zero B.origin := by
  intro e
  obtain ⟨v,f,_⟩ := (h.mem_iff u B.zero_wf).mp e
  exact B.empty v f

theorem next_iff (hx : F.cell x = B.index) (u : h.World) :
    u ∈ B.val h (B.next x) (B.closed x hx) ↔ u = B.val h x hx ∨ u ∈ B.val h x hx := by
  unfold val
  rw [h.mem_iff,h.mem_iff]
  constructor
  · rintro ⟨z,e,rfl⟩
    rcases (B.successor x hx z).mp e with rfl | f
    · exact .inl rfl
    exact .inr ⟨_,f,rfl⟩
  rintro (rfl | ⟨z,e,rfl⟩)
  · exact ⟨x,(B.successor x hx _).mpr (.inl rfl),rfl⟩
  exact ⟨z,(B.successor x hx _).mpr (.inr e),rfl⟩

theorem level : ∃ I : h.World, ∀ u, u ∈ I ↔
    ∃ x, ∃ hx : F.cell x = B.index, u = B.val h x hx := by
  obtain ⟨c,l,_⟩ := F.upper B.index B.index
  obtain ⟨I,spec⟩ := h.collect (h.row (.level B.index) c) (fun _ hx => B.wf h hx)
  refine ⟨I,fun u => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨x,_,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,by rw [Low,hx]; exact l,hx,rfl⟩

include B in
theorem infinity : ∃ I : h.World,
    (∀ e : h.World, SetTheory.IsEmpty e → e ∈ I) ∧
    (∀ x ∈ I, ∀ y : h.World, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I) := by
  obtain ⟨I,mem⟩ := B.level h
  refine ⟨I,?_,?_⟩
  · intro e he
    exact (mem e).mpr ⟨B.zero,B.origin,(h.extensionality _ _).mpr
      fun z => iff_of_false (he z) (B.zero_empty h z)⟩
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := (mem u).mp hu
  exact (mem v).mpr ⟨B.next x,B.closed x hx,(h.extensionality _ _).mpr
    fun z => (hv z).trans (B.next_iff h hx z).symm⟩

include B in
theorem nonempty : Nonempty h.World := ⟨B.val h B.zero B.origin⟩

include B in
theorem basic [Nonempty h.World] : h.World↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro φ ax
  cases ax with
  | equality σ hs =>
    have he : h.World↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
    simpa using models_theory_iff.mp he _ hs
  | empty_set =>
    simpa [SetTheory.IsEmpty] using
      (show ∃ e : h.World, ∀ z, z ∉ e from ⟨_,B.zero_empty h⟩)
  | extensionality => simpa using h.extensionality
  | pairing => simpa using h.pairing
  | union => simpa using h.union
  | power_set => simpa using h.power
  | infinity => simpa [val_isSucc_iff] using B.infinity h
  | foundation => simpa [isNonempty_def] using h.foundation

section
variable [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]

theorem zero_eq : B.val h B.zero B.origin = ∅ :=
  isEmpty_iff_eq_empty.mp (B.zero_empty h)

theorem next_eq (hx : F.cell x = B.index) :
    B.val h (B.next x) (B.closed x hx) = SetTheory.succ (B.val h x hx) :=
  (h.extensionality _ _).mpr fun u => (B.next_iff h hx u).trans mem_succ_iff.symm

theorem least (hx : F.cell x = B.index) (I : h.World) (hi : IsInductive I) :
    B.val h x hx ∈ I := by
  obtain ⟨t,ht,rfl⟩ := h.onto I
  obtain ⟨c,l,_⟩ := F.upper B.index B.index
  obtain ⟨r,cell,spec⟩ := h.row (.members t) c
  have eq (z : X) (hz : F.cell z = B.index) : F.E z r ↔ B.val h z hz ∈ h.obj t ht := by
    rw [spec,Low,hz,and_iff_right l]
    exact h.obj_mem.symm
  apply (eq x hx).mp
  apply B.induction r (by rw [cell]; exact l) _ _ x hx
  · rw [eq _ B.origin,B.zero_eq]
    exact hi.zero
  intro z hz e
  rw [eq _ (B.closed z hz),B.next_eq h hz]
  exact hi.succ ((eq z hz).mp e)

theorem omega_iff (u : h.World) : u ∈ (ω : h.World) ↔
    ∃ x, ∃ hx : F.cell x = B.index, u = B.val h x hx := by
  obtain ⟨I,mem⟩ := B.level h
  constructor
  · intro hu
    apply (mem u).mp
    apply mem_ω_iff_mem_all_inductive.mp hu
    refine ⟨(mem _).mpr ⟨_,B.origin,(B.zero_eq h).symm⟩,?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := (mem v).mp hv
    exact (mem _).mpr ⟨_,B.closed x hx,(B.next_eq h hx).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact B.least h hx _ ω_isInductive

end
end Rows.Bottom
end Cardinals.Triples.Selection
end
