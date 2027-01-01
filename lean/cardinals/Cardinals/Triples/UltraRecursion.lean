module

public import Cardinals.Triples.UltraWellFounded

/-! Construct the collapse of the membership relation on an internal set
of representatives. The relation need not be extensional on codes. Partial
collapse graphs agree wherever both are defined. Their union is a set by
replacement and is total by internal well-foundedness. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Collapse
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k A x y z p : V}

def Approx (U A p : V) : Prop :=
  ∀ x y, ⟨x,y⟩ₖ ∈ p → x ∈ A ∧
    (∀ z ∈ A, Below U z x → ∃ w, ⟨z,w⟩ₖ ∈ p) ∧
    ∀ w, w ∈ y ↔ ∃ z ∈ A, Below U z x ∧ ⟨z,w⟩ₖ ∈ p

def Val (U A x y : V) : Prop := ∃ p, Approx U A p ∧ ⟨x,y⟩ₖ ∈ p

def belowDef : SetTheorySemisentence 3 :=
  f“U f g. ∃ D ∈ U, ∀ i ∈ D, !value.dfn f i ∈ !value.dfn g i”

instance below_defined : ℒₛₑₜ-relation₃[V] Below via belowDef :=
  ⟨fun _ => by simp [belowDef,Below,Large]⟩

def approxDef : SetTheorySemisentence 3 :=
  f“U A p. ∀ x y, !kpair.dfn x y ∈ p → x ∈ A ∧
    (∀ z ∈ A, !belowDef U z x → ∃ w, !kpair.dfn z w ∈ p) ∧
    ∀ w, w ∈ y ↔ ∃ z ∈ A, !belowDef U z x ∧ !kpair.dfn z w ∈ p”

instance approx_defined : ℒₛₑₜ-relation₃[V] Approx via approxDef :=
  ⟨fun _ => by simp [approxDef,Approx]⟩

def valDef : SetTheorySemisentence 4 :=
  f“U A x y. ∃ p, !approxDef U A p ∧ !kpair.dfn x y ∈ p”

instance val_defined : ℒₛₑₜ-relation₄[V] Val via valDef :=
  ⟨fun _ => by simp [valDef,Val]⟩

instance val_def (U A : V) : ℒₛₑₜ-relation (Val U A) := by
  refine ⟨⟨valDef.emb/[&U,&A,#0,#1],?_⟩⟩
  intro v
  simp

theorem Val.base (h : Val U A x y) : x ∈ A := by
  obtain ⟨_,a,b⟩ := h
  exact (a _ _ b).1

theorem Val.down (h : Val U A x y) (hz : z ∈ A) (zx : Below U z x) :
    ∃ w, Val U A z w := by
  obtain ⟨p,a,b⟩ := h
  obtain ⟨w,hw⟩ := (a _ _ b).2.1 z hz zx
  exact ⟨w,p,a,hw⟩

variable (wf : IsWellFoundedRel (fun _ => True) (Below U))
include wf

theorem induction_on (A : V) (P : V → Prop) (defP : ℒₛₑₜ-predicate P)
    (step : ∀ x ∈ A, (∀ z ∈ A, Below U z x → P z) → P x) :
    ∀ x ∈ A, P x := by
  obtain ⟨D,hD⟩ := separation_exists A (fun x => ¬P x) (by definability)
  intro x hx
  by_contra bad
  obtain ⟨y,hy,low⟩ := wf.wf D (fun _ _ => trivial) ⟨x,(hD x).mpr ⟨hx,bad⟩⟩
  obtain ⟨ha,hn⟩ := (hD y).mp hy
  apply hn (step y ha ?_)
  intro z hz zy
  by_contra h
  exact low z ((hD z).mpr ⟨hz,h⟩) zy

theorem unique (a : Val U A x y) (b : Val U A x z) : y = z := by
  let P (x : V) := ∀ y z, Val U A x y → Val U A x z → y = z
  suffices ∀ x ∈ A, P x from this x a.base _ _ a b
  apply induction_on wf A P (by unfold P; definability)
  intro x _ ih
  have sub (y z : V) (a : Val U A x y) (b : Val U A x z) : y ⊆ z := by
    obtain ⟨p,hp,px⟩ := a
    obtain ⟨q,hq,qx⟩ := b
    intro w hw
    obtain ⟨v,hv,vx,pv⟩ := ((hp _ _ px).2.2 w).mp hw
    obtain ⟨t,qt⟩ := (hq _ _ qx).2.1 v hv vx
    have eq := ih v hv vx w t ⟨p,hp,pv⟩ ⟨q,hq,qt⟩
    exact ((hq _ _ qx).2.2 w).mpr ⟨v,hv,vx,eq ▸ qt⟩
  exact fun _ _ a b => subset_antisymm (sub _ _ a b) (sub _ _ b a)

theorem spec (a : Val U A x y) (w : V) :
    w ∈ y ↔ ∃ z ∈ A, Below U z x ∧ Val U A z w := by
  obtain ⟨p,hp,px⟩ := a
  rw [(hp _ _ px).2.2]
  constructor
  · rintro ⟨z,hz,b,c⟩
    exact ⟨z,hz,b,p,hp,c⟩
  · rintro ⟨z,hz,b,c⟩
    obtain ⟨v,pv⟩ := (hp _ _ px).2.1 z hz b
    exact ⟨z,hz,b,unique wf ⟨p,hp,pv⟩ c ▸ pv⟩

/-- The union of all partial collapse assignments is a graph in V. -/
theorem union_graph (A : V) :
    ∃ p : V, Approx U A p ∧ ∀ x y, ⟨x,y⟩ₖ ∈ p ↔ Val U A x y := by
  obtain ⟨D,hD⟩ := separation_exists A (fun x => ∃ y, Val U A x y) (by definability)
  obtain ⟨Y,hY⟩ := collect D (Val U A) (val_def U A) (fun _ hx => ((hD _).mp hx).2)
  obtain ⟨p,hp⟩ := separation_exists (A ×ˢ Y)
    (fun z => ∃ x y, z = ⟨x,y⟩ₖ ∧ Val U A x y) (by definability)
  have pairs (x y : V) : ⟨x,y⟩ₖ ∈ p ↔ Val U A x y := by
    rw [hp]
    simp only [kpair_iff, kpair_mem_iff]
    constructor
    · rintro ⟨_,a,b,⟨rfl,rfl⟩,v⟩
      exact v
    · intro v
      obtain ⟨w,hw,tw⟩ := hY x ((hD x).mpr ⟨v.base,y,v⟩)
      exact ⟨⟨v.base,unique wf tw v ▸ hw⟩,x,y,⟨rfl,rfl⟩,v⟩
  refine ⟨p,?_,pairs⟩
  unfold Approx
  simp only [pairs]
  exact fun _ _ v => ⟨v.base,fun _ hz b => v.down hz b,spec wf v⟩


theorem total (A : V) : ∀ x ∈ A, ∃ y, Val U A x y := by
  obtain ⟨p,hp,pairs⟩ := union_graph wf A
  refine induction_on wf A (fun x => ∃ y, Val U A x y) (by definability) ?_
  intro x hx ih
  by_cases has : ∃ y, Val U A x y
  · exact has
  obtain ⟨Y,hY⟩ := separation_exists (range p)
    (fun w => ∃ z ∈ A, Below U z x ∧ ⟨z,w⟩ₖ ∈ p) (by definability)
  have ys (w : V) : w ∈ Y ↔ ∃ z ∈ A, Below U z x ∧ ⟨z,w⟩ₖ ∈ p := by
    rw [hY]
    apply and_iff_right_of_imp
    rintro ⟨z,_,_,hz⟩
    exact mem_range_iff.mpr ⟨z,hz⟩
  let q := insert ⟨x,Y⟩ₖ p
  have eq (a : V) (n : ∀ z ∈ A, Below U z a → ∃ w, ⟨z,w⟩ₖ ∈ p) (w : V) :
      (∃ z ∈ A, Below U z a ∧ ⟨z,w⟩ₖ ∈ q) ↔ ∃ z ∈ A, Below U z a ∧ ⟨z,w⟩ₖ ∈ p := by
    constructor
    · rintro ⟨z,hz,b,h⟩
      refine ⟨z,hz,b,(mem_insert.mp h).resolve_left ?_⟩
      intro new
      obtain ⟨rfl,_⟩ := kpair_iff.mp new
      obtain ⟨v,hv⟩ := n z hz b
      exact has ⟨v,(pairs _ _).mp hv⟩
    · rintro ⟨z,hz,b,h⟩
      exact ⟨z,hz,b,mem_insert.mpr (.inr h)⟩
  refine ⟨Y,q,?_,mem_insert.mpr (.inl rfl)⟩
  intro a b h
  have prior : a ∈ A ∧ (∀ z ∈ A, Below U z a → ∃ w, ⟨z,w⟩ₖ ∈ p) ∧
      ∀ w, w ∈ b ↔ ∃ z ∈ A, Below U z a ∧ ⟨z,w⟩ₖ ∈ p := by
    rcases mem_insert.mp h with new | old
    · obtain ⟨rfl,rfl⟩ := kpair_iff.mp new
      refine ⟨hx,?_,ys⟩
      intro z hz za
      obtain ⟨w,hw⟩ := ih z hz za
      exact ⟨w,(pairs _ _).mpr hw⟩
    · exact hp _ _ old
  refine ⟨prior.1,?_,fun w => (prior.2.2 w).trans (eq a prior.2.1 w).symm⟩
  intro z hz za
  obtain ⟨w,hw⟩ := prior.2.1 z hz za
  exact ⟨w,mem_insert.mpr (.inr hw)⟩

theorem graph (A : V) :
    ∃ Y : V, ∃ c ∈ Y ^ A, ∀ x ∈ A, Val U A x (c ‘ x) := by
  obtain ⟨Y,hY⟩ := collect A (Val U A) (val_def U A) (total wf A)
  exact ⟨Y,bounded_choice A Y (Val U A) (val_def U A) hY⟩

theorem values (A : V) :
    ∃ Y : V, ∃ c ∈ Y ^ A, ∀ x ∈ A, ∀ y, y ∈ c ‘ x ↔ ∃ z ∈ A, Below U z x ∧ c ‘ z = y := by
  obtain ⟨Y,c,hc,s⟩ := graph wf A
  refine ⟨Y,c,hc,fun x hx y => (spec wf (s x hx) y).trans ?_⟩
  constructor
  · rintro ⟨z,hz,b,v⟩
    exact ⟨z,hz,b,unique wf (s _ hz) v⟩
  · rintro ⟨z,hz,b,rfl⟩
    exact ⟨z,hz,b,s _ hz⟩

end Cardinals.Triples.Huge.Collapse
end
