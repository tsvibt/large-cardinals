module

public import Cardinals.Triples.RowCodes

/-!
# Equality of represented sets

Every bisimulation used in this argument is a coded relation on a
bounded square. The middle witness of a composite can be outside that
square. Only its two endpoints have to stay below the cutoff.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace Rows.Codes
variable {F : Rows X C} (h : F.Codes) {x y z : X}

include h

theorem realize {P : X → X → Prop} (test : F.Binary P) (p : P x y)
    (step : ∀ u v, P u v → F.Match P u v) : F.Same x y := by
  obtain ⟨c,l,r⟩ := F.upper (F.cell x) (F.cell y)
  obtain ⟨t,_,spec⟩ := h.graph test c
  refine ⟨t,(spec _ _).mpr ⟨l,r,p⟩,?_⟩
  intro u v g
  obtain ⟨lu,lv,q⟩ := (spec u v).mp g
  constructor
  · intro a ha
    obtain ⟨b,hb,pab⟩ := (step u v q).1 a ha
    exact ⟨b,hb,(spec _ _).mpr ⟨F.down ha lu,F.down hb lv,pab⟩⟩
  intro b hb
  obtain ⟨a,ha,pab⟩ := (step u v q).2 b hb
  exact ⟨a,ha,(spec _ _).mpr ⟨F.down ha lu,F.down hb lv,pab⟩⟩

theorem refl (x : X) : F.Same x x := by
  refine h.realize .diagonal rfl ?_
  rintro u _ rfl
  exact ⟨fun a ha => ⟨a,ha,rfl⟩,fun b hb => ⟨b,hb,rfl⟩⟩

theorem symm (e : F.Same x y) : F.Same y x := by
  obtain ⟨r,p,b⟩ := e
  refine h.realize (.inverse r) p ?_
  intro u v g
  exact ⟨(b _ _ g).2,(b _ _ g).1⟩

theorem trans (e : F.Same x y) (f : F.Same y z) : F.Same x z := by
  obtain ⟨r,p,b⟩ := e
  obtain ⟨t,q,d⟩ := f
  refine h.realize (.compose r t) ⟨y,p,q⟩ ?_
  rintro u v ⟨w,g,k⟩
  constructor
  · intro a ha
    obtain ⟨i,hi,ai⟩ := (b u w g).1 a ha
    obtain ⟨j,hj,ij⟩ := (d w v k).1 i hi
    exact ⟨j,hj,i,ai,ij⟩
  intro a ha
  obtain ⟨i,hi,ia⟩ := (d w v k).2 a ha
  obtain ⟨j,hj,ji⟩ := (b u w g).2 i hi
  exact ⟨j,hj,i,ji,ia⟩

/-- Add the proposed pair to bisimilarity itself inside one square. -/
theorem same_iff (x y : X) : F.Same x y ↔ F.Sub x y ∧ F.Sub y x := by
  constructor
  · intro e
    exact ⟨(same_match e).1,(same_match (h.symm e)).1⟩
  rintro ⟨p,q⟩
  refine h.realize (.augment x y) (.inr ⟨rfl,rfl⟩) ?_
  intro u v t
  have m : F.Match F.Same u v := by
    rcases t with t | ⟨rfl,rfl⟩
    · exact same_match t
    refine ⟨p,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := q a ha
    exact ⟨b,hb,h.symm e⟩
  constructor
  · intro a ha
    obtain ⟨b,hb,e⟩ := m.1 a ha
    exact ⟨b,hb,.inl e⟩
  intro b hb
  obtain ⟨a,ha,e⟩ := m.2 b hb
  exact ⟨a,ha,.inl e⟩

theorem has_of_mem (e : F.E x y) : F.Has x y := ⟨x,e,h.refl _⟩

theorem transport {x' y' : X} (p : F.Same x x') (q : F.Same y y')
    (t : F.Has x y) : F.Has x' y' := by
  obtain ⟨u,hu,e⟩ := t
  obtain ⟨v,hv,f⟩ := (same_match q).1 u hu
  exact ⟨v,hv,h.trans (h.symm p) (h.trans e f)⟩

theorem has_congr {x' y' : X} (p : F.Same x x') (q : F.Same y y') :
    F.Has x y ↔ F.Has x' y' :=
  ⟨h.transport p q,h.transport (h.symm p) (h.symm q)⟩

theorem wf_has (hy : F.WF y) (e : F.Has x y) : F.WF x := by
  obtain ⟨u,hu,p⟩ := e
  exact h.wf_transport p (h.wf_down hy hu)

theorem sub_iff (x y : X) : F.Sub x y ↔ ∀ u, F.Has u x → F.Has u y := by
  constructor
  · rintro g u ⟨v,hv,e⟩
    exact h.transport (h.symm e) (h.refl y) (g v hv)
  exact fun g u hu => g u (h.has_of_mem hu)

theorem ext (p : ∀ u, F.Has u x ↔ F.Has u y) : F.Same x y :=
  (h.same_iff _ _).mpr ⟨(h.sub_iff _ _).mpr fun u => (p u).mp,
    (h.sub_iff _ _).mpr fun u => (p u).mpr⟩

/-- Foundation must account for representatives of members that are
not literally on the original row. Saturate before taking a minimum. -/
theorem minimal (hx : F.WF x) (e : F.E y x) :
    ∃ u, F.E u x ∧ ∀ v, F.Has v x → ¬F.Has v u := by
  obtain ⟨c,l,_⟩ := F.upper (F.cell x) (F.cell x)
  obtain ⟨r,_,spec⟩ := h.row (.members x) c
  by_contra hn
  apply h.wf_down hx e r ((spec _).mpr ⟨F.down e l,h.has_of_mem e⟩)
  intro u hu
  obtain ⟨lu,w,hw,p⟩ := (spec u).mp hu
  have no : ¬∀ v, F.Has v x → ¬F.Has v w := fun t => hn ⟨w,hw,t⟩
  obtain ⟨v,f⟩ := not_forall.mp no
  obtain ⟨vx,vw⟩ := not_imp.mp f
  obtain ⟨z,hz,vz⟩ := h.transport (h.refl v) (h.symm p) (not_not.mp vw)
  exact ⟨z,(spec _).mpr ⟨F.down hz lu,h.transport vz (h.refl x) vx⟩,hz⟩

end Rows.Codes
end Cardinals.Triples.Selection
end
