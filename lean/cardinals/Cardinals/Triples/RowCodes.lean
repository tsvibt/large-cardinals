module

public import Cardinals.Triples.SelectedLabels

/-!
# The records needed for the set interpretation

A label has a row of members and also codes a binary relation. A cutoff
is an upper cell. The only geometric fact about rows needed below is
that the labels below each cutoff are closed under taking members.
Both bad rows and bisimulations must have actual label codes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

structure Rows (X C : Type*) where
  cell : X → C
  below : C → C → Prop
  upper : ∀ i j, ∃ c, below i c ∧ below j c
  E : X → X → Prop
  G : X → X → X → Prop
  down : ∀ {x y c}, E x y → below (cell y) c → below (cell x) c

namespace Rows
variable (F : Rows X C)

def Low (c : C) (x : X) := F.below (F.cell x) c

def Row (c : C) (P : X → Prop) :=
  ∃ r, F.cell r = c ∧ ∀ z, F.E z r ↔ F.Low c z ∧ P z

def Graph (c : C) (P : X → X → Prop) :=
  ∃ r, F.cell r = c ∧ ∀ x y, F.G r x y ↔ F.Low c x ∧ F.Low c y ∧ P x y

def Serial (r : X) := ∀ z, F.E z r → ∃ w, F.E w r ∧ F.E w z

def WF (x : X) := ∀ r, F.E x r → ¬F.Serial r

def Match (P : X → X → Prop) (x y : X) :=
  (∀ u, F.E u x → ∃ v, F.E v y ∧ P u v) ∧
  (∀ v, F.E v y → ∃ u, F.E u x ∧ P u v)

def Bisim (r : X) := ∀ x y, F.G r x y → F.Match (F.G r) x y

def Same (x y : X) := ∃ r, F.G r x y ∧ F.Bisim r

def Has (x y : X) := ∃ z, F.E z y ∧ F.Same x z

def Sub (x y : X) := ∀ z, F.E z x → F.Has z y

/-- The fixed tests for the quotient. They can be applied with any
label parameters. No closure under arbitrary external subsets is used. -/
inductive Unary (F : Rows X C) : (X → Prop) → Prop
  | adjoin (x r) : Unary F (fun z => z = x ∨ F.E z r)
  | project (r t) : Unary F (fun z => ∃ u, F.E u r ∧ F.G t u z)
  | members (x) : Unary F (fun z => F.Has z x)
  | pair (x y) : Unary F (fun z => z = x ∨ z = y)
  | union (x) : Unary F (fun z => ∃ y, F.E y x ∧ F.E z y)
  | copy (x y) : Unary F (fun z => F.E z x ∧ F.Has z y)
  | subsets (x : X) (i : C) : Unary F (fun z => F.cell z = i ∧ F.WF z ∧ F.Sub z x)
  | well : Unary F F.WF
  | level (i : C) : Unary F (fun z => F.cell z = i)

inductive Binary (F : Rows X C) : (X → X → Prop) → Prop
  | diagonal : Binary F (fun u v => u = v)
  | inverse (r) : Binary F (fun u v => F.G r v u)
  | compose (r t) : Binary F (fun u v => ∃ w, F.G r u w ∧ F.G t w v)
  | augment (x y) : Binary F (fun u v => F.Same u v ∨ (u = x ∧ v = y))

structure Codes : Prop where
  row : ∀ {P}, F.Unary P → ∀ c, F.Row c P
  graph : ∀ {P}, F.Binary P → ∀ c, F.Graph c P

variable {F} {x y : X}

theorem wf_of_members (h : ∀ u, F.E u x → F.WF u) : F.WF x := by
  intro r hx bad
  obtain ⟨u,hr,hu⟩ := bad _ hx
  exact h u hu r hr bad

theorem same_match (e : F.Same x y) : F.Match F.Same x y := by
  obtain ⟨r,t,b⟩ := e
  constructor
  · intro u hu
    obtain ⟨v,hv,g⟩ := (b _ _ t).1 _ hu
    exact ⟨v,hv,r,g,b⟩
  intro v hv
  obtain ⟨u,hu,g⟩ := (b _ _ t).2 _ hv
  exact ⟨u,hu,r,g,b⟩

end Rows

namespace Rows.Codes
variable {F : Rows X C} (h : F.Codes) {x y z : X}

include h

theorem wf_down (hx : F.WF x) (e : F.E y x) : F.WF y := by
  intro r hy bad
  obtain ⟨c,l,_⟩ := F.upper (F.cell x) (F.cell x)
  obtain ⟨t,_,spec⟩ := h.row (.adjoin x r) c
  apply hx t ((spec _).mpr ⟨l,.inl rfl⟩)
  intro z hz
  obtain ⟨lz,rfl | hz⟩ := (spec z).mp hz
  · exact ⟨y,(spec _).mpr ⟨F.down e l,.inr hy⟩,e⟩
  obtain ⟨w,hw,ew⟩ := bad z hz
  exact ⟨w,(spec _).mpr ⟨F.down ew lz,.inr hw⟩,ew⟩

theorem wf_iff (x : X) : F.WF x ↔ ∀ y, F.E y x → F.WF y :=
  ⟨fun hx _ => h.wf_down hx,wf_of_members⟩

/-- Project any bad row along a coded bisimulation, intersecting
the projection with a transitive region containing its target. -/
theorem wf_transport (e : F.Same x y) (hy : F.WF y) : F.WF x := by
  obtain ⟨t,xy,b⟩ := e
  intro r hr bad
  obtain ⟨c,l,_⟩ := F.upper (F.cell y) (F.cell y)
  obtain ⟨q,_,spec⟩ := h.row (.project r t) c
  apply hy q ((spec _).mpr ⟨l,x,hr,xy⟩)
  intro z hz
  obtain ⟨lz,u,hu,g⟩ := (spec z).mp hz
  obtain ⟨w,hw,ew⟩ := bad u hu
  obtain ⟨v,hv,wv⟩ := (b _ _ g).1 _ ew
  exact ⟨v,(spec _).mpr ⟨F.down hv lz,w,hw,wv⟩,hv⟩

end Rows.Codes
end Cardinals.Triples.Selection
end
