module

public import Cardinals.Triples.HigherPower

/-! Reflect whole lists of higher-order tests simultaneously on every smaller tuple. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

namespace Higher
open CodedPair

abbrev Query := ℕ × SetTheorySemisentence 4

def Query.form (q : Query) := localTest q.2 q.1

def same : List Query → SetTheorySemisentence 2
  | [] => ⊤
  | q :: qs =>
    (“s t. ∀ p ∈ s, ∀ x ∈ s, ∀ y ∈ s, !q.form s p x y ↔ !q.form t p x y” :
      SetTheorySemisentence 2) ⋏ same qs

def Match (qs : List Query) (s t : V) : Prop :=
  ∀ q ∈ qs, ∀ p ∈ s, ∀ x ∈ s, ∀ y ∈ s,
    ((V ⊧/![s,p,x,y] q.form) ↔ (V ⊧/![t,p,x,y] q.form))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem same_iff (qs : List Query) (s t : V) : (V ⊧/![s,t] (same qs)) ↔ Match qs s t := by
  induction qs with
  | nil => simp [same,Match]
  | cons q qs ih =>
    simp [same,ih,Match]

/-- At each step P is evaluated *inside* the current domain, while
the comparison of higher-order tests uses the actual power sets. -/
def returns (qs : List Query) (P : SetTheorySemisentence 1) : SetTheorySemisentence 1 :=
  “a. ∀ p ∈ a, ∃ b ∈ a, p ∈ b ∧ !(within P) b a ∧ !(same qs) b a”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem returns_iff (qs : List Query) (P : SetTheorySemisentence 1) (a : V) :
    (V ⊧/![a] (returns qs P)) ↔
      ∀ p ∈ a, ∃ b ∈ a, p ∈ b ∧ (V ⊧/![b,a] (within P)) ∧ Match qs b a := by
  simp [returns]

theorem reflect {A D : V} (h : TwinRegions A D) (qs : List Query)
    (P : SetTheorySemisentence 1) (hit : V ⊧/![A,D] (within P)) :
    V ⊧/![A] (returns qs P) := by
  apply (returns_iff qs P A).mpr
  intro p hp
  have cmp := h.twins.one “a p. ∃ b ∈ a, p ∈ b ∧ !(within P) b a ∧ !(same qs) b a” hp
  simp at cmp
  exact cmp.mpr ⟨A,h.below,hp,hit,fun q _ _ u _ x _ y => h.twins.three q.form u x y⟩

variable {U W : Type} [SetStructure U] [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → V} {w : W} {D : V} (a : AmbientPair j i w D)
include a

theorem match_inside (qs : List Query) {b : W} (eq : Match qs (i b) (i w)) :
    Match qs b w := by
  intro q h p hp x hx y hy
  exact (local_absolute a q.2 q.1 _ _ _ _).trans
    ((eq q h _ ((a.membership _ _).mpr hp) _ ((a.membership _ _).mpr hx) _
      ((a.membership _ _).mpr hy)).trans (local_absolute a q.2 q.1 _ _ _ _).symm)

theorem return_step (qs : List Query) (P : SetTheorySemisentence 1) (hit : W ⊧/![w] P) :
    W ⊧/![w] (returns qs P) := by
  have names : Names i D ![w] ![i w,D] :=
    Names.push (show Names i D ![] ![D] from ⟨fun z => Fin.elim0 z,rfl⟩) w
  have high := (range_iff a.injective (fun x y => (a.membership x y).symm) a.code P names).mp hit
  have out := reflect a.regions qs P high
  apply (returns_iff qs P w).mpr
  intro p hp
  obtain ⟨z,hz,pz,yes,eq⟩ := (returns_iff _ _ _).mp out _ ((a.membership _ _).mpr hp)
  obtain ⟨b,hb,rfl⟩ := a.initial w hz
  refine ⟨b,hb,(a.membership _ _).mp pz,?_,match_inside a qs eq⟩
  exact (absolute a P ![b,w]).mpr (by simpa using yes)
end Higher

end Cardinals.Triples
end
