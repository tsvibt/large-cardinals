module

public import Cardinals.Triples.Numbering

/-!
# Extracting the finite table inside a membership model

Use only the first moves of labels. Left distributivity transports the
entire label orbit. Consequently a row cutting just above the fourth point
gives a uniformly short generator, even if unrestricted orbits have no
external finite bound. The same calculation propagates the bound through
the internally generated algebra by Separation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Internal
open Omega

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
variable {A e m c G S x y z : V}

/-- The first-move laws at one width. The graph c selects a label cutting
just above the first move of its input. No external well-order on levels
is required. -/
structure Moves (A e m c : V) where
  d : V → SetTheory.Ordinal V
  closed : Closed e m A
  unit : ∀ x ∈ A, mul m e x = x
  zero : ∀ x ∈ A, mul m x e = e
  ld : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    mul m x (mul m y z) = mul m (mul m x y) (mul m x z)
  top : ∀ x ∈ A, d x ≤ d e
  unique : ∀ x ∈ A, d x = d e → x = e
  mono : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, d y ≤ d z → d (mul m x y) ≤ d (mul m x z)
  fix : ∀ x ∈ A, ∀ y ∈ A, d y < d x → d (mul m x y) = d y
  raise : ∀ x ∈ A, ∀ y ∈ A, d x ≤ d y → d y < d e → d y < d (mul m x y)
  cuts : ∀ z ∈ A, d z < d e → c ‘ z ∈ A ∧ ∀ y ∈ A,
    (d y ≤ d z → d (mul m (c ‘ z) y) = d y) ∧ (d z < d y → mul m (c ‘ z) y = e)

def orbit (m x : V) (r : ℕ) := (mul m x)^[r] x
def Short (m e x : V) : Prop := orbit m x 4 = e

instance short_definable : ℒₛₑₜ-relation₃[V] Short := by
  change ℒₛₑₜ-relation₃ (fun m e x : V => mul m x (mul m x (mul m x (mul m x x))) = e)
  definability

def clip (m c x : V) := mul m (c ‘ (orbit m x 3)) x

instance clip_definable : ℒₛₑₜ-function₃[V] clip := by
  change ℒₛₑₜ-function₃ (fun m c x : V => mul m (c ‘ (mul m x (mul m x (mul m x x)))) x)
  definability

namespace Moves
variable (a : Moves A e m c)
include a

theorem iter_mem (hx : x ∈ A) (hy : y ∈ A) (r : ℕ) : (mul m x)^[r] y ∈ A := by
  induction r with
  | zero => exact hy
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact a.closed.2 _ hx _ ih

theorem transport (hx : x ∈ A) (hy : y ∈ A) (r : ℕ) :
    orbit m (mul m x y) r = mul m x (orbit m y r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold orbit at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      a.ld x hx y hy _ (a.iter_mem hy hy r)]

theorem short_mul (hx : x ∈ A) (hy : y ∈ A) (h : Short m e y) :
    Short m e (mul m x y) := by
  unfold Short at *
  rw [a.transport hx hy, h, a.zero _ hx]

theorem short_hull (g : Hull A e m S G) (h : ∀ x ∈ S, Short m e x) :
    ∀ x ∈ G, Short m e x := by
  obtain ⟨T,t⟩ := separation_exists A (Short m e) (by definability)
  have sub : G ⊆ T := by
    apply g.least T (fun x hx => ((t x).mp hx).1)
      (fun x hx => (t x).mpr ⟨g.sub _ (g.seeds _ hx),h _ hx⟩)
    refine ⟨(t _).mpr ⟨a.closed.1,?_⟩,?_⟩
    · exact Function.iterate_fixed (a.unit _ a.closed.1) 4
    intro x hx y hy
    have xa := ((t x).mp hx).1
    obtain ⟨ya,s⟩ := (t y).mp hy
    exact (t _).mpr ⟨a.closed.2 _ xa _ ya,a.short_mul xa ya s⟩
  exact fun x hx => ((t x).mp (sub x hx)).2

theorem iter_mono (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (h : a.d y ≤ a.d z) (r : ℕ) :
    a.d ((mul m x)^[r] y) ≤ a.d ((mul m x)^[r] z) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact a.mono x hx _ (a.iter_mem hx hy r) _ (a.iter_mem hx hz r) ih

theorem iter_fix (hx : x ∈ A) (hy : y ∈ A) (h : a.d y < a.d x) (r : ℕ) :
    a.d ((mul m x)^[r] y) = a.d y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', a.fix _ hx _ (a.iter_mem hx hy r) (ih ▸ h),ih]

theorem compare (hx : x ∈ A) (hy : y ∈ A) (s : Short m e x) :
    (mul m x)^[4] y = e ↔ a.d x ≤ a.d y := by
  constructor
  · intro eq
    by_contra! h
    have t := a.iter_fix hx hy h 4
    rw [eq] at t
    exact (h.trans_le (a.top _ hx)).ne t.symm
  intro h
  apply a.unique _ (a.iter_mem hx hy 4)
  apply le_antisymm (a.top _ (a.iter_mem hx hy 4))
  exact (show (mul m x)^[4] x = e from s) ▸ a.iter_mono hx hx hy h 4

variable (g : Hull A e m S G) (s : ∀ x ∈ G, Short m e x)

def prod (h : Closed e m G) (x y : Member G) : Member G :=
  ⟨mul m x.val y.val,h.2 _ x.property _ y.property⟩

include s in
theorem test (x y : Member G) :
    (prod g.closed x)^[4] y = (⟨e,g.closed.1⟩ : Member G) ↔ a.d x.val ≤ a.d y.val := by
  rw [Subtype.ext_iff]
  exact a.compare (g.sub _ x.property) (g.sub _ y.property) (s _ x.property)

def table (a : Moves A e m c) (g : Hull A e m S G) (s : ∀ x ∈ G, Short m e x) :
    Table (Member G) 4 where
  e := ⟨e,g.closed.1⟩
  op := prod g.closed
  unit_left x := Subtype.ext (a.unit _ (g.sub _ x.property))
  zero_right x := Subtype.ext (a.zero _ (g.sub _ x.property))
  ld x y z := Subtype.ext (a.ld _ (g.sub _ x.property) _ (g.sub _ y.property) _ (g.sub _ z.property))
  refl x := (a.test g s x x).mpr le_rfl
  trans {x y z} u v := (a.test g s x z).mpr (((a.test g s x y).mp u).trans ((a.test g s y z).mp v))
  total x y := (le_total (a.d x.val) (a.d y.val)).imp (a.test g s x y).mpr (a.test g s y x).mpr

theorem tie (x y : Member G) (h : a.d x.val = a.d y.val) :
    (a.table g s).tie x y :=
  ⟨(a.test g s x y).mpr h.le,(a.test g s y x).mpr h.ge⟩

theorem lt (x y : Member G) (h : a.d x.val < a.d y.val) :
    (a.table g s).lt x y := fun r => h.not_ge ((a.test g s y x).mp r)

theorem extensive (hx : x ∈ A) (hy : y ∈ A) : a.d y ≤ a.d (mul m x y) := by
  rcases lt_or_ge (a.d y) (a.d x) with h | h
  · exact (a.fix _ hx _ hy h).symm.le
  rcases (a.top y hy).eq_or_lt with ht | ht
  · rw [a.unique _ hy ht,a.zero _ hx]
  exact (a.raise _ hx _ hy h ht).le

/-- Only the last point needs an explicit strict bound. -/
theorem clipped (hx : x ∈ A) (ht : a.d (orbit m x 3) < a.d e) :
    clip m c x ∈ A ∧ Short m e (clip m c x) ∧
    ∀ r : ℕ, r ≤ 3 → a.d (orbit m (clip m c x) r) = a.d (orbit m x r) := by
  have mono : Monotone (fun r => a.d (orbit m x r)) := by
    apply monotone_nat_of_le_succ
    intro r
    unfold orbit
    rw [Function.iterate_succ_apply']
    exact a.extensive hx (a.iter_mem hx hx r)
  obtain ⟨pc,cut⟩ := a.cuts (orbit m x 3) (a.iter_mem hx hx 3) ht
  refine ⟨a.closed.2 _ pc _ hx,?_,?_⟩
  · unfold Short clip
    rw [a.transport pc hx]
    apply (cut _ (a.iter_mem hx hx 4)).2
    exact a.raise _ hx _ (a.iter_mem hx hx 3) (mono (Nat.zero_le 3)) ht
  intro r hr
  unfold clip
  rw [a.transport pc hx]
  exact (cut _ (a.iter_mem hx hx r)).1 (mono hr)

/-- The uncut row runs through four given ordinary levels. -/
def Tracks (x b₀ b₁ b₂ b₃ : V) : Prop :=
  x ∈ A ∧ a.d (orbit m x 3) < a.d e ∧
    (a.d x).val = b₀ ∧ (a.d (orbit m x 1)).val = b₁ ∧
    (a.d (orbit m x 2)).val = b₂ ∧ (a.d (orbit m x 3)).val = b₃

theorem Tracks.clip {b₀ b₁ b₂ b₃ : V}
    (h : a.Tracks x b₀ b₁ b₂ b₃) :
    Internal.clip m c x ∈ A ∧ Short m e (Internal.clip m c x) ∧
      a.Tracks (Internal.clip m c x) b₀ b₁ b₂ b₃ := by
  obtain ⟨hx,ht,p,q,r,s⟩ := h
  obtain ⟨hc,sh,v⟩ := a.clipped hx ht
  refine ⟨hc,sh,hc,?_,?_,?_,?_,?_⟩
  · rw [v 3 le_rfl]; exact ht
  · exact (congrArg SetTheory.Ordinal.val (v 0 (by decide))).trans p
  · rw [v 1 (by decide)]; exact q
  · rw [v 2 (by decide)]; exact r
  · rw [v 3 le_rfl]; exact s

end Moves
end Cardinals.Triples.Internal
end

