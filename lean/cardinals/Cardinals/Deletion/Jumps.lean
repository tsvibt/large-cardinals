module

public import Init

/-! Normal-forms.md §1. Bounded subsets of Nat represent finite chains
and finite label sets. Function values outside the stated domains are
padding. In particular only eligible pairs have a product. -/

@[expose] public section

namespace Cardinals.Deletion

structure System where
  point : Nat → Prop
  label : Nat → Prop
  c : Nat → Nat
  A : Nat → Nat
  B : Nat → Nat
  act : Nat → Nat → Nat
  mul : Nat → Nat → Nat

def Consecutive (P : Nat → Prop) (b t : Nat) : Prop :=
  P b ∧ P t ∧ b < t ∧ ∀ i, P i → b < i → i < t → False

def Many (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ m : Nat → Nat, (∀ i < n, P (m i)) ∧
    ∀ i j, i < j → j < n → m i < m j

namespace System

variable (J : System)

def Input (f i : Nat) : Prop := J.point i ∧ i ≤ J.A f

def Eligible (f g : Nat) : Prop := J.label f ∧ J.label g ∧ J.B g < J.A f

def Product (f g h : Nat) : Prop := J.Eligible f g ∧ J.mul f g = h

structure Jump (f : Nat) : Prop where
  crit : J.Input f (J.c f)
  last : J.point (J.A f)
  top : J.act f (J.A f) = J.B f
  closed : ∀ i, J.Input f i → J.point (J.act f i)
  strict : ∀ i j, J.Input f i → J.Input f j → i < j → J.act f i < J.act f j
  fix : ∀ i, J.point i → i < J.c f → J.act f i = i
  leap : J.A f < J.act f (J.c f)

structure Copy (f g h : Nat) : Prop where
  label : J.label h
  crit : J.c h = J.act f (J.c g)
  last : J.A h = J.act f (J.A g)
  top : J.B h = J.act f (J.B g)
  square : ∀ i, J.Input g i → J.act h (J.act f i) = J.act f (J.act g i)

structure Laws : Prop where
  finite : ∃ N, (∀ i, J.point i → i ≤ N) ∧ (∀ f, J.label f → f ≤ N)
  jump : ∀ f, J.label f → J.Jump f
  copy : ∀ f g, J.Eligible f g → J.Copy f g (J.mul f g)
  inj : ∀ f g r, J.Eligible f g → J.Eligible f r → J.mul f g = J.mul f r → g = r
  low : ∀ f g, J.Eligible f g → J.B g < J.c f → J.mul f g = g
  dist : ∀ f g r, J.Eligible f g → J.Eligible g r →
    J.mul f (J.mul g r) = J.mul (J.mul f g) (J.mul f r)

variable {J} {f g r : Nat}

theorem Jump.up (h : J.Jump f) : J.A f < J.B f := by
  rw [← h.top]
  have hc := h.crit.2
  by_cases e : J.c f = J.A f
  · exact e ▸ h.leap
  exact Nat.lt_trans h.leap (h.strict _ _ h.crit ⟨h.last, Nat.le_refl _⟩ (by omega))

/-- Every product used by distributivity lies in the partial domain. -/
theorem Laws.triple (L : J.Laws) (fg : J.Eligible f g) (gr : J.Eligible g r) :
    J.Eligible f (J.mul g r) ∧ J.Eligible f r ∧
    J.Eligible (J.mul f g) (J.mul f r) := by
  have F := L.jump f fg.1
  have G := L.jump g gr.1
  have R := L.jump r gr.2.1
  have br := R.closed _ ⟨R.last, Nat.le_refl _⟩
  rw [R.top] at br
  have a := Nat.lt_trans G.up fg.2.2
  have b := Nat.lt_trans gr.2.2 a
  have fr : J.Eligible f r := ⟨fg.1, gr.2.1, b⟩
  refine ⟨⟨fg.1, (L.copy _ _ gr).label, ?_⟩, fr,
    (L.copy _ _ fg).label, (L.copy _ _ fr).label, ?_⟩
  · rw [(L.copy _ _ gr).top]
    apply Nat.lt_trans _ fg.2.2
    rw [← G.top]
    exact G.strict _ _ ⟨br, Nat.le_of_lt gr.2.2⟩ ⟨G.last, Nat.le_refl _⟩ gr.2.2
  · rw [(L.copy _ _ fr).top, (L.copy _ _ fg).last]
    exact F.strict _ _ ⟨br, Nat.le_of_lt b⟩ ⟨G.last, Nat.le_of_lt a⟩ gr.2.2

variable (J)

def Undo (y x : Nat) : Prop :=
  x < y ∧ ∃ f, J.label f ∧ J.Input f x ∧ J.act f x = y

inductive Path : Nat → Nat → Prop where
  | refl (x) : Path x x
  | step {x y z} : J.Undo x y → Path y z → Path x z

def Root (x : Nat) : Prop := J.point x ∧ ∀ y, J.Undo x y → False

def Unique : Prop := ∀ x, J.point x →
  ∃ b, J.Root b ∧ J.Path x b ∧ ∀ t, J.Root t → J.Path x t → t = b

def Supply (P : Nat → Prop) : Prop :=
  ∀ b t, Consecutive P b t → ∀ a, J.point a → a < b →
    ∃ f, J.label f ∧ J.c f = a ∧ J.A f = b ∧ J.B f < t

def Witness (n : Nat) : Prop :=
  J.Laws ∧ J.Unique ∧ Many n J.Root ∧ J.Supply J.Root

/-- Extra properties attained by deletion. -/
def Strong (n : Nat) : Prop :=
  J.Witness n ∧ (∀ f, J.label f → J.c f < J.A f) ∧
    ∀ f, J.label f → J.B f = f

end System

def UNF : Prop := ∀ n : Nat, 0 < n → ∃ J : System, J.Witness n

end Cardinals.Deletion
