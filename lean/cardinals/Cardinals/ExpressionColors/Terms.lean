module

public import Cardinals.Triples.Basic

/-! Raw expressions and contexts, following finiteness-in-PA.md §§1 and 3. -/
@[expose] public section
namespace Cardinals.ExpressionColors

inductive Term (ι : Type)
  | e
  | letter (i : ι)
  | mul (x y : Term ι)

variable {ι α : Type}

def Term.eval (T : Triples.Table α 3) (g : ι → α) : Term ι → α
  | .e => T.e
  | .letter i => g i
  | .mul x y => T.op (x.eval T g) (y.eval T g)

def Term.cube (x y : Term ι) := x.mul (x.mul (x.mul y))

/-- Constructors add the node nearest the hole. -/
inductive Ctx (ι : Type)
  | hole
  | left (C : Ctx ι) (y : Term ι)
  | right (C : Ctx ι) (y : Term ι)

def Ctx.fill : Ctx ι → Term ι → Term ι
  | .hole, x => x
  | .left C y, x => C.fill (x.mul y)
  | .right C y, x => C.fill (y.mul x)

def Same (h : Term ι → Nat) (x y : Term ι) : Prop :=
  ∀ C : Ctx ι, h (C.fill x) = h (C.fill y)

theorem Same.color {h : Term ι → Nat} {x y} (p : Same h x y) : h x = h y := p .hole

theorem Same.mul {h : Term ι → Nat} {x x' y y'} (p : Same h x x') (q : Same h y y') :
    Same h (x.mul y) (x'.mul y') :=
  fun C => (p (.left C y)).trans (q (.right C x'))

def contextSetoid (h : Term ι → Nat) : Setoid (Term ι) where
  r := Same h
  iseqv := ⟨fun _ _ => rfl, fun p C => (p C).symm, fun p q C => (p C).trans (q C)⟩

/-- Global (C0)–(C2). Letter constraints are separate. -/
structure Rules (s : Nat) (h : Term ι → Nat) : Prop where
  bound : ∀ x, h x ≤ s
  unit : ∀ x, Same h (.mul .e x) x
  zero : ∀ x, Same h (.mul x .e) .e
  ld : ∀ x y z, Same h (.mul x (.mul y z)) (.mul (.mul x y) (.mul x z))
  closed : ∀ x y, h y = s → h (.mul x y) = s
  test : ∀ x y, h (x.cube y) = s ↔ h x ≤ h y

end Cardinals.ExpressionColors
