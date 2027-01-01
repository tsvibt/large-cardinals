module
public import Replay.RefCompact

@[expose] public section

/-! Uniform bounded recognition for an arbitrary single-formula
scheme. The arithmetic checker visits each constructor separately. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family

inductive Template
  | hole
  | bot
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | imp (a b : Template)
  | all (i : ℕ) (a : Template)

namespace Template

def fill : Template → Form → Form
  | .hole, f => f
  | .bot, _ => .bot
  | .mem i j, _ => .mem i j
  | .eq i j, _ => .eq i j
  | .imp a b, f => .imp (fill a f) (fill b f)
  | .all i a, f => .all i (fill a f)

def number : Template → ℕ → ℕ
  | .hole, x => x
  | .bot, _ => 1
  | .mem i j, _ => (Form.mem i j).code
  | .eq i j, _ => (Form.eq i j).code
  | .imp a b, x => impCode natOps (number a x) (number b x)
  | .all i a, x => genCode natOps i (number a x)

theorem encode (t : Template) (f : Form) : (t.fill f).code = t.number f.code := by
  induction t with
  | hole | bot | eq | mem => rfl
  | imp a b ia ib => simp only [fill,Form.code,ia,ib]; rfl
  | all i a ih => simp only [fill,Form.code,ih]; rfl

theorem decode_number (t : Template) (x : ℕ) : decode (t.number x) = t.fill (decode x) := by
  induction t with
  | hole => rfl
  | bot => exact decode_one
  | eq | mem => simp only [number,decode_code,fill]
  | imp a b ia ib => rw [number,decode_imp,ia,ib,fill]
  | all i a ih => rw [number,decode_gen,ih,fill]

end Template
end Replay.Refutation.Hilbert
