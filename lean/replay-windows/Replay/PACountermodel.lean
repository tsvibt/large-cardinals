module
public import Replay.TermModel
public import Replay.PAArithmetic

@[expose] public section

/-! First-order PA induction in the term model before interpreting
any of the binary functions. A finite stack of names captures every
parameter of the instance under consideration. -/
set_option autoImplicit false
namespace Replay.Host.Arith

variable {X : Type} (R : Probe X) (key : X → X → X) {ρ σ : ℕ → X}

theorem Tm.raw_of_agree (t : Tm Empty) (h : Agree t.arity ρ σ) :
    t.raw R key ρ = t.raw R key σ := by
  induction t with
  | var i => exact h i (Nat.lt_succ_self _)
  | param | zero => rfl
  | next a ih | power a ih => simp only [raw, ih h]
  | add a b ih jh | mul a b ih jh | key a b ih jh | dec a b ih jh =>
    rw [arity] at h
    simp only [raw, ih h.left, jh h.right]

variable [LinearOrder X]

theorem Fm.raw_of_agree (p : Fm Empty) (h : Agree p.arity ρ σ) :
    p.raw R key ρ ↔ p.raw R key σ := by
  induction p generalizing ρ σ with
  | lt a b | eq a b | bit _ a b =>
    rw [arity] at h
    simp only [raw, Tm.raw_of_agree R key a h.left, Tm.raw_of_agree R key b h.right]
  | same w v i j =>
    rw [arity] at h
    simp only [raw, Tm.raw_of_agree R key w h.left.left, Tm.raw_of_agree R key v h.left.right,
      Tm.raw_of_agree R key i h.right.left, Tm.raw_of_agree R key j h.right.right]
  | neg p ih => exact not_congr (ih h)
  | conj p q ih jh =>
    rw [arity] at h
    exact and_congr (ih h.left) (jh h.right)
  | imp p q ih jh =>
    rw [arity] at h
    exact imp_congr (ih h.left) (jh h.right)
  | all p ih =>
    rw [arity] at h
    exact forall_congr' fun x => ih (h.bind x)
  | ex p ih =>
    rw [arity] at h
    exact exists_congr fun x => ih (h.bind x)

end Replay.Host.Arith

namespace Replay.Host.Ground.Valid
open Arith

theorem paScheme {v : Atom → Prop} (h : Valid v) : PA.Scheme h.host h.key := by
  intro p _ ρ hz hs y
  let xs := List.ofFn (fun i : Fin (p.arity-1) => (h.onto (ρ i.val)).choose)
  have agree : Agree (p.arity-1) ρ (h.stack xs) := by
    intro i hi
    have hx : i < xs.length := by simpa [xs] using hi
    simp only [stack,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hx,
      Option.map_some,Option.getD_some,xs,List.getElem_ofFn]
    exact (h.onto (ρ i)).choose_spec.symm
  have ev (x : G) : v (.sat p (x :: xs)) ↔
      Fm.raw h.host h.key (push (h.name x) ρ) p := by
    rw [h.truth,h.stack_cons]
    exact (Fm.raw_of_agree _ _ p (agree.bind _)).symm
  obtain ⟨t,rfl⟩ := h.onto y
  let u := G.bad p xs
  have rule : v (.sat p (.zero :: xs)) →
      (v (.sat p (u :: xs)) → v (.sat p (.next u :: xs))) → v (.sat p (t :: xs)) :=
    h _ (.induction p xs t)
  exact (ev t).mp (rule ((ev .zero).mpr hz)
    (fun hu => (ev (.next u)).mpr (hs _ ((ev u).mp hu))))

end Replay.Host.Ground.Valid
