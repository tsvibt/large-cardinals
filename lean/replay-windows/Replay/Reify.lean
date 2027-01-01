module
public import Replay.Peano
public import Replay.Parameters

@[expose] public section

/-! Every use of induction in the host comes from an ordinary
parameter-free formula with a valuation supplying the parameters.
The countable enumeration is common to all constituent subformulas. -/
set_option autoImplicit false
namespace Replay.Host
open Arith

variable {X V : Type} [LinearOrder X] {R : Probe X} {B : Binary R} [Frame X V]
  {ρ : ℕ → X}

theorem Binary.Term.reify (onto : Function.Surjective ρ)
    {f : V → X} (ht : B.Term f) :
    ∃ t : Tm Empty, ∀ v, t.eval B Empty.elim (Frame.read ρ v) = f v := by
  induction ht with
  | input | top => exact ⟨.var 0,fun _ => rfl⟩
  | @const W fw c =>
    obtain ⟨i,rfl⟩ := onto c
    obtain ⟨j,hj⟩ := fw.tail i
    exact ⟨.var j,hj ρ⟩
  | lift _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨t.up,fun v => (Tm.eval_up B Empty.elim _ _ t).trans (h v.2)⟩
  | next _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨.next t,fun v => congrArg R.ops.next (h v)⟩
  | power _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨.power t,fun v => congrArg R.exp (h v)⟩
  | add _ _ ih jh =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,g⟩ := jh
    exact ⟨.add t u,fun v => congrArg₂ R.ops.plus (h v) (g v)⟩
  | mul _ _ ih jh =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,g⟩ := jh
    exact ⟨.mul t u,fun v => congrArg₂ R.ops.times (h v) (g v)⟩
  | key _ _ ih jh =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,g⟩ := jh
    exact ⟨.key t u,fun v => congrArg₂ B.key (h v) (g v)⟩
  | dec _ _ ih jh =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,g⟩ := jh
    exact ⟨.dec t u,fun v => congrArg₂ R.dec (h v) (g v)⟩

theorem Binary.Form.reify (onto : Function.Surjective ρ)
    {p : V → Prop} (hp : B.Form p) :
    ∃ t : Fm Empty, ∀ v, t.eval B Empty.elim (Frame.read ρ v) ↔ p v := by
  induction hp with
  | lt hf hg =>
    obtain ⟨f,h⟩ := hf.reify onto
    obtain ⟨g,e⟩ := hg.reify onto
    exact ⟨.lt f g,fun v => by rw [Fm.eval,h,e]⟩
  | eq hf hg =>
    obtain ⟨f,h⟩ := hf.reify onto
    obtain ⟨g,e⟩ := hg.reify onto
    exact ⟨.eq f g,fun v => by rw [Fm.eval,h,e]⟩
  | bit b hf hg =>
    obtain ⟨f,h⟩ := hf.reify onto
    obtain ⟨g,e⟩ := hg.reify onto
    exact ⟨.bit b f g,fun v => by rw [Fm.eval,h,e]⟩
  | same hf hg hi hj =>
    obtain ⟨f,h⟩ := hf.reify onto
    obtain ⟨g,e⟩ := hg.reify onto
    obtain ⟨i,r⟩ := hi.reify onto
    obtain ⟨j,s⟩ := hj.reify onto
    exact ⟨.same f g i j,fun v => by rw [Fm.eval,h,e,r,s]⟩
  | neg _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.neg p,fun v => not_congr (h v)⟩
  | conj _ _ ih jh =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,e⟩ := jh
    exact ⟨.conj p q,fun v => and_congr (h v) (e v)⟩
  | imp _ _ ih jh =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,e⟩ := jh
    exact ⟨.imp p q,fun v => imp_congr (h v) (e v)⟩
  | all _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.all p,fun v => forall_congr' fun x => h (x,v)⟩
  | ex _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.ex p,fun v => exists_congr fun x => h (x,v)⟩

theorem Arith.Scheme.induction [Countable X] (scheme : Scheme B) : B.Induction := by
  let _ : Nonempty X := ⟨R.ops.base⟩
  obtain ⟨e,he⟩ := exists_surjective_nat X
  intro p hp h0 hs x
  obtain ⟨t,ht⟩ := hp.reify he
  exact (ht x).mp (scheme t e ((ht _).mpr h0)
    (fun i hi => (ht _).mpr (hs i ((ht i).mp hi))) x)

theorem standardScheme : ∀ {R : Probe ℕ} (B : Binary R),
    R.ops.base = 0 → R.ops.next = Nat.succ → Arith.Scheme B := by
  intro R B z s p ρ h0 hs
  rw [z] at h0
  rw [s] at hs
  exact Nat.rec h0 hs

end Replay.Host
