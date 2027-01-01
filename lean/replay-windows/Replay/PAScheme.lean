module
public import Replay.PAArithmetic

@[expose] public section

/-! Translate every induction in the semiring argument back to pure
first-order PA. A shared enumeration supplies all the parameters. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

variable {X V : Type} [LinearOrder X] [CommSemiring X] {A : Probe X} {a : X → X → X}
  {ρ : ℕ → X} [Frame X V]

omit [LinearOrder X] in
theorem Term.reify (ho : A.ops = ops X) (a : X → X → X) (onto : Function.Surjective ρ)
    {f : V → X} (ht : Term X f) :
    ∃ t : Tm Empty, PureTm t ∧ ∀ v, t.raw A a (Frame.read ρ v) = f v := by
  induction ht with
  | input | top => exact ⟨.var 0,trivial,fun _ => rfl⟩
  | @const W fw c =>
    obtain ⟨i,rfl⟩ := onto c
    obtain ⟨j,hj⟩ := fw.tail i
    exact ⟨.var j,trivial,hj ρ⟩
  | lift _ ih =>
    obtain ⟨t,ht,h⟩ := ih
    exact ⟨t.up,ht.up,fun v => (raw_up A a _ _ t).trans (h v.2)⟩
  | add _ _ ih jh =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := jh
    exact ⟨.add t u,⟨ht,hu⟩,fun v => by rw [Tm.raw,h,g,ho]; rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := jh
    exact ⟨.mul t u,⟨ht,hu⟩,fun v => by rw [Tm.raw,h,g,ho]; rfl⟩

theorem Form.reify (ho : A.ops = ops X) (a : X → X → X) (onto : Function.Surjective ρ)
    {p : V → Prop} (hp : Form X p) :
    ∃ t : Fm Empty, Pure t ∧ ∀ v, t.raw A a (Frame.read ρ v) ↔ p v := by
  induction hp with
  | lt hf hg =>
    obtain ⟨f,hf,h⟩ := hf.reify ho a onto
    obtain ⟨g,hg,e⟩ := hg.reify ho a onto
    exact ⟨.lt f g,⟨hf,hg⟩,fun v => by rw [Fm.raw,h,e]⟩
  | le hf hg =>
    obtain ⟨f,hf,h⟩ := hf.reify ho a onto
    obtain ⟨g,hg,e⟩ := hg.reify ho a onto
    exact ⟨.neg (.lt g f),⟨hg,hf⟩,fun v => by rw [Fm.raw,Fm.raw,h,e,not_lt]⟩
  | eq hf hg =>
    obtain ⟨f,hf,h⟩ := hf.reify ho a onto
    obtain ⟨g,hg,e⟩ := hg.reify ho a onto
    exact ⟨.eq f g,⟨hf,hg⟩,fun v => by rw [Fm.raw,h,e]⟩
  | neg _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    exact ⟨.neg p,hp,fun v => not_congr (h v)⟩
  | conj _ _ ih jh =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,e⟩ := jh
    exact ⟨.conj p q,⟨hp,hq⟩,fun v => and_congr (h v) (e v)⟩
  | disj _ _ ih jh =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,e⟩ := jh
    exact ⟨.imp (.neg p) q,⟨hp,hq⟩,fun v => by rw [Fm.raw,Fm.raw,h,e]; exact or_iff_not_imp_left.symm⟩
  | imp _ _ ih jh =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,e⟩ := jh
    exact ⟨.imp p q,⟨hp,hq⟩,fun v => imp_congr (h v) (e v)⟩
  | all _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    exact ⟨.all p,hp,fun v => forall_congr' fun x => h (x,v)⟩
  | ex _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    exact ⟨.ex p,hp,fun v => exists_congr fun x => h (x,v)⟩

theorem Scheme.induction [Countable X] (ind : Scheme A a) (ho : A.ops = ops X) :
    Induction X := by
  obtain ⟨e,he⟩ := exists_surjective_nat X
  intro p hp h0 hs x
  obtain ⟨t,ht,h⟩ := hp.reify ho a he
  have i := ind t ht e
  rw [ho] at i
  exact (h x).mp (i ((h _).mpr h0) (fun j hj => (h _).mpr (hs j ((h j).mp hj))) x)

end Replay.Host.PA
