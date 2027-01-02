module
public import Replay.PAExpansion

@[expose] public section
/-! A finite parameter list suffices for each individual PA.Form.
This replaces the surjection used by Replay.PAScheme. -/
namespace ReplaySteel.FiniteParameters
open Replay.Host Replay.Host.Arith Replay.Host.PA
variable {X W : Type} {P Q R : (ℕ → X) → Prop}

def Supported (P : (ℕ → X) → Prop) :=
  ∃ s : List X, ∀ ρ : ℕ → X, (∀ x ∈ s, ∃ i, ρ i = x) → P ρ

theorem pure (h : ∀ ρ, P ρ) : Supported P := ⟨[],fun ρ _ => h ρ⟩

theorem Supported.map (h : Supported P) (f : ∀ ρ, P ρ → Q ρ) : Supported Q := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun ρ e => f ρ (hs ρ e)⟩

theorem Supported.zip (h : Supported P) (g : Supported Q) (f : ∀ ρ, P ρ → Q ρ → R ρ) :
    Supported R := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  exact ⟨s ++ t,fun ρ e => f ρ (hs ρ fun x hx => e x (List.mem_append_left _ hx))
    (ht ρ fun x hx => e x (List.mem_append_right _ hx))⟩

theorem Supported.realize (h : Supported P) (z : X) : ∃ ρ, P ρ := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun i => s.getD i z,hs _ ?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  exact ⟨i,by simp [List.getD_eq_getElem?_getD,hi]⟩

variable [CommSemiring X] {A : Probe X} (ho : A.ops = ops X) (a : X → X → X) [Frame X W]
include ho

theorem term {f : W → X} (ht : Term X f) :
    Supported fun ρ => ∃ t : Tm Empty, PureTm t ∧ ∀ v, t.raw A a (Frame.read ρ v) = f v := by
  induction ht with
  | input | top => exact pure fun _ => ⟨.var 0,trivial,fun _ => rfl⟩
  | @const U fw c =>
    refine ⟨[c],fun ρ h => ?_⟩
    obtain ⟨i,e⟩ := h c (by simp)
    obtain ⟨j,hj⟩ := fw.tail i
    exact ⟨.var j,trivial,fun v => (hj ρ v).trans e⟩
  | lift _ ih =>
    apply ih.map
    rintro ρ ⟨t,ht,h⟩
    exact ⟨t.up,ht.up,fun v => (raw_up A a _ _ t).trans (h v.2)⟩
  | add _ _ ih jh =>
    apply ih.zip jh
    rintro ρ ⟨t,ht,h⟩ ⟨u,hu,g⟩
    exact ⟨.add t u,⟨ht,hu⟩,fun v => by rw [Tm.raw,h,g,ho]; rfl⟩
  | mul _ _ ih jh =>
    apply ih.zip jh
    rintro ρ ⟨t,ht,h⟩ ⟨u,hu,g⟩
    exact ⟨.mul t u,⟨ht,hu⟩,fun v => by rw [Tm.raw,h,g,ho]; rfl⟩

variable [LinearOrder X]

theorem form {p : W → Prop} (hp : Form X p) :
    Supported fun ρ => ∃ t : Fm Empty, Pure t ∧ ∀ v, t.raw A a (Frame.read ρ v) ↔ p v := by
  induction hp with
  | lt hf hg =>
    apply (term ho a hf).zip (term ho a hg)
    rintro ρ ⟨f,hf,h⟩ ⟨g,hg,e⟩
    exact ⟨.lt f g,⟨hf,hg⟩,fun v => by rw [Fm.raw,h,e]⟩
  | le hf hg =>
    apply (term ho a hf).zip (term ho a hg)
    rintro ρ ⟨f,hf,h⟩ ⟨g,hg,e⟩
    exact ⟨.neg (.lt g f),⟨hg,hf⟩,fun v => by rw [Fm.raw,Fm.raw,h,e,not_lt]⟩
  | eq hf hg =>
    apply (term ho a hf).zip (term ho a hg)
    rintro ρ ⟨f,hf,h⟩ ⟨g,hg,e⟩
    exact ⟨.eq f g,⟨hf,hg⟩,fun v => by rw [Fm.raw,h,e]⟩
  | neg _ ih =>
    apply ih.map
    rintro ρ ⟨p,hp,h⟩
    exact ⟨.neg p,hp,fun v => not_congr (h v)⟩
  | conj _ _ ih jh =>
    apply ih.zip jh
    rintro ρ ⟨p,hp,h⟩ ⟨q,hq,e⟩
    exact ⟨.conj p q,⟨hp,hq⟩,fun v => and_congr (h v) (e v)⟩
  | disj _ _ ih jh =>
    apply ih.zip jh
    rintro ρ ⟨p,hp,h⟩ ⟨q,hq,e⟩
    exact ⟨.imp (.neg p) q,⟨hp,hq⟩,fun v => by rw [Fm.raw,Fm.raw,h,e]; exact or_iff_not_imp_left.symm⟩
  | imp _ _ ih jh =>
    apply ih.zip jh
    rintro ρ ⟨p,hp,h⟩ ⟨q,hq,e⟩
    exact ⟨.imp p q,⟨hp,hq⟩,fun v => imp_congr (h v) (e v)⟩
  | all _ ih =>
    apply ih.map
    rintro ρ ⟨p,hp,h⟩
    exact ⟨.all p,hp,fun v => forall_congr' fun x => h (x,v)⟩
  | ex _ ih =>
    apply ih.map
    rintro ρ ⟨p,hp,h⟩
    exact ⟨.ex p,hp,fun v => exists_congr fun x => h (x,v)⟩

theorem induction_of_scheme (ind : PA.Scheme A a) : Induction X := by
  intro p hp h0 hs x
  obtain ⟨ρ,t,ht,h⟩ := (form ho a hp).realize 0
  have i := ind t ht ρ
  rw [ho] at i
  exact (h x).mp (i ((h _).mpr h0) (fun j hj => (h _).mpr (hs j ((h j).mp hj))) x)

end ReplaySteel.FiniteParameters
