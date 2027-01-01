module

public import Cardinals.Triples.RowLabels
public import Cardinals.Triples.InternalCommandsBottom

/-!
# Bottom induction for every selected positive record

A selected base and a denial of failed steps force truth on every
bottom label. Realize them together with a purported rejection and
apply the numerical descent on that very column. The value assigned
to the rejected name need not be fixed before choosing the trial.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Code Code.Internal


structure RowTrial (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  g : M
  e : M
  s : M
  t : Valid false g e s
  H : M
  B : M
  S : M
  h : M
  r : M
  a : M
  n : M
  L : Slots t (point t B H)
  A : RankTest (L.prod (numbers t B H)) r
  prev : Available t H (h+1) B S
  room : r+1+1 ≤ h
  valid : L.valid (point t S 0) a
  present : Present t H B (point t S 0) n

def RowTrial.Decodes (d : RowTrial M) (T : Trials M) (w base cmd neg : M) :=
  (T.sat w base → d.A.holds d.S ⟪d.a,0⟫) ∧
  (T.sat w cmd → (Bottom.failedStep d.A).command.holds d.S d.a) ∧
  (T.sat w neg → d.A.K.holds d.S ⟪d.a,d.n⟫)

variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {s : M}

/-- The failed-step command can have additional eligibility conditions
and package entries. Only the two relevant signs are extracted. -/
structure StepTest (L : D.Cells) (Q : Requests M) (T : Trials M) (s : M) (r : D.Label) where
  pos : D.Label → M
  neg : D.Label → M
  cmd : M
  ready : ∀ p ∈ Q.need ⟪0,cmd⟫, Q.chosen T s p
  rule : Q.Rule T cmd
  unpack : ∀ z, Q.eligible ⟪0,cmd⟫ z →
    ∃ x, D.qcell x = D.bottom ∧ Q.premises cmd z (pos x) ∧ Q.premises cmd z (neg (L.next x))
  read : ∀ x, D.qcell x = D.bottom → (D.qR r L.zero x ↔ Q.chosen T s (pos x))
  reject : ∀ x, D.qcell x = D.bottom → Rejects (Q.chosen T s) (neg x) (pos x)
  decode : ∀ x, D.qcell x = D.bottom →
    ∃ g, (∀ p ∈ g, Q.chosen T s p) ∧ ∃ h l, ∀ w, T.room h l w → T.fits g w →
      ∃ d : RowTrial M, d.Decodes T w (pos L.zero) cmd (neg x)

namespace StepTest
variable {r : D.Label}

theorem command (d : StepTest L Q T s r) (hs : T.Open s)
    (step : ∀ x, D.qcell x = D.bottom → D.qR r L.zero x → D.qR r L.zero (L.next x)) :
    Q.chosen T s d.cmd := by
  apply (Q.command T hs d.ready d.rule).mpr
  rintro ⟨z,hz,all⟩
  obtain ⟨x,hx,p,n⟩ := d.unpack z hz
  obtain ⟨i,e⟩ := (D.bottom_iff _).mp hx
  have next := (D.bottom_iff _).mpr ⟨_,L.step x i e⟩
  have out := step x hx ((d.read x hx).mpr (all _ p))
  exact (d.reject _ next).iff.mp (all _ n) ((d.read _ next).mp out)

theorem run (d : StepTest L Q T s r) (hs : T.Open s)
    (base : D.qR r L.zero L.zero)
    (step : ∀ x, D.qcell x = D.bottom → D.qR r L.zero x → D.qR r L.zero (L.next x))
    (x : D.Label) (hx : D.qcell x = D.bottom) : D.qR r L.zero x := by
  rw [d.read x hx]
  by_contra bad
  obtain ⟨g,old,h,l,decode⟩ := d.decode x hx
  have all : ∀ p ∈ insert (d.pos L.zero) (insert d.cmd (insert (d.neg x) g)), Q.chosen T s p := by
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | hp
    · exact (d.read _ L.zero_cell).mp base
    rcases mem_bitInsert_iff.mp hp with rfl | hp
    · exact d.command hs step
    rcases mem_bitInsert_iff.mp hp with rfl | hp
    · exact (d.reject _ hx).iff.mpr bad
    exact old p hp
  obtain ⟨w,room,ok⟩ := (Q.plan T).common hs all h l
  obtain ⟨p,ok⟩ := T.fits_insert.mp ok
  obtain ⟨c,ok⟩ := T.fits_insert.mp ok
  obtain ⟨n,ok⟩ := T.fits_insert.mp ok
  obtain ⟨u,hp,hc,hn⟩ := decode w room ok
  exact Bottom.no_rejection u.A u.prev u.room u.valid u.present (hp p) (hc c) (hn n)

theorem induction (hs : T.Open s)
    (tests : ∀ r, D.qcell r ≠ D.bottom → Nonempty (StepTest L Q T s r)) :
    L.Induction := by
  intro r hr
  obtain ⟨d⟩ := tests r hr
  exact d.run hs

end StepTest

end Cardinals.Triples.Selection
end
