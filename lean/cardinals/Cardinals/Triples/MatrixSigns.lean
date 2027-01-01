module

public import Cardinals.Triples.MatrixProduce
public import Cardinals.Triples.SignInduction
public import Cardinals.Triples.LabelLow
public import Cardinals.Triples.LabelTests

/-!
# Compiling signed operations and actual F inputs

The witness is tested in the product sort before projection and
rejection. Loading primitives and deriving more rows are separate
steps. The low qualification at the bottom uses only the bit rows.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)} {b : Labels (carrier w)}
    {L K : Slots t b} {r i j S U a : V}
variable {p q : V} {F G : Signs L r}


def Produces (p : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L : Slots t b} {r : V} (F : Signs L r) :=
  Produce p F.pos ∧ Produce p F.neg

theorem load_two (F : Signs L r) (hp : world p = w) (hb : b.val = base w) (l : Bounded L) :
    ∃ q, Extends p q ∧ Produces q F := by
  obtain ⟨u,pu,left⟩ := load_leaf F.pos hp hb l
  obtain ⟨v,uv,right⟩ := load_leaf F.neg (pu.same.symm.trans hp) hb l
  have pv := pu.trans uv
  have hv := pv.same.symm.trans hp
  exact ⟨v,pv,(left.keep uv).produce hv hb l,right.produce hv hb l⟩

namespace Produces

theorem outputs (f : Produces p F) :
    ∃ q i j, Added p q ∧ Stored q i F.pos ∧ Stored q j F.neg :=
  f.1.both_outputs f.2

theorem flip (f : Produces p F) : Produces p F.flip := ⟨f.2,f.1⟩

theorem raise (f : Produces p F) (ri : r ≤ i) : Produces p (F.raise ri) :=
  ⟨f.1.raise ri,f.2.raise ri⟩

theorem conj (f : Produces p F) (g : Produces p G) : Produces p (F.conj G) :=
  ⟨(f.1.meet g.1).reject.reject,(f.2.reject.meet g.2.reject).reject⟩

theorem guarded (f : Produces p F) {D : RankTest L r} (d : Produce p D) :
    Produces p (F.guarded D) :=
  ⟨(d.meet f.1).reject.reject,((d.raise (lt_add_one r).le).meet f.2.reject).reject⟩

theorem existential {B H : V} {L K : Slots t (point t B H)}
    {F : Signs (L.prod K) r} {D : RankTest (L.prod K) r}
    (f : Produces p F) (d : Produce p D) (l : Bounded L) (k : Bounded K) :
    Produces p (F.existential D) := by
  unfold Produces Signs.existential
  rw [Signs.bind_eq,Signs.bind_eq]
  exact ⟨((d.meet f.1).project l k).reject.reject,
    (((d.raise (lt_add_one r).le).meet f.2.reject).project l k).reject⟩

end Produces

def readings (d : LabelsPA.Filter V) (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) :
    Signs ((d.signed.labels t hb).prod ((d.signed.labels t hb).prod (d.signed.labels t hb))) (1+1) :=
  ⟨d.reading t hb (Or.inl rfl),d.reading t hb (Or.inr rfl)⟩

theorem load_readings (d : LabelsPA.Filter V) (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) (hp : world p = w) :
    ∃ q, Extends p q ∧ Produces q (readings d t hb) := by
  have l := bounded_labels d.signed.checked t hb
  exact load_two _ hp hb (l.prod (l.prod l))

open Ground in
theorem compile_low (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) (H B : V) (d : LabelsPA.Filter V) (hp : world p = w) :
    ∃ q, Extends p q ∧ Produce q (low t hb H B d) := by
  let a := (policy t H B d).restricted.ordered.signed
  let bits : Signs (a.labels t hb) 0 :=
    ⟨a.bit t hb (_root_.zero_lt_one.trans Ground.one_lt_two),a.bit t hb Ground.one_lt_two⟩
  obtain ⟨q,pq,both⟩ := load_two bits hp hb (bounded_labels a.checked t hb)
  exact ⟨q,pq,(both.1.reject.raise (i := 1) (by simp)).meet (both.2.raise zero_le)⟩

end Cardinals.Triples.Code.Internal.MatrixPA
end
