module

public import Cardinals.Triples.Catalogue
public import Cardinals.Triples.RunAbsolute
public import Cardinals.Triples.OrdinalRunTotal

/-!
# Transferring catalogue runs from the ZF region to the ambient Z model

Every instruction in the larger structure with prefix inside the
region has old indices. Determinism and forward preservation force
its output to be old as well. This reflects the absence of earlier
pending instructions, including the fallback case of the scheduler.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Catalogue
open OrdinalRun

set_option maxHeartbeats 3000000

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} {P : Program} {f a b c d x : W}

def Preserved (i : W → Q) (P : Program) :=
  ∀ f : W, Seq f → ∀ b ∈ lh f, ∀ c ∈ lh f, ∀ d ∈ lh f,
    ∀ x, (W ⊧/![f,b,c,d,x] P) → Q ⊧/![i f,i b,i c,i d,i x] P

variable (p : AmbientPair j i w D)
include p

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem before_iff (a b c d e g k l : W) :
    Before (i a) (i b) (i c) (i d) (i e) (i g) (i k) (i l) ↔ Before a b c d e g k l := by
  simp only [Before,p.membership,p.injective.eq_iff]

theorem pending_forward (h : Preserved i P) (s : Seq f) (r : Pending P f a b c d x) :
    Pending P (i f) (i a) (i b) (i c) (i d) (i x) := by
  obtain ⟨ha,hb,hc,hd,yes,fresh⟩ := r
  rw [Pending,← p.lh_eq,← p.range_eq,← p.restrict_eq,p.membership,p.membership,p.membership,
    p.membership,p.membership]
  refine ⟨ha,hb,hc,hd,?_,fresh⟩
  rw [← lh_before s ha] at hb hc hd
  exact h _ (seq_before s ha) _ hb _ hc _ hd x yes

variable (dw : Deterministic W P) (dq : Deterministic Q P) (h : Preserved i P)
include dw dq h

theorem pending_old (s : Seq f) {A B C E X : Q} (r : Pending P (i f) A B C E X) :
    ∃ a b c d x : W, i a = A ∧ i b = B ∧ i c = C ∧ i d = E ∧ i x = X ∧
      Pending P f a b c d x := by
  obtain ⟨ha,hb,hc,hd,yes,fresh⟩ := r
  rw [← p.lh_eq] at ha
  obtain ⟨a,oa,rfl⟩ := p.initial _ ha
  obtain ⟨b,ob,rfl⟩ := p.initial _ hb
  obtain ⟨c,oc,rfl⟩ := p.initial _ hc
  obtain ⟨d,od,rfl⟩ := p.initial _ hd
  have cut := seq_before s oa
  have len := lh_before s oa
  have out := dw _ cut b (len.symm ▸ ob) c (len.symm ▸ oc) d (len.symm ▸ od)
  obtain ⟨x,hx⟩ := out.exists
  have eq : i x = X := by
    have hi := (p.seq_iff _).mpr cut
    have lm : lh (i (f ↾ a)) = i a := by rw [← p.lh_eq,len]
    rw [← p.restrict_eq] at yes
    exact (dq _ hi _ (lm.symm ▸ hb) _ (lm.symm ▸ hc) _ (lm.symm ▸ hd)).unique
      (h _ cut _ (len.symm ▸ ob) _ (len.symm ▸ oc) _ (len.symm ▸ od) x hx) yes
  subst X
  rw [← p.range_eq,p.membership] at fresh
  exact ⟨a,b,c,d,x,rfl,rfl,rfl,rfl,rfl,oa,ob,oc,od,hx,fresh⟩

theorem next_forward (s : Seq f) (r : Next P f x) : Next P (i f) (i x) := by
  rcases r with ⟨a,b,c,d,test,first⟩ | ⟨no,rfl⟩
  · refine .inl ⟨_,_,_,_,pending_forward p h s test,?_⟩
    intro A B C E X r before
    obtain ⟨u,v,y,z,t,rfl,rfl,rfl,rfl,rfl,old⟩ := pending_old p dw dq h s r
    exact first u v y z t old ((before_iff p _ _ _ _ _ _ _ _).mp before)
  refine .inr ⟨?_,p.range_eq f⟩
  rintro ⟨A,B,C,E,X,r⟩
  obtain ⟨u,v,y,z,t,_,_,_,_,_,old⟩ := pending_old p dw dq h s r
  exact no ⟨u,v,y,z,t,old⟩

theorem step_forward (f x : W) (s : Seq f) (r : W ⊧/![f,x] (step P)) :
    Q ⊧/![i f,i x] (step P) :=
  (step_iff P _ _).mpr (next_forward p dw dq h s ((step_iff P _ _).mp r))

theorem run_forward (r : Run (step P) f) : Run (step P) (i f) :=
  p.transfer_run_seq (step_forward p dw dq h) r

theorem at_forward (r : At (step P) b x) : At (step P) (i b) (i x) := by
  obtain ⟨f,hf,hb,rfl⟩ := r
  exact ⟨i f,run_forward p dw dq h hf,by rw [← p.lh_eq,p.membership]; exact hb,
    (p.value_eq f b).symm⟩

theorem step_absolute (s : Seq f) :
    (Q ⊧/![i f,i x] (step P)) ↔ (W ⊧/![f,x] (step P)) := by
  refine ⟨fun outside => ?_,step_forward p dw dq h f x s⟩
  obtain ⟨y,hy⟩ := total (V := W) P f s
  have e : x = y := p.injective (functional dq _ ((p.seq_iff _).mpr s) _ _ outside
    (step_forward p dw dq h f y s hy))
  exact e.symm ▸ hy

theorem run_absolute (f : W) : Run (step P) (i f) ↔ Run (step P) f := by
  refine ⟨fun r => ?_,run_forward p dw dq h⟩
  have s := (p.seq_iff f).mp r.1
  refine ⟨s,fun b hb => ?_⟩
  apply (step_absolute p dw dq h (seq_before s hb)).mp
  rw [p.restrict_eq,p.value_eq]
  exact r.2 _ (by rw [← p.lh_eq,p.membership]; exact hb)

variable [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Runs of ordinal length in the image are themselves in the image,
even if the ambient universe has only Zermelo set theory. -/
theorem run_old {F : Q} (r : Run (step P) F) (small : lh F ∈ D) :
    ∃ f : W, Run (step P) f ∧ i f = F := by
  obtain ⟨a,eq⟩ := (p.code _).mp small
  have o : IsOrdinal a := (Higher.ordinal_iff p a).mp (eq.symm ▸ isOrdinal_lh F)
  obtain ⟨f,hf,len⟩ := exists_run (functional dw) (total P) o
  refine ⟨f,hf,Run.unique (functional dq) (run_forward p dw dq h hf) r ?_⟩
  rw [← p.lh_eq,len,eq]

theorem at_absolute (b : W) (z : Q) :
    At (step P) (i b) z ↔ ∃ x : W, At (step P) b x ∧ i x = z := by
  constructor
  · intro r
    have o : IsOrdinal (i b) := by
      obtain ⟨_,_,hb,_⟩ := r
      exact Seq.isOrdinal_of_mem_lh hb
    obtain ⟨x,hx⟩ := (unique_value (functional dw) (total P) ((Higher.ordinal_iff p b).mp o)).exists
    exact ⟨x,hx,At.unique (functional dq) (at_forward p dw dq h hx) r⟩
  rintro ⟨x,hx,rfl⟩
  exact at_forward p dw dq h hx

theorem at_closed {y z : Q} (hy : y ∈ D) (hit : At (step P) y z) : z ∈ D := by
  obtain ⟨b,rfl⟩ := (p.code _).mp hy
  obtain ⟨x,_,rfl⟩ := (at_absolute p dw dq h b z).mp hit
  exact (p.code _).mpr ⟨x,rfl⟩

end Cardinals.Triples.Catalogue
end
