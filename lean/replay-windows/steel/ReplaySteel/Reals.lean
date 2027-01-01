module
public import DerivedModel.Section3.Closure
public import SetModel.Determinacy.RealCodes
public import SetModel.SetTheory.Satisfaction
public import Replay.AnalyticCode

@[expose] public section

/-! Transport between external Baire space and the reals of a model. -/

open FirstOrder FirstOrder.Language SetModel
open Replay.Hom.Code
namespace ReplaySteel
noncomputable section

universe u
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Every external subset of the model's ω is represented by an element of the model. -/
def FullOmega (M : Type u) [L.Structure M] [IsZFC M] : Prop :=
  ∀ P : M → Prop, ∃ A : M, ∀ x : M, x ∈ A ↔ x ∈ (omega : M) ∧ P x

theorem FullOmega.standard (H : FullOmega V) {x : V} (hx : x ∈ (omega : V)) :
    ∃ i : ℕ, x = num i := by
  obtain ⟨S,hS⟩ := H fun y => ∃ i : ℕ, y = num i
  have h : IsInductive S := by
    refine ⟨(hS _).mpr ⟨empty_mem_omega,0,rfl⟩,?_⟩
    intro y hy
    obtain ⟨hm,i,rfl⟩ := (hS _).mp hy
    exact (hS _).mpr ⟨succ_mem_omega hm,i+1,rfl⟩
  exact ((hS x).mp (mem_omega.1 hx S h)).2

theorem num_injective : Function.Injective (num : ℕ → V) := by
  intro i j e
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (mem_irrefl (num j : V) (e ▸ (num_mem_num h : (num i : V) ∈ num j))).elim
  · exact h
  · exact (mem_irrefl (num i : V) (e.symm ▸ (num_mem_num h : (num j : V) ∈ num i))).elim

def tape (x : V) : Tape := fun i => Function.invFun (num : ℕ → V) (app x (num i))
def bits (x : V) : Replay.Stream := read (tape x)

theorem tape_eq {x : V} {t : Tape} (h : ∀ i : ℕ, app x (num i) = num (t i)) :
    tape x = t := by
  funext i
  unfold tape
  rw [h]
  exact Function.leftInverse_invFun (num_injective (V := V)) (t i)

/-- Code the graph by the model's pairing of naturals, then use its separation axiom. -/
theorem FullOmega.realize (H : FullOmega V) (t : Tape) :
    ∃ r : V, r ∈ Rl V ∧ ∀ i : ℕ, app r (num i) = num (t i) := by
  obtain ⟨A,hA⟩ := H (fun p => ∃ i : ℕ, p = pr (num i) (num (t i)))
  let P := fun z : V => ∃ i j : V, z = opair i j ∧ pr i j ∈ A
  let G := sep (prod (omega : V) omega) P
  have hG (z : V) : z ∈ G ↔ z ∈ prod (omega : V) omega ∧ P z :=
    mem_sep (by unfold P; prove_def)
  have hg (i : ℕ) (y : V) : opair (num i) y ∈ G ↔ y = num (t i) := by
    rw [hG,opair_mem_prod]
    constructor
    · rintro ⟨⟨hi,hy⟩,a,b,e,hab⟩
      obtain ⟨rfl,rfl⟩ := opair_inj.1 e
      obtain ⟨-,j,he⟩ := (hA _).1 hab
      obtain ⟨e1,e2⟩ := pr_inj hi hy (num_mem_omega j) (num_mem_omega (t j)) he
      exact (num_injective e1).symm ▸ e2
    · rintro rfl
      have hi := num_mem_omega (V := V) i
      have hj := num_mem_omega (V := V) (t i)
      exact ⟨⟨hi,hj⟩,_,_,rfl,(hA _).2 ⟨pr_mem hi hj,i,rfl⟩⟩
  have hf : IsFunc G omega (omega : V) := by
    refine ⟨fun z hz => ((hG z).mp hz).1,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := H.standard hi
    exact ⟨num (t j),(hg j _).mpr rfl,fun _ h => (hg j _).mp h⟩
  exact ⟨G,mem_Rl.2 hf,fun i => (hg i _).mp (hf.opair_app_mem (num_mem_omega i))⟩

theorem FullOmega.onto (H : FullOmega V) (t : Tape) :
    ∃ r : V, r ∈ Rl V ∧ tape r = t := by
  obtain ⟨r,hr,e⟩ := H.realize t
  exact ⟨r,hr,tape_eq e⟩

theorem FullOmega.ontoBits (H : FullOmega V) (s : Replay.Stream) :
    ∃ r : V, r ∈ Rl V ∧ bits r = s := by
  obtain ⟨r,hr,e⟩ := H.onto (write s)
  exact ⟨r,hr,by rw [bits,e,read_write]⟩

/-- Only countably many finite positions are needed to code a closed payoff. -/
theorem FullOmega.prefixSet (H : FullOmega V) (P : V → Prop) :
    ∃ T : V, ∀ s : V, s ∈ T ↔ s ∈ FinSeq (omega : V) ∧ P s := by
  obtain ⟨f,hf,inj⟩ := FinSeq_omega_leC (V := V)
  obtain ⟨A,hA⟩ := H (fun n => ∃ s, s ∈ FinSeq (omega : V) ∧ P s ∧ n = app f s)
  refine ⟨sep (FinSeq omega) (fun s => app f s ∈ A),fun s => ?_⟩
  rw [mem_sep,hA]
  constructor
  · rintro ⟨hs,-,r,hr,h,e⟩
    exact ⟨hs,(inj s r hs hr e).symm ▸ h⟩
  · exact fun ⟨hs,h⟩ => ⟨hs,hf.app_mem hs,s,hs,h,rfl⟩

end
end ReplaySteel
