module
public import Replay.WClosed
public import Replay.WStrong

@[expose] public section

/-! A single object-language assertion of infinitely many Woodins.
The graph must belong to the model and be total on its own omega. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

def increasing (f : ℕ) : Pred :=
  allP fun i => allP fun j => imp (mem i j)
    (allP fun a => imp (app f i a) (allP fun b => imp (app f j b) (mem a b)))

def sequenceP (o f : ℕ) : Pred :=
  conj (funOn f o) (conj (increasing f)
    (allP fun i => allP fun d => imp (app f i d) (woodin d)))

def infinitelyMany : Form :=
  exP (fun o => conj (omega o) (exP (sequenceP o))) 0

theorem infinitelyMany_scope : infinitelyMany.inScope 0 = true := by decide +kernel

theorem infinitelyMany_closed (i : ℕ) : Fol.Fresh i infinitelyMany :=
  Form.fresh_of_inScope infinitelyMany_scope (Nat.zero_le _)

variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

def Increasing (f : D) :=
  ∀ i j, R i j → ∀ a, App R f i a → ∀ b, App R f j b → R a b

def Sequence (o f : D) :=
  FunOn R f o ∧ Increasing R f ∧ ∀ i d, App R f i d → Woodin R d

theorem increasing_eval {f n : ℕ} (hf : f < n) :
    (increasing f n).eval R s ↔ Increasing R (s f) := by
  simp (disch := omega) only [increasing,Increasing,allP_eval,imp_eval,
    mem_eval,app_eval,assign_same,assign_lt]

theorem sequenceP_eval {o f n : ℕ} (ho : o < n) (hf : f < n) :
    (sequenceP o f n).eval R s ↔ Sequence R (s o) (s f) := by
  simp (disch := omega) only [sequenceP,Sequence,conj_eval,funOn_eval,increasing_eval,
    allP_eval,imp_eval,app_eval,woodin_eval,assign_same,assign_lt]

theorem infinitelyMany_eval :
    infinitelyMany.eval R s ↔ ∃ o, Omega R o ∧ ∃ f, Sequence R o f := by
  simp (disch := omega) only [infinitelyMany,exP_eval,conj_eval,omega_eval,
    sequenceP_eval,assign_same,assign_lt]

def omegaAxioms := Sets.nonlogical [infinitelyMany]

theorem omega_models [Nonempty D] :
    Models R omegaAxioms ↔ Sets.Axioms R ∧ ∃ o, Omega R o ∧ ∃ f, Sequence R o f := by
  rw [omegaAxioms,Sets.models_nonlogical]
  simp only [List.mem_singleton,forall_eq,infinitelyMany_eval,forall_const]

/-- At each internal index there is also a strictly higher Woodin.
Keep the original graph when extracting the witnesses. -/
theorem omega_pair [Nonempty D] (h : Models R omegaAxioms) :
    ∃ o f, Omega R o ∧ Sequence R o f ∧
      ∀ i, R i o → ∃ a b, App R f i a ∧ Woodin R a ∧ R a b ∧ Woodin R b := by
  obtain ⟨_,o,ho,f,hf⟩ := (omega_models R).mp h
  refine ⟨o,f,ho,hf,fun i hi => ?_⟩
  obtain ⟨j,hj,ij⟩ := ho.1.2.2 i hi
  obtain ⟨a,ha,_⟩ := hf.1.2 i hi
  obtain ⟨b,hb,_⟩ := hf.1.2 j hj
  exact ⟨a,b,ha,hf.2.2 i a ha,hf.2.1 i j ij a ha b hb,hf.2.2 j b hb⟩

end Replay.Refutation.Hilbert.W
