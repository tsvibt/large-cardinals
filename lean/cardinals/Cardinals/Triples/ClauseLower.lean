module

public import Cardinals.Triples.ClauseUnion

/-!
# An arithmetic structure with uniform separation, transitive bounds and unions
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

theorem Realized.bottom {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
    {C : Condition V m a} {P : V → Prop} (real : Realized R ar N D C P)
    (root : Rooted C) (room : probesFit N) (j : V) : ¬interp P 1 j 0 := by
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real (j+1) 0 0
  have view : Seen P N (a+(j+1)) D b F₀ := eq
  have hj : j < a+(j+1) := (lt_add_one j).trans_le le_add_self
  have hz := root M D b F₀ run.seen.2
  have low : π₁ (π₂ ⟪zget F₀.names j,zget F₀.names 0⟫) = base M.w := by
    rw [pi₂_pair]; exact hz.2.2.1
  intro h
  have hit : M.other.pos.holds F₀.col ⟪zget F₀.names j,zget F₀.names 0⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using
      (view.read_pair run room (binary_rel (.inr rfl)) hj (zero_le.trans_lt hj)).mp h
  have lt := (Cell.numerical M.t 5 M.B M.H M.hb (plain V) M.h low).1.mp hit
  simp [Cell.smaller,hz.2.2.2] at lt

structure Fragment (R : V → V → Prop) (N s M : V) (P : V → Prop) : Prop where
  large : N+1 ≤ M
  truth : Compositional M P
  numerals : Numerals P R s
  empty : ∀ j, ¬interp P 1 j 0
  separation : Separation N P
  enclosures : Enclosures P
  unions : Unions P

theorem fragment_with_history (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s m : V) (H₀ : V → V)
    (req : ∀ d, RequestsAt N s m d (H₀ d)) :
    ∃ M D, ∃ P : V → Prop, Fragment R N s M P ∧ Traces P s m D (H₀ D) := by
  let k := N+unionCode
  obtain ⟨L,lk,_,cover⟩ := separation_budget k
  let M := withProbes (L+((encloseCode+2)+(qqVerum+(0+1+1))))
  have lm : L ≤ M := le_self_add.trans le_self_add
  have le : k+1 ≤ M := lk.trans lm
  have nk : N ≤ k := le_self_add
  have large : N+1 ≤ M := (add_le_add nk le_rfl).trans le
  have room : probesFit M := probes_fit _
  have rq : ∀ d, RequestsAt M s m d (H₀ d) := by
    intro d i hi
    obtain ⟨⟨bd,sf⟩,refs⟩ := req d i hi
    exact ⟨⟨bd.trans ((lt_add_one _).le.trans large),sf⟩,refs⟩
  obtain ⟨D,size⟩ := enough M
  obtain ⟨P,real,sat⟩ := separated_truth R ar M D s m H₀ rq model size room
  have root : Rooted (initial s m H₀ rq) := fun _ _ _ _ h => h.1 0 zero_le
  have base := real.forget_cuts
  let tc := historyTest R ar D s m H₀ rq
  have sep : Separation k P := fun u hu sf =>
    base.separates tc root size room sat sf ((cover u hu).trans lm)
  have enc : Enclosures P := base.enclosures tc root size room sat
    (le_self_add.trans (le_add_self.trans le_self_add))
    (le_add_self.trans (le_add_self.trans le_self_add))
  have un := unions_of_separation sat sep enc le_add_self ((add_le_add le_add_self le_rfl).trans le)
  exact ⟨M,D,P,⟨large,sat,base.numerals room,base.bottom root room,
    fun u hu => sep u (hu.trans nk),enc,un⟩,real.traces room⟩

/-- No preselected records or witnesses are needed. In particular the
separation parameters and the two objects to enclose are unrestricted. -/
theorem fragment_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop)
    (ar : ℒₒᵣ-relation R) (N s : V) :
    ∃ M, ∃ P : V → Prop, Fragment R N s M P := by
  have req : ∀ d : V, RequestsAt N s 0 d 0 := by
    intro d i hi
    exact (not_lt_of_ge zero_le hi).elim
  obtain ⟨M,_,P,frag,_⟩ := fragment_with_history model R ar N s 0 (fun _ => 0) req
  exact ⟨M,P,frag⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
