module

public import Cardinals.Triples.SyntaxInputs

/-!
# Compositional correctness of the syntax compiler

Induct on numeric formula codes in PA, simultaneously for all depths.
The induction predicate mentions only the syntax and the table. At
each use convert from the numeric certificate to rank tests and back.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}
variable {Z : V → Scope t B H (height b)}
open scoped Cardinals.Triples.Reflection

theorem Inputs.step (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c)
    (ih : ∀ u < c, ∀ m, Fit b u m → IsSemiformula ℒₛₑₜ m u → Result b u m (Z m)) :
    Result b c n (Z n) := by
  have s := a.site fit sf
  rcases IsSemiformula.case_iff.mp sf with
    (⟨k,R,v,hr,hv,rfl⟩ | ⟨k,R,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · have w := a.program.rel (z := ⟪0,k,R,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    obtain ⟨F,ok,y,no⟩ := (a.relation n k R v _ hr hv (.inl rfl) fit).pad a.baseColumn s.high
    exact w.result (Z := Z n) (F := F) s.fr y no ok
  · have w := a.program.nrel (z := ⟪1,k,R,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    obtain ⟨F,ok,y,no⟩ := (a.relation n k R v _ hr hv (.inr rfl) fit).pad a.baseColumn s.high
    exact w.result (Z := Z n) (F := F.flip) s.fr no y ok.flip
  · have w := a.program.truth (z := ⟪2,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have ok := constants_safe (D := (Z n).ctx) s.high (charge (allow b qqVerum))
    have y := full_data s.fr a.program.1 ⟪2,0⟫
    have no := empty_data (Z n).dom (rankAt b qqVerum)
    exact w.result (Z := Z n) (F := constants _ _) s.fr y no ok
  · have w := a.program.falsehood (z := ⟪3,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have ok := constants_safe (D := (Z n).ctx) s.high (charge (allow b qqFalsum))
    have y := full_data s.fr a.program.1 ⟪3,0⟫
    have no := empty_data (Z n).dom (rankAt b qqFalsum)
    exact w.result (Z := Z n) (F := (constants _ _).flip) s.fr no y ok.flip
  · have w := a.program.conjunction (z := ⟪4,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    simp only [pi₂_pair,pi₁_pair] at w
    have uc : u < qqAnd u v := by simp
    have vc : v < qqAnd u v := by simp
    have l := ih _ uc _ (fit.child uc) hu
    have r := ih _ vc _ (fit.child vc) hv
    exact w.combine s a.baseColumn a.room fit normal uc vc l r
  · have w := a.program.disjunction (z := ⟪5,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    simp only [pi₂_pair,pi₁_pair] at w
    have uc : u < qqOr u v := by simp
    have vc : v < qqOr u v := by simp
    have l := ih _ uc _ (fit.child uc) hu
    have r := ih _ vc _ (fit.child vc) hv
    exact (w.combine s a.baseColumn a.room fit dual uc vc l.swap r.swap).swap
  · have w := a.program.universal (z := ⟪6,u⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    have uc : u < qqAll u := by simp
    have d := fit.body uc
    have body := ih _ uc _ d hu
    have ext := a.binder n u _ hu (.inl rfl) fit
    exact (w.combine s a.baseColumn a.room fit dual uc ext (a.domain _ d.depth) body.swap).swap
  · have w := a.program.existential (z := ⟪7,u⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    have uc : u < qqExs u := by simp
    have d := fit.body uc
    have body := ih _ uc _ d hu
    have ext := a.binder n u _ hu (.inr rfl) fit
    exact w.combine s a.baseColumn a.room fit normal uc ext (a.domain _ d.depth) body

theorem Inputs.correct (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    Result b c n (Z n) := by
  have ar : ℒₒᵣ-predicate[V] (fun u =>
      ∀ m, Fit b u m → IsSemiformula ℒₛₑₜ m u → Cert t B H b u m) := by
    have := sf_def (M := V) ℒₛₑₜ
    have := cert_def t B H b
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Fit) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := IsSemiformula ℒₛₑₜ) <;> infer_instance
    apply DefinableRel.comp (P := Cert t B H b) <;> infer_instance
  apply (a.site fit sf).iff_cert.mpr
  refine Selection.strong ar ?_ c n fit sf
  intro u ih m ok isf
  apply (a.site ok isf).iff_cert.mp
  apply a.step ok isf
  intro v vu k d form
  exact (a.site d form).iff_cert.mpr (ih v vu k d form)

theorem Inputs.clear (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    Clear t B H (height b) (directory b c n) 0 :=
  ((a.site fit sf).iff_cert.mp (a.correct fit sf)).2.2

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
