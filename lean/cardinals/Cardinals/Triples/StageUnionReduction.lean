module

public import Cardinals.Triples.StageUnionCut

/-! Discharge the additional axioms in an internal proof. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Reflection Selection

set_option maxHeartbeats 3000000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {D A j : V}

private theorem push (p s a : V) : insert p s ∪ a = insert p (s ∪ a) :=
  mem_ext fun _ => by simp only [mem_cup_iff,mem_bitInsert_iff,or_assoc]

/-- A contains the denials of all additional sentence axioms through the
proof bound. Its members are closed, so shifting leaves A fixed. -/
theorem discharge (form : IsFormulaSet ℒₛₑₜ A) (closed : setShift ℒₛₑₜ A = A)
    (cover : ∀ p < D, (ℒₛₑₜ).IsSentence p → (∃ i, p = code i) → neg ℒₛₑₜ p ∈ A)
    (der : Derivation stageUnion j) :
    j ≤ D → Derivable 𝗭𝗙𝗖 (fstIdx j ∪ A) := by
  induction der using Derivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn =>
    intro _
    rw [fstIdx_axL]
    exact Derivable.em (IsFormulaSet.union.mpr ⟨hs,form⟩) p
      (mem_cup_iff.mpr (.inl hp)) (mem_cup_iff.mpr (.inl hn))
  | hVerumIntro s hs hv =>
    intro _
    rw [fstIdx_verumIntro]
    exact Derivable.verum (IsFormulaSet.union.mpr ⟨hs,form⟩) (mem_cup_iff.mpr (.inl hv))
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    intro h
    rw [fstIdx_andIntro]
    apply Derivable.and_m (mem_cup_iff.mpr (.inl hpq))
    · simpa only [hdp.1,push] using ihp ((by simp : dp < andIntro s p q dp dq).le.trans h)
    · simpa only [hdq.1,push] using ihq ((by simp : dq < andIntro s p q dp dq).le.trans h)
  | hOr s _ p q d hpq hd ih =>
    intro h
    rw [fstIdx_orIntro]
    apply Derivable.or_m (mem_cup_iff.mpr (.inl hpq))
    simpa only [hd.1,push] using ih ((by simp : d < orIntro s p q d).le.trans h)
  | hAll s _ p d hp hd ih =>
    intro h
    rw [fstIdx_allIntro]
    apply Derivable.all_m (mem_cup_iff.mpr (.inl hp))
    rw [mem_setShift_union,closed]
    simpa only [hd.1,push] using ih ((by simp : d < allIntro s p d).le.trans h)
  | hExs s _ p t d hp ht hd ih =>
    intro h
    rw [fstIdx_exsIntro]
    apply Derivable.ex_m (mem_cup_iff.mpr (.inl hp)) ht
    simpa only [hd.1,push] using ih ((by simp : d < exsIntro s p t d).le.trans h)
  | hWk s hs d sub _ ih =>
    intro h
    rw [fstIdx_wkRule]
    refine Derivable.wk (IsFormulaSet.union.mpr ⟨hs,form⟩) ?_
      (ih ((by simp : d < wkRule s d).le.trans h))
    intro x hx
    exact mem_cup_iff.mpr ((mem_cup_iff.mp hx).imp_left fun a => sub a)
  | hShift s _ d eq _ ih =>
    intro h
    rw [fstIdx_shiftRule,eq]
    simpa only [mem_setShift_union,closed] using
      (ih ((by simp : d < shiftRule s d).le.trans h)).shift
  | hCut s _ p a b ha hb iha ihb =>
    intro h
    rw [fstIdx_cutRule]
    apply Derivable.cut p
    · simpa only [ha.1,push] using iha ((by simp : a < cutRule s p a b).le.trans h)
    · simpa only [hb.1,push] using ihb ((by simp : b < cutRule s p a b).le.trans h)
  | hRoot s hs p w hp sent hw =>
    intro h
    rw [fstIdx_axm]
    have ok := IsFormulaSet.union.mpr ⟨hs,form⟩
    have mem : p ∈ s ∪ A := mem_cup_iff.mpr (.inl hp)
    rcases (axioms_iff p).mp (Theory.mem_axiomClass_iff.mpr ⟨w,hw⟩) with z | ex
    · exact Derivable.by_axm ok p mem sent z
    exact Derivable.em ok p mem (mem_cup_iff.mpr (.inr
      (cover p ((p_lt_axm s p w).trans_le h) sent ex)))

/-- Extract an internal level bound and move the used axioms into the
end sequent. Neither the derivation nor its bound has to be standard. -/
theorem to_sequent {x : V} (pr : Proof stageUnion D x) :
    ∃ b d s : V, DerivationOf 𝗭𝗙𝗖 d s ∧
      ∀ p ∈ s, p = x ∨ ∃ i < b, p = neg ℒₛₑₜ (code i) := by
  have dc : ℒₒᵣ-function₁[V] code :=
    FFL.FirstOrder.Defined.to_definable ⟨code_defined.df⟩
  have dn : ℒₒᵣ-function₁[V] (neg ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(neg.defined (L := ℒₛₑₜ) (V := V)).df⟩
  have ds : ℒₒᵣ-relation[V] (ℒₛₑₜ).IsSemisentence :=
    FFL.FirstOrder.Defined.to_definable ⟨(Language.IsSemisentence.defined (L := ℒₛₑₜ) (V := V)).defined.2⟩
  obtain ⟨b,hb⟩ := bounded_image (P := fun p i => (∃ j, p = code j) → p = code i)
    (by definability) D (by
      intro p _
      by_cases h : ∃ j, p = code j
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      exact ⟨0,fun e => (h e).elim⟩)
  obtain ⟨t,ht⟩ := finite_range dn D
  obtain ⟨A,ha⟩ := finite_part (P := fun q => ∃ i < b,
    (ℒₛₑₜ).IsSemisentence 0 (code i) ∧ q = neg ℒₛₑₜ (code i)) (by definability) t
  have closed (p : V) (hp : p ∈ A) : (ℒₛₑₜ).IsSemisentence 0 p := by
    obtain ⟨_,i,_,sent,rfl⟩ := (ha p).mp hp
    exact Language.IsSemisentence.neg_iff.mpr sent
  have fixed : setShift ℒₛₑₜ A = A := by
    apply Arithmetic.mem_ext
    intro p
    rw [mem_setShift_iff]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [(closed q hq).shift_eq]
    exact fun hp => ⟨p,hp,(closed p hp).shift_eq.symm⟩
  have cover (p : V) (lt : p < D) (sent : (ℒₛₑₜ).IsSentence p) (ex : ∃ i, p = code i) :
      neg ℒₛₑₜ p ∈ A := by
    obtain ⟨i,hi,h⟩ := hb p lt
    refine (ha _).mpr ⟨lt_of_mem ((ht _).mpr ⟨p,lt,rfl⟩),i,hi,?_⟩
    rw [← h ex]
    exact ⟨sent,rfl⟩
  obtain ⟨d,der⟩ := discharge (fun p hp => (closed p hp).isSemiformula) fixed cover pr.2 le_rfl
  rw [pr.1] at der
  refine ⟨b,d,_,der,?_⟩
  intro p hp
  rcases mem_cup_iff.mp hp with h|h
  · exact .inl (mem_singleton_iff.mp h)
  obtain ⟨_,i,hi,_,eq⟩ := (ha p).mp h
  exact .inr ⟨i,hi,eq⟩

/-- A sufficient condition inside PA for reflection using the literal
union proof predicate. The bound is universally quantified here. -/
theorem all_bounds_imply_reflection : 𝗣𝗔 ⊢ (∀¹ belowFormula) 🡒 reflection := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro h
  have all : ∀ b : M, SoundBelow b := by simpa [belowFormula,SoundBelow,Holds] using h
  apply (Reflection.sentence_iff _ _).mpr
  rintro x ⟨_,_,hx⟩
  obtain ⟨d,pr⟩ := (proofTest_iff stageUnion x).mp hx
  obtain ⟨b,j,s,der,ends⟩ := to_sequent pr
  exact all b x j s der ends

/-- PA proves each numeral instance of the premise under F. -/
theorem f_implies_below (n : ℕ) : 𝗣𝗔 ⊢ F 🡒 belowFormula/[↑n] := by
  apply Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Unbounded.complete
  intro M _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  have h : M ⊧/![(n : M)] belowFormula := by
    simpa [belowFormula,SoundBelow,Holds] using sound_standard f large n
  simpa using h

end Cardinals.Triples.StageUnion
end
