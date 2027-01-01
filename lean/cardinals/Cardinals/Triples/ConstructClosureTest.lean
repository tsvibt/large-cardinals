module

public import Cardinals.Triples.ConstructInstances

/-!
# Scheme validation from membership of the ambient sets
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable {G H : V → V → V → Prop} {C : α → Prop}

variable {P : V → Prop} {K : Interior P s a d b} {φ : SetTheorySemisentence 1}
variable {t : V}

/-- The remaining class test only concerns sets that already exist
in the parent model. No truth or derivability occurs in the conclusion. -/
structure ListedSets (W : Matrix.Presentation E L α) (C : α → Prop)
    (H : V → V → V → Prop) (N : V) : Prop where
  cuts : ∀ t, IsSemiformula ℒₛₑₜ 1 t → t+1 ≤ N → ∀ I, Matrix.Allowed (domain W C) I →
    ∀ X, domain W C X → ∀ Y, Exact W Y (cut E H t I X) → C Y

structure Schemes (E : V → V → Prop) (J : V → Prop) (H : V → V → V → Prop) (N : V) : Prop where
  separate : ∀ t, IsSemiformula ℒₛₑₜ 1 t → t+1 ≤ N → ∀ I, Matrix.Allowed J I →
    ∀ X, J X → ∃ y, J y ∧ ∀ i, J i → (Member E i y ↔ cut E H t I X i)
  replace : ∀ t, IsSemiformula ℒₛₑₜ 2 t → t+2 ≤ N → imageCode t+1 ≤ N → ∀ I, Matrix.Allowed J I →
    IsFunction E H t I J → ∀ X, J X → HasImage E H t I X J

theorem domain_test (sat : Truth N E H L) (b : inDomain+2 ≤ N) (x y X I : V) :
    H inDomain 2 (prepend x (prepend y (prepend X I))) ↔ Member E x X := by
  have h := sat.rel _ _ _ _ (prepend x (prepend y (prepend X I)))
    (binary_rel (.inr rfl)) domain_vec b
  simpa [addrVal,free_position,bound_position,Interpreted,hd_addr,addr2,inDomain] using h

theorem image_test (sat : Truth N E H L) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : imageCode t+1 ≤ N) (I X y : V) :
    H (imageCode t) 1 (prepend y (prepend X I)) ↔ Output E H t I X y L := by
  have eq : (1 : V)+1 = 2 := by norm_num
  let u := qqAnd (inDomain : V) (Bootstrapping.shift ℒₛₑₜ t)
  have f : IsSemiformula ℒₛₑₜ (1+1) u := by
    rw [eq]
    exact IsSemiformula.and.mpr ⟨domain_form,sf.shift⟩
  have d : u+(1+1) ≤ N := bindBudget b (by simp [imageCode,u])
  unfold imageCode
  rw [sat.exs _ _ _ b f,eq]
  rw [eq] at d
  refine exists_congr fun x => and_congr Iff.rfl ?_
  have mv : Matrix.Move 2 (prepend x (prepend y I)) (prepend x (prepend y (prepend X I))) := by
    simpa only [zero_add,eq] using ((Matrix.Move.insert X I).lift y).lift x
  unfold u at d
  rw [sat.conj _ _ _ _ d domain_form sf.shift,domain_test sat (subBudget d (by simp)),
    sat.move mv sf a (subBudget d (by simp))]
  rfl

/-- The ambient image need only be covered by a class set. Applying
the unary cut to that cover recovers the exact range in the class. -/
def Covering (C : α → Prop) :=
  ∀ Y : α, ∃ Z : α, C Z ∧ ∀ y ∈ Y, C y → y ∈ Z

theorem schemes (R : K.Interpretation B G)
    (c : Construct.InnerClub (guardClass (α := K.Sets) φ))
    (cover : Covering (guardClass (α := K.Sets) φ))
    (tab : (ops (⌜φ⌝ : V)).Built N (N+1) T) (big : T+N ≤ B) (cost : outputRoom φ T B)
    (listed : ListedSets K.presentation (guardClass φ) (translated T G) N) :
    Schemes (interp P 1) (domain K.presentation (guardClass φ)) (translated T G) N := by
  have form {n t : V} (sf : IsSemiformula ℒₛₑₜ n t) (bd : t+n ≤ N) :
      IsSemiformula ℒₛₑₜ n (Matrix.lookup T t n) :=
    tab.preserves (atom_form _) (fun _ =>
      raiseForm (show IsSemiformula ℒₛₑₜ (1 : V) ⌜φ⌝ by simp) le_add_self) sf bd
  have sep : ∀ t, IsSemiformula ℒₛₑₜ 1 t → t+1 ≤ N → ∀ I,
      Matrix.Allowed (domain K.presentation (guardClass φ)) I →
      ∀ X, domain K.presentation (guardClass φ) X →
      ∃ y, domain K.presentation (guardClass φ) y ∧ ∀ i, domain K.presentation (guardClass φ) i →
        (Member (interp P 1) i y ↔ cut (interp P 1) (translated T G) t I X i) := by
    intro t sf bd I ok X hx
    obtain ⟨Y,mem⟩ := cut_set R (form sf bd) ((bound_lookup T bd).trans big) hx.choose I
    have yes := listed.cuts t sf bd I ok X hx Y mem
    obtain ⟨y,hy,rfl⟩ := K.presentation.onto Y
    exact ⟨y,⟨hy,yes⟩,fun i hi => K.presentation.obj_mem.symm.trans (mem i hi.choose)⟩
  refine ⟨sep,?_⟩
  intro t sf bd ic I ok fn X hx
  have size := cost (Matrix.lookup T t 2) ((get_le (zget T t) 2).trans (get_le T t))
  obtain ⟨Y,mem⟩ := image_set R c (form sf bd) size ok fn hx
  obtain ⟨Z,hZ,cov⟩ := cover Y
  obtain ⟨z,hz,rfl⟩ := K.presentation.onto Z
  obtain ⟨y,hy,eq⟩ := sep _ (image_form sf) ic _ (ok.push hx) z ⟨hz,hZ⟩
  have sat := truth K.presentation φ tab R.truth big
  refine ⟨y,hy,fun i hi => ?_⟩
  rw [eq i hi,cut,image_test sat sf bd ic]
  exact and_iff_right_of_imp fun out => K.presentation.obj_mem.mp
    (cov _ ((mem i hi.choose).mpr ⟨hi,out⟩) hi.choose_spec)

theorem separation (sat : Truth N E H L) (sch : Schemes E L H N)
    (sf : IsSemiformula ℒₛₑₜ 1 t) (bd : t+1 ≤ N) (b : sepCode t+0 ≤ N)
    (ok : Matrix.Allowed L I) : H (sepCode t) 0 I := by
  rw [sep_eq] at b ⊢
  have f := condition_form sf
  have g := IsSemiformula.all.mpr f
  have d : qqExs (qqAll (condition t))+(0+1) ≤ N := bindBudget b (by simp)
  have e : qqAll (condition t)+(0+1+1) ≤ N := bindBudget d (by simp)
  apply (sat.all _ _ _ b (IsSemiformula.exs.mpr g)).mpr
  intro x hx
  obtain ⟨y,hy,mem⟩ := sch.separate t sf bd I ok x hx
  refine (sat.exs _ _ _ d g).mpr ⟨y,hy,(sat.all _ _ _ e f).mpr ?_⟩
  intro i hi
  exact (sat.condition_iff sf bd (bindBudget e (by simp)) i y x I).mpr (mem i hi)

theorem replacement (sat : Truth N E H L) (sch : Schemes E L H N)
    (sf : IsSemiformula ℒₛₑₜ 2 t) (cost : EnoughFor t N)
    (ok : Matrix.Allowed L I) : H (replCode t) 0 I := by
  obtain ⟨bd,f,d,u,r,ic⟩ := cost
  rw [sat.replacement_iff sf bd f d u r]
  exact sch.replace t sf bd ic I ok

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
