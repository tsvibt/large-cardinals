module

public import Cardinals.Triples.ConstructLeast

/-!
# Bounding listed witnesses by separation and replacement in the parent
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

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace LeastIndex
open OrdinalRun
variable {P : V → Prop} {G : V → V → V → Prop} {t : V}
variable {K : Interior P s a d b}

theorem domain_cut (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 u)
    (bd : qqExs u+1 ≤ B) (I : V) (X : K.Sets) :
    ∃ D : K.Sets, ∀ x, x ∈ D ↔ x ∈ X ∧ ∃ i, K.binary G u I i x := by
  have f : IsSemiformula ℒₛₑₜ (1+1) u := by rwa [one_add_one_eq_two]
  have d : u+2 ≤ B := by rw [← one_add_one_eq_two]; exact bindBudget bd (by simp)
  obtain ⟨D,h⟩ := R.separate _ (IsSemiformula.exs.mpr f) bd I X
  refine ⟨D,fun x => ?_⟩
  obtain ⟨x,hx,rfl⟩ := K.presentation.onto x
  rw [h,K.unary_obj R.truth (IsSemiformula.exs.mpr f) bd,R.truth.exs _ _ _ bd f,one_add_one_eq_two]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,v⟩
    exact ⟨_,(K.binary_obj R.truth sf d I hi hx).mpr v⟩
  rintro ⟨i,v⟩
  obtain ⟨i,hi,rfl⟩ := K.presentation.onto i
  exact ⟨i,hi,(K.binary_obj R.truth sf d I hi hx).mp v⟩

theorem fiber_cut (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 u)
    (bd : u+2 ≤ B) (d : Bootstrapping.shift ℒₛₑₜ u+2 ≤ B) (b : unaryCode u+1 ≤ B)
    (I : V) (x X : K.Sets) :
    ∃ D : K.Sets, ∀ i, i ∈ D ↔ i ∈ X ∧ K.binary G u I i x := by
  obtain ⟨x,hx,rfl⟩ := K.presentation.onto x
  have f : IsSemiformula ℒₛₑₜ (1+1) u := by rwa [one_add_one_eq_two]
  have g := f.shift.subst unary_vec
  obtain ⟨D,h⟩ := R.separate _ g b (prepend x I) X
  refine ⟨D,fun i => ?_⟩
  obtain ⟨i,hi,rfl⟩ := K.presentation.onto i
  rw [h,K.unary_obj R.truth g b,K.binary_obj R.truth sf bd,Graph]
  apply and_congr Iff.rfl
  rw [← one_add_one_eq_two] at bd d ⊢
  have mv := ((Matrix.Move.insert x I).lift x).lift i
  rw [zero_add] at mv
  refine Iff.trans ?_ (R.truth.move mv f bd d)
  apply R.truth.substitute _ (.inl ?_) unary_vec f.shift d b
  · intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with h|rfl
    · have eq : j = 0 := by simpa using h
      rw [eq,unarySlots,nth_adjoin_zero,addrVal,bound_position,hd_addr,hd_addr]
    rw [unarySlots,nth_adjoin_one,nth_adjoin_zero,addrVal,free_position,zero_add,addr1,addr1]
  intro j
  rw [← add_assoc,tl_addr,tl_addr,tl_addr]

/-- The set of successful indices below a given hit is separated by
the internal matrix. Foundation on this set takes the place of any
external well-foundedness of the ordinals of the parent. -/
theorem indices [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : K.Interpretation B G)
    (sf : IsSemiformula ℒₛₑₜ 2 u) (bd : u+2 ≤ B) (dom : qqExs u+1 ≤ B)
    (d : Bootstrapping.shift ℒₛₑₜ u+2 ≤ B) (b : unaryCode u+1 ≤ B)
    (e : first u+2 ≤ B) (ok : Matrix.Allowed (Inside P a) I)
    (ord : ∀ i x, K.binary G u I i x → IsOrdinal i) (X : K.Sets) :
    ∃ Y : K.Sets, ∀ x ∈ X, (∃ i, K.binary G u I i x) → ∃ i ∈ Y, K.binary G u I i x := by
  obtain ⟨D,hD⟩ := domain_cut R sf dom I X
  have fn (x) (hx : x ∈ D) : ∃! i, K.binary G (first u) I x i := by
    obtain ⟨i,hit⟩ := ((hD x).mp hx).2
    have := ord _ _ hit
    have os : IsOrdinal (succ i) := IsOrdinal.succ
    obtain ⟨S,hS⟩ := fiber_cut R sf bd d b I x (succ i)
    have ne : IsNonempty S := ⟨i,(hS i).mpr ⟨mem_succ_self i,hit⟩⟩
    obtain ⟨j,hj,minj⟩ := foundation S
    obtain ⟨ji,yes⟩ := (hS j).mp hj
    have least : ¬∃ k ∈ j, K.binary G u I k x := by
      rintro ⟨k,kj,p⟩
      exact minj k ((hS k).mpr ⟨os.transitive _ ji _ kj,p⟩) kj
    refine ⟨j,(first_read R sf bd e I x j).mpr ⟨yes,least⟩,?_⟩
    intro k hk
    obtain ⟨v,m⟩ := (first_read R sf bd e I x k).mp hk
    have := ord _ _ v
    have := ord _ _ yes
    rcases IsOrdinal.mem_trichotomy k j with lt|eq|gt
    · exact (least ⟨k,lt,v⟩).elim
    · exact eq
    exact (m ⟨j,gt,yes⟩).elim
  obtain ⟨Y,hY⟩ := R.replace _ (first_form sf) e I ok D fn
  refine ⟨Y,fun x hx hit => ?_⟩
  have a := (hD x).mpr ⟨hx,hit⟩
  obtain ⟨j,hj,_⟩ := fn x a
  exact ⟨j,(hY j).mpr ⟨x,a,hj⟩,((first_read R sf bd e I x j).mp hj).1⟩

local notation "C" => Construct.Member (V := K.Sets) Construct.operations

theorem collect [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : K.Interpretation B G)
    (sf : IsSemiformula ℒₛₑₜ 2 t) (size : cost t ≤ B)
    (ok : Matrix.Allowed (Inside P a) I) (X : K.Sets) :
    ∃ Z, C Z ∧ ∀ x ∈ X, (∃ y, C y ∧ K.binary G t I x y) →
      ∃ y ∈ Z, K.binary G t I x y := by
  unfold cost at size
  have p := le_self_add.trans size
  have q := le_self_add.trans p
  have r := le_self_add.trans q
  have s := le_self_add.trans r
  have read := hit_read R sf (le_self_add.trans s) (le_add_self.trans s) I
  have ord (i x) (h : K.binary G (hit t) I i x) : IsOrdinal i := by
    obtain ⟨_,⟨_,_,m,_⟩,_⟩ := (read i x).mp h
    exact Seq.isOrdinal_of_mem_lh m
  obtain ⟨Y,hY⟩ := indices R (hit_form sf) (le_add_self.trans s) (le_add_self.trans r)
    (le_add_self.trans q) (le_add_self.trans p) (le_add_self.trans size) ok ord X
  obtain ⟨Z,hZ,h⟩ := Construct.bound Construct.operations Y (At Construct.enumeration)
    (by definability)
  refine ⟨Z,hZ,?_⟩
  rintro x hx ⟨y,⟨i,e⟩,v⟩
  obtain ⟨j,hj,w⟩ := hY x hx ⟨i,(read i x).mpr ⟨y,e,v⟩⟩
  obtain ⟨z,a,u⟩ := (read j x).mp w
  obtain ⟨l,hl,g⟩ := h j hj ⟨z,⟨j,a⟩,a⟩
  have eq := At.unique (Catalogue.functional (Construct.deterministic Construct.operations)) g a
  exact ⟨z,eq ▸ hl,u⟩

end LeastIndex
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
