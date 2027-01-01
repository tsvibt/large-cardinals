module

public import Cardinals.Triples.ConstructProject

/-!
# Selection by PA induction on internal codes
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

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {G H : V → V → V → Prop} {A t : V}

namespace Stack
open Construct
local notation "C" => Construct.Member (V := α) operations
variable (W : Matrix.Presentation E L α)
local notation "J" => domain W C

variable {W}

theorem select (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (de : ℒₒᵣ-relation E)
    (truth : Truth N E H J) (bounds : Witnesses W N H)
    (ok : Matrix.Allowed J I) (sf : IsSemiformula ℒₛₑₜ n t) (bd : t+n ≤ N) :
    ∀ X, C X → Selects W n I X (H t n) := by
  let Q := fun q => ∀ n, IsSemiformula ℒₛₑₜ n q → q+n ≤ N →
    ∀ X, C X → Selects W n I X (H q n)
  let R := fun q => ∀ n, IsSemiformula ℒₛₑₜ n q → q+n ≤ N →
    ∀ x, J x → ∃ r, J r ∧ ∀ A p, Rows W I n A p →
      Profile.Member E (zget p 0) x → (Profile.Member E (zget p 0) r ↔ H q n A)
  have eq : Q = R := by
    funext q
    apply propext
    constructor
    · intro h n f b x hx
      obtain ⟨r,m,a⟩ := h n f b _ hx.choose_spec
      obtain ⟨r,hr,rfl⟩ := W.onto r
      exact ⟨r,⟨hr,m⟩,fun A p g e =>
        W.obj_mem.symm.trans (a A p g (W.obj_mem.mpr e))⟩
    intro h n f b X hx
    obtain ⟨x,gx,rfl⟩ := W.onto X
    obtain ⟨r,m,a⟩ := h n f b x ⟨gx,hx⟩
    exact ⟨_,m.choose_spec,fun A p g e => W.obj_mem.trans (a A p g (W.obj_mem.mp e))⟩
  have dp : ℒₒᵣ-predicate Q := by
    rw [eq]
    have := row_def W sat room dl dj I
    have := member_def de
    have := truth.defined
    have := sf_def (M := V) ℒₛₑₜ
    unfold R
    definability
  refine Selection.strong dp ?_ t n sf bd
  intro q ih n f b X hx
  rcases IsSemiformula.case_iff.mp f with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · exact (atom sat room dl dj de hx ok hr n _ _).convert
      (fun A => (truth.rel _ _ _ _ A hr hv b).symm)
  · exact ((atom sat room dl dj de hx ok hr n _ _).neg hx).convert
      (fun A => (truth.nrel _ _ _ _ A hr hv b).symm)
  · exact ⟨X,hx,fun A _ _ a => iff_of_true a (truth.top n A b)⟩
  · exact ⟨∅,Construct.ordinal _ inferInstance,fun A _ _ _ =>
      iff_of_false (by simp) (truth.bot n A b)⟩
  · have l := ih u (by simp) n hu (subBudget b (by simp)) X hx
    have r := ih v (by simp) n hv (subBudget b (by simp)) X hx
    exact (l.conj r).convert (fun A => (truth.conj _ _ _ A b hu hv).symm)
  · have l := ih u (by simp) n hu (subBudget b (by simp)) X hx
    have r := ih v (by simp) n hv (subBudget b (by simp)) X hx
    exact (l.disj r hx).convert (fun A => (truth.disj _ _ _ A b hu hv).symm)
  · have d : u+(n+1) ≤ N := bindBudget b (by simp)
    have no := project (bounds n u hu d I ok X hx).2 hx
      (fun Z hz => (ih u (by simp) _ hu d Z hz).neg hz)
    exact (no.neg hx).convert (fun A => by rw [truth.all _ _ _ b hu]; simp)
  have d : u+(n+1) ≤ N := bindBudget b (by simp)
  exact (project (bounds n u hu d I ok X hx).1 hx (ih u (by simp) _ hu d)).convert
    (fun A => (truth.exs _ _ _ b hu).symm)

/-- Use a fixed dummy tail. The result on the product is projected
onto its first coordinate, then identified with the exact ambient cut. -/
theorem cuts (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (de : ℒₒᵣ-relation E)
    (truth : Truth N E H J) (bounds : Witnesses W N H) :
    ListedSets W C H N := by
  constructor
  intro t sf bd I ok X hx Y exactY
  have ad := adequate α
  have base : Row W 0 I I I :=
    ⟨ok,fun i => (ok i).choose,by simp,by simp⟩
  have hd : C base.input := (ok 0).choose_spec
  have dummy := Construct.two ad.toClosedList _ _ hd hd
  have prod := ad.prod hx.choose_spec dummy
  obtain ⟨r,m,a⟩ := select sat room dl dj de truth bounds ok sf bd _ prod
  obtain ⟨s,ms,mem⟩ := ad.cut prod m (p := fun z => z ∈ r) (fun _ _ => Iff.rfl)
  suffices Y = SetTheory.domain s by rw [this]; exact ad.dom ms
  apply SetTheory.mem_ext_iff.mpr
  intro u
  obtain ⟨x,l,rfl⟩ := W.onto u
  rw [exactY x l,cut,← W.obj_mem (hx := l) (hy := hx.choose),SetTheory.mem_domain_iff]
  by_cases e : W.obj x l ∈ W.obj X hx.choose
  · have j : J x := ⟨l,down ad.toClosedList hx.choose_spec e⟩
    have push : ∃ q, ∃ g : Row W 1 I (prepend x I) q, g.input = ⟨W.obj x l,base.input⟩ₖ := by
      simpa only [zero_add] using base.push j
    obtain ⟨q,g,eq⟩ := push
    have z : base.input ∈ doubleton base.input base.input := by simp
    have read : ⟨W.obj x l,base.input⟩ₖ ∈ r ↔ H t 1 (prepend x I) := by
      rw [← eq]
      exact a _ q g (by rw [eq]; exact kpair_mem_iff.mpr ⟨e,z⟩)
    simp [mem,e,read]
  simp [mem,e]

end Stack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
