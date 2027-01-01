module

public import Cardinals.Triples.InnerApplication
public import Cardinals.Triples.ConstructStrong

/-!
# Numeral absoluteness for transitive restrictions of bounded truth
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

def domain (W : Matrix.Presentation E L α) (C : α → Prop) (x : V) :=
  ∃ h : L x, C (W.obj x h)

def restrict (W : Matrix.Presentation E L α) (C : α → Prop) :
    Matrix.Presentation E (domain W C) (Construct.World C) where
  obj x h := ⟨W.obj x h.choose,h.choose_spec⟩
  onto u := by
    obtain ⟨x,hx,e⟩ := W.onto u.val
    exact ⟨x,⟨hx,e.symm ▸ u.property⟩,Subtype.ext e⟩
  obj_eq := Subtype.ext_iff.trans W.obj_eq
  obj_mem := W.obj_mem

theorem one (W : Matrix.Presentation E L α) (hx : L x) (I : V) :
    NamesFor W (prepend x I) ![W.obj x hx] :=
  NamesFor.push (e := ![]) (fun j => Fin.elim0 j) hx

theorem unroll (W : Matrix.Presentation E L α) (sat : Truth N E G L) (hx : L x) (bd : numCode (n+1)+1 ≤ N) (I : V) :
    G (numCode (n+1)) 1 (prepend x I) ↔
    ∃ y, ∃ hy : L y, G (numCode n) 1 (prepend y I) ∧
      ∀ z : α, z ∈ W.obj x hx ↔
        z = W.obj y hy ∨ z ∈ W.obj y hy := by
  rw [numCode_succ,Reflection.wrap] at bd ⊢
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1+1 : V) ⌜increment⌝ := by
    simpa [← one_add_one_eq_two] using Sentence.quote_isSemiformula (V := V) increment
  have h := raiseForm f (show (1 : V) ≤ 1+1 from le_self_add)
  have b : qqAnd (numCode n) ⌜increment⌝+(1+1) ≤ N := bindBudget bd (by simp)
  rw [sat.exs _ _ _ bd (IsSemiformula.and.mpr ⟨h,g⟩)]
  refine exists_congr fun y => ?_
  rw [sat.conj _ _ _ _ b h g,← padding sat f le_self_add
    (subBudget b (by simp)) (drop_second x y I)]
  have step (hy : L y) :
      G ⌜increment⌝ (1+1) (prepend y (prepend x I)) ↔
      ∀ z : α, z ∈ W.obj x hx ↔
        z = W.obj y hy ∨ z ∈ W.obj y hy := by
    have e : ((2 : ℕ) : V) = 1+1 := by norm_num
    have r := sat.read_standard increment ((one W hx I).push hy)
      (by rw [e]; exact subBudget b (by simp))
    rw [e] at r
    exact r.trans (by simp [increment,isSucc]; rfl)
  exact ⟨fun ⟨hy,v,t⟩ => ⟨hy,v,(step hy).mp t⟩,fun ⟨hy,v,t⟩ => ⟨hy,v,(step hy).mpr t⟩⟩

/-- Lift the successor test using transitivity at both arguments. -/
theorem lift_step (c : Construct.InnerClub C) (u v : Construct.World C)
    (step : ∀ z, z ∈ u ↔ z = v ∨ z ∈ v) (z : α) :
    z ∈ u.val ↔ z = v.val ∨ z ∈ v.val := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := c.mem_val.mp h
    exact ((step t).mp ht).imp_left (congrArg Subtype.val)
  rintro (rfl | h)
  · exact (step v).mpr (.inl rfl)
  obtain ⟨t,ht,rfl⟩ := c.mem_val.mp h
  exact (step t).mpr (.inr ht)

/-- Induction runs in the arithmetic model. The code and the numeral
index may both be nonstandard. No correctness assumption on schemes. -/
theorem numeral (W : Matrix.Presentation E L α) (c : Construct.InnerClub C)
    (dd : ℒₒᵣ-predicate (domain W C))
    (outer : Truth M E G L) (inner : Truth N E H (domain W C))
    (hx : domain W C x) (bn : numCode n+1 ≤ N) (bm : numCode n+1 ≤ M)
    (hit : H (numCode n) 1 (prepend x I)) : G (numCode n) 1 (prepend x I) := by
  let Q := fun i : V => numCode i+1 ≤ N → numCode i+1 ≤ M →
    ∀ u, domain W C u → H (numCode i) 1 (prepend u I) → G (numCode i) 1 (prepend u I)
  have dQ : ℒₒᵣ-predicate Q := by
    have := inner.defined
    have := outer.defined
    have : ℒₒᵣ-function₁[V] numCode := FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
    unfold Q
    definability
  refine Descent.induction dQ ?_ ?_ n bn bm x hx hit
  · intro hn hm u hu h
    have eq : numCode (0 : V) = ⌜isEmpty⌝ := numberRec.result_zero _
    rw [eq] at hn hm h ⊢
    have t := inner.read_standard isEmpty (one (restrict W C) hu I) (by simpa using hn)
    have r := outer.read_standard isEmpty (one W hu.choose I) (by simpa using hm)
    rw [Nat.cast_one] at t r
    have empty : SetTheory.IsEmpty ((restrict W C).obj u hu) := t.mp h
    apply r.mpr
    change SetTheory.IsEmpty (W.obj u hu.choose)
    intro z hz
    obtain ⟨v,hv,_⟩ := (c.mem_val (x := (restrict W C).obj u hu)).mp hz
    exact empty v hv
  intro i ih hn hm u hu h
  have lt : numCode i < numCode (i+1) := by
    rw [numCode_succ,Reflection.wrap]
    exact lt_trans (show numCode i < qqAnd (numCode i) ⌜increment⌝ by simp) (by simp)
  obtain ⟨v,hv,prev,step⟩ := (unroll (restrict W C) inner hu hn I).mp h
  exact (unroll W outer hu.choose hm I).mpr
    ⟨v,hv.choose,ih (subBudget hn lt) (subBudget hm lt) v hv prev,
      lift_step c ((restrict W C).obj u hu) ((restrict W C).obj v hv) step⟩

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
