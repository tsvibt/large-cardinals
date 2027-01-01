module

public import Cardinals.Triples.Upper

/-!
# U3 for an internally finite array of marks

Span induction is on the numbers of the arithmetic model. It works even
when the externally ordered set of mark indices is ill-founded.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {g e s m n : V}

def Hit (g e s m i j k l : V) : Prop :=
  ∃ x ∈ s, Triple true g e m x i j k ∧ Fourth true g e s x (zget m k) (zget m l)

def Windows (g e s m n : V) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n,
    j = i+1 → k = j+1 → l = k+1 → Hit g e s m i j k l

def Span (g e s m n b : V) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n,
    i < j → j < k → k < l → l ≤ i+b → Hit g e s m i j k l

def hitDef : 𝚺ᴬ₀.Semisentence 8 := .mkSigma
  “g e s m i j k l. ∃ x ∈' s, !(tripleDef true) g e m x i j k ∧
    ∃ c <⁺ m, !zgetDef c m k ∧ ∃ d <⁺ m, !zgetDef d m l ∧ !(fourthDef true) g e s x c d”

instance hit_defined :
    𝚺ᴬ₀.Defined (V := V)
      (fun v ↦ Hit (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) hitDef :=
  .mk fun v ↦ by simp [hitDef, Hit, get_le]

def spanDef : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
  “b g e s m n. ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, i < j → j < k → k < l →
     l ≤ i+b → !hitDef g e s m i j k l”

theorem span_definable (g e s m n : V) : 𝚺ᴬ₁-Predicate (Span g e s m n) := by
  have d : 𝚺ᴬ₁.Defined (V := V)
      (fun v ↦ Span (v 1) (v 2) (v 3) (v 4) (v 5) (v 0)) spanDef :=
    .mk fun v => by simp [spanDef, Span]
  simpa using Bounding.HierarchySymbol.Definable.retractiont (n := 1)
    d.to_definable ![#0, &g, &e, &s, &m, &n]

theorem hit_iff (v : Valid true g e s) (p : Marks true g e s m n) (i j k l : Idx n) :
    Hit g e s m i j k l ↔ ∃ x, v.table.four x (p.read i) (p.read j) (p.read k) (p.read l) := by
  have t := v.rep.triple (m := m) (p := p.read) (fun _ => rfl)
  have f := v.rep.fourth
  constructor
  · rintro ⟨x,hx,h,u⟩
    let a : Labels s := ⟨x,hx⟩
    exact ⟨a,(t a i j k).mp h,(f a (p.read k) (p.read l)).mp u⟩
  · rintro ⟨x,h,u⟩
    exact ⟨x,x.property,(t x i j k).mpr h,(f x (p.read k) (p.read l)).mpr u⟩

theorem five (v : Valid true g e s) (p : Marks true g e s m n)
    {i j k l d : V} (ij : i < j) (jk : j < k) (kl : k < l) (ld : l < d) (dn : d < n)
    (u : Hit g e s m i j k l) (w : Hit g e s m j k l d) :
    Hit g e s m i k l d ∧ Hit g e s m i j l d ∧ Hit g e s m i j k d := by
  let D : Idx n := ⟨d,dn⟩
  let L : Idx n := ⟨l,ld.trans dn⟩
  let K : Idx n := ⟨k,kl.trans L.property⟩
  let J : Idx n := ⟨j,jk.trans K.property⟩
  let I : Idx n := ⟨i,ij.trans J.property⟩
  have marked := (v.rep.marks (m := m) (p := p.read) (fun _ => rfl)).mp p
  obtain ⟨x,h⟩ := (hit_iff v p I J K L).mp u
  obtain ⟨y,t⟩ := (hit_iff v p J K L D).mp w
  obtain ⟨a,b,c⟩ := v.table.five_points (marked.2 I J ij) (marked.2 J K jk) (marked.2 K L kl) h t
  exact ⟨(hit_iff v p I K L D).mpr ⟨_,a⟩, (hit_iff v p I J L D).mpr ⟨_,b⟩,
    (hit_iff v p I J K D).mpr ⟨_,c⟩⟩

theorem fill (v : Valid true g e s) (p : Marks true g e s m n) (w : Windows g e s m n) :
    Data true g e s m n := by
  refine ⟨v,p,trivial,?_⟩
  suffices ∀ b, Span g e s m n b from
    fun i hi j hj k hk l hl ij jk kl => this l i hi j hj k hk l hl ij jk kl le_add_self
  refine ISigma1.sigma1_succ_induction (span_definable g e s m n) ?_ ?_
  · intro i _ j _ k _ l _ ij jk kl bound
    exact False.elim ((not_le.mpr (ij.trans (jk.trans kl))) (by simpa using bound))
  intro b ih i hi j hj k hk l hl ij jk kl bound
  have front (x : V) (xl : x < l) : x ≤ i + b :=
    lt_succ_iff_le.mp (xl.trans_le (by rwa [add_assoc]))
  have back (x : V) (ix : i < x) : l ≤ x + b := by
    apply le_trans bound
    rw [add_comm b, ← add_assoc]
    exact add_le_add_left (lt_iff_succ_le.mp ix) _
  rcases (lt_iff_succ_le.mp ij).eq_or_lt with u | u
  · rcases (lt_iff_succ_le.mp jk).eq_or_lt with t | t
    · rcases (lt_iff_succ_le.mp kl).eq_or_lt with r | r
      · exact w i hi j hj k hk l hl u.symm t.symm r.symm
      have a := lt_add_one k
      exact (five v p ij jk a r hl
        (ih i hi j hj k hk _ (r.trans hl) ij jk a (front _ r))
        (ih j hj k hk _ (r.trans hl) l hl jk a r (back _ ij))).2.2
    have a := lt_add_one j
    exact (five v p ij a t kl hl
      (ih i hi j hj _ (t.trans hk) k hk ij a t (front _ kl))
      (ih j hj _ (t.trans hk) k hk l hl a t kl (back _ ij))).2.1
  have a := lt_add_one i
  exact (five v p a u jk kl hl
    (ih i hi _ (u.trans hj) j hj k hk a u jk (front _ kl))
    (ih _ (u.trans hj) j hj k hk l hl u jk kl (back _ a))).1

def windowsDef : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “g e s m n. ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, j = i+1 → k = j+1 → l = k+1 →
    !hitDef g e s m i j k l”

instance windows_defined :
    𝚺ᴬ₀.Defined (V := V)
      (fun v ↦ Windows (v 0) (v 1) (v 2) (v 3) (v 4)) windowsDef :=
  .mk fun v ↦ by simp [windowsDef, Windows]

/-- The same codes suffice. No resizing or re-encoding of the table occurs. -/
def fillSentence : ArithmeticSentence :=
  “∀ g e s m n, !(validDef true) g e s → !(marksDef true) g e s m n →
    !windowsDef g e s m n → !(dataDef true) g e s m n”

theorem fill_in_isigma1 : 𝗜𝚺₁ ⊢ fillSentence := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simp only [fillSentence, models_iff, Semiformula.eval_all]
  simp
  exact fun _ _ _ _ _ => fill

end Cardinals.Triples.Code

namespace Cardinals.Triples
open SetTheory
open scoped Internal

/-- For each internal request it suffices to give an internal table with
overlapping windows. The mark indices need not be externally finite. -/
theorem upper_of_internal_windows
    (build : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, Huge.Witness k l d U → ∀ n : Omega.translation.Model V,
        ∃ g e s m, Code.Valid true g e s ∧ Code.Marks true g e s m n ∧ Code.Windows g e s m n) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply upper_of_internal_Q
  intro V _ _ _ k l d U w n
  obtain ⟨g,e,s,m,v,p,u⟩ := build V k l d U w n
  exact (Code.fill v p u).bound

end Cardinals.Triples
end
