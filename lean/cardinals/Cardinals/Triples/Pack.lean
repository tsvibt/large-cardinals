module

public import Cardinals.Triples.InternalWindows

/-! Code tables whose entries are definable with parameters in the surrounding
membership model. The induction is set-theoretic, so the operation and mark
list need not be definable in the much smaller language of arithmetic. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Internal
open Omega IsMapping
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

local notation "N" => translation.Model V

/-- Extend an arbitrary code without putting any conditions on its unused entries. -/
theorem appendCode {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (g n y : M) :
    ∃ u : M, zget u n = y ∧ ∀ i < n, zget u i = zget g i := by
  let R := fun i z => (i = n ∧ z = y) ∨ (i ≠ n ∧ z = zget g i)
  have d : 𝚺ᴬ₁-Relation R := by unfold R; definability
  have ok : ∀ i ∈ under (n + 1), ∃ z, R i z := by
    intro i _
    by_cases h : i = n
    · exact ⟨y,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,.inr ⟨h,rfl⟩⟩
  obtain ⟨u,hu,dom,good⟩ := sigmaOne_skolem d ok
  have rel (i : M) (hi : i ≤ n) : R i (zget u i) :=
    good _ _ (hu.zget_mem (by rw [dom,mem_under_iff]; exact le_iff_lt_succ.mp hi))
  refine ⟨u,?_,?_⟩
  · simpa [R] using rel n le_rfl
  · intro i hi
    simpa [R,hi.ne] using rel i hi.le

def Reads (g i y : V) : Prop := V ⊧/![y,g,i] (translation.translate zgetDef.val)

instance reads_defined : ℒₛₑₜ-relation₃[V] Reads via
    “g i y. !(translation.translate zgetDef.val) y g i” :=
  ⟨fun v => by simp [Reads]⟩

instance reads_definable : ℒₛₑₜ-relation₃[V] Reads := reads_defined.to_definable

theorem eval_three (φ : ArithmeticSemisentence 3) (y g i : N) :
    (V ⊧/![y.val,g.val,i.val] (translation.translate φ)) ↔
      (@Semiformula.Eval _ _ _ _ (standardModel N) ![y,g,i] Empty.elim φ) := by
  have h := DirectTranslation.Model.evalb_translate_iff
    (π := translation) (φ := φ) (e := ![y,g,i])
  rw [same] at h
  simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

theorem reads_iff (g i y : N) : Reads g.val i.val y.val ↔ y = zget g i := by
  rw [Reads, eval_three]
  simp

theorem nat (i : N) : i.val ∈ (ω : V) := (dom_iff _).mp i.dom

def num (i : V) (hi : i ∈ (ω : V)) : N := ⟨i,(dom_iff _).mpr hi⟩

/-- A definable relation on an internal initial segment can be Skolemized
by a single arithmetic graph. The relation may use arbitrary set parameters. -/
theorem pack (R : V → V → Prop) (d : ℒₛₑₜ-relation R) (n : N)
    (tot : ∀ i : N, i < n → ∃ y : N, R i.val y.val) :
    ∃ g : N, ∀ i : N, i < n → R i.val (zget g i).val := by
  let P := fun a : V => ∃ g ∈ (ω : V), ∀ i ∈ a, i ∈ n.val →
    ∃ y ∈ (ω : V), Reads g i y ∧ R i y
  have defP : ℒₛₑₜ-predicate P := by unfold P; definability
  have base : P 0 := ⟨0,zero_mem_ω,by simp [zero_def]⟩
  have step (a : V) (ha : a ∈ (ω : V)) (ih : P a) : P (succ a) := by
    obtain ⟨g,hg,good⟩ := ih
    by_cases hn : a ∈ n.val
    · obtain ⟨y,hy⟩ := tot (num a ha) hn
      obtain ⟨u,atA,rest⟩ := appendCode (num g hg) (num a ha) y
      refine ⟨u.val,nat u,?_⟩
      intro i hi ib
      rcases mem_succ_iff.mp hi with rfl | lt
      · exact ⟨y.val,nat y,(reads_iff u (num i ha) y).mpr atA.symm,hy⟩
      have hiω := IsTransitive.ω.transitive _ ha i lt
      obtain ⟨z,hz,h,ok⟩ := good i lt ib
      refine ⟨z,hz,(reads_iff u (num i hiω) (num z hz)).mpr ?_,ok⟩
      rw [rest _ (show num i hiω < num a ha from lt)]
      exact (reads_iff (num g hg) (num i hiω) (num z hz)).mp h
    · refine ⟨g,hg,?_⟩
      intro i hi ib
      exact good i ((mem_succ_iff.mp hi).resolve_left (fun eq => hn (eq ▸ ib))) ib
  obtain ⟨g,hg,h⟩ := naturalNumber_induction P defP base step _ (nat n)
  refine ⟨num g hg,?_⟩
  intro i hi
  obtain ⟨y,hy,t,r⟩ := h i.val hi hi
  rw [← (reads_iff (num g hg) i (num y hy)).mp t]
  exact r

/-- Store a square array by first coding its rows. -/
theorem pack₂ (R : V → V → V → Prop) (d : ℒₛₑₜ-relation₃ R) (k : N)
    (tot : ∀ i : N, i < k → ∀ j : N, j < k → ∃ y : N, R i.val j.val y.val) :
    ∃ g : N, ∀ i : N, i < k → ∀ j : N, j < k → R i.val j.val (Code.op g i j).val := by
  let row (i r : V) := ∀ j ∈ k.val, ∃ y ∈ (ω : V), Reads r j y ∧ R i j y
  have drow : ℒₛₑₜ-relation row := by unfold row; definability
  have ok (i : N) (hi : i < k) : ∃ r : N, row i.val r.val := by
    obtain ⟨r,hr⟩ := pack (R i.val) (by definability) k (tot i hi)
    refine ⟨r,?_⟩
    intro j hj
    let b := num j (IsTransitive.ω.transitive _ (nat k) j hj)
    exact ⟨_,nat (zget r b),(reads_iff r b _).mpr rfl,hr b hj⟩
  obtain ⟨g,hg⟩ := pack row drow k ok
  refine ⟨g,?_⟩
  intro i hi j hj
  obtain ⟨y,hy,u,h⟩ := hg i hi j.val hj
  unfold Code.op
  rw [← (reads_iff (zget g i) j (num y hy)).mp u]
  exact h

/-- Label the carrier by an internal initial segment. Both graphs have to
be definable in the membership language on the indicated input domains.
There is no condition on their values outside those domains. -/
structure Listed (k n : N) where
  table : Table (Code.Idx k) 4
  marks : Code.Idx n → Code.Idx k
  increasing : table.Marked marks
  op_graph : ∃ R : V → V → V → Prop, (ℒₛₑₜ-relation₃ R) ∧
    ∀ i j : Code.Idx k, ∀ z : N, R i.val.val j.val.val z.val ↔ z = (table.op i j).val
  mark_graph : ∃ R : V → V → Prop, (ℒₛₑₜ-relation R) ∧
    ∀ i : Code.Idx n, ∀ z : N, R i.val.val z.val ↔ z = (marks i).val
  windows : ∀ i j t l : Code.Idx n, j.val = i.val+1 → t.val = j.val+1 → l.val = t.val+1 →
    ∃ x, table.four x (marks i) (marks j) (marks t) (marks l)

theorem Listed.encode {k n : N} (a : Listed k n) :
    ∃ g e s m, Code.Valid true g e s ∧ Code.Marks true g e s m n ∧ Code.Windows g e s m n := by
  obtain ⟨R,d,r⟩ := a.op_graph
  obtain ⟨P,f,p⟩ := a.mark_graph
  obtain ⟨g,hg⟩ := pack₂ R d k (fun i hi j hj => ⟨_,(r ⟨i,hi⟩ ⟨j,hj⟩ _).mpr rfl⟩)
  obtain ⟨m,hm⟩ := pack P f n (fun i hi => ⟨_,(p ⟨i,hi⟩ _).mpr rfl⟩)
  have rep : Code.Rep (q := true) a.table Subtype.val g a.table.e.val (under k) := by
    refine ⟨Subtype.val_injective, ?_, rfl, ?_⟩
    · intro z
      rw [mem_under_iff]
      exact ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
    · intro i j
      exact ((r i j _).mp (hg i i.property j j.property)).symm
  have eq (i : Code.Idx n) : zget m i = (a.marks i).val := (p i _).mp (hm i i.property)
  refine ⟨g,a.table.e.val,under k,m,rep.valid,(rep.marks eq).mpr a.increasing,?_⟩
  intro i hi j hj t ht l hl ij jt tl
  let I : Code.Idx n := ⟨i,hi⟩
  let J : Code.Idx n := ⟨j,hj⟩
  let K : Code.Idx n := ⟨t,ht⟩
  let L : Code.Idx n := ⟨l,hl⟩
  obtain ⟨x,u,v⟩ := a.windows I J K L ij jt tl
  refine ⟨x.val,rep.mem _,(rep.triple eq x I J K).mpr u,?_⟩
  rw [show zget m t = _ from eq K, show zget m l = _ from eq L]
  exact (rep.fourth x _ _).mpr v

/-- The set-theoretic construction may work entirely with definable tables
and consecutive windows. Arithmetic graph codes are produced here. -/
theorem upper_of_listed
    (build : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ a b c U : M, Huge.Witness a b c U → ∀ n : translation.Model M,
        ∃ k, Nonempty (Listed k n)) :
    twoHuge ⊢ translation.translate F := by
  apply upper_of_internal_windows
  intro M _ _ _ a b c U w n
  obtain ⟨k,⟨t⟩⟩ := build M a b c U w n
  exact t.encode

end Cardinals.Triples.Internal
end
