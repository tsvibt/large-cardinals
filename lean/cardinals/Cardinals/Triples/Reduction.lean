module

public import Cardinals.Triples.Decode
public import Cardinals.Bounds

/-! The direct cut, uniformly over nonstandard arithmetic models.
Use the last three spare marks to obtain short representatives even when n < 3.
The carrier and the new mark array are themselves numbers of the model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {g e s m n : V}

/-- Form the set of short labels by arithmetic comprehension. -/
theorem shortSet (g e s : V) :
    ∃ b : V, ∀ x, x ∈ b ↔ x ∈ s ∧ op g x (op g x (op g x x)) = e := by
  have d : 𝚺ᴬ₁-Predicate (fun x => x ∈ s ∧ op g x (op g x (op g x x)) = e) := by
    unfold op
    definability
  exact (finite_comprehension₁! d ⟨s, fun _ h => lt_of_mem h.1⟩).exists

/-- Select representatives using finite definable choice in the number model. -/
theorem pick {b : V}
    (ok : ∀ i < n, ∃ y ∈ b, ties true g e y (zget m i)) :
    ∃ u : V, ∀ i < n, zget u i ∈ b ∧ ties true g e (zget u i) (zget m i) := by
  have d : 𝚺ᴬ₁-Relation (fun i y => y ∈ b ∧ ties true g e y (zget m i)) := by
    simp only [ties, cmp, exponent, ↓reduceIte, Function.iterate_succ_apply, Function.iterate_zero_apply, op]
    definability
  obtain ⟨u,hu,dom,good⟩ := sigmaOne_skolem d (s := under n)
    (fun i hi => ok i (mem_under_iff.mp hi))
  exact ⟨u, fun i hi => good _ _ (hu.zget_mem (by simpa [dom] using hi))⟩

def more (n : V) := n + 1 + 1 + 1

def embed (i : Idx n) : Idx (more n) :=
  ⟨i, lt_trans i.property (by simp [more])⟩

section Rows
variable {α : Type*} {T : Table α 4} {p : Idx (more n) → α}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- A fourth point supplies a live short row in the ambient table. -/
theorem row (h : T.IsQ p) {i j k l : Idx (more n)}
    (ij : i < j) (jk : j < k) (kl : k < l) :
    ∃ x, T.short x ∧ T.three x (p i) (p j) (p k) ∧ T.live x (p k) (p l) := by
  obtain ⟨z,hz⟩ := h.2 i j k l ij jk kl
  exact T.cut_row hz (h.1.2 _ _ ij) (h.1.2 _ _ jk) (h.1.2 _ _ kl)
    ((T.lt_e_iff _).mp (h.1.1 _))

theorem representative (h : T.IsQ p) (i : Idx n) :
    ∃ x, T.short x ∧ T.tie x (p (embed i)) := by
  let a : Idx (more n) := ⟨n, by simp [more]⟩
  let b : Idx (more n) := ⟨n + 1, by simp [more]⟩
  let c : Idx (more n) := ⟨n + 1 + 1, by simp [more]⟩
  obtain ⟨x,hx,t,_⟩ := row h (show embed i < a from i.property)
    (show a < b from lt_add_one n) (show b < c from lt_add_one (n+1))
  exact ⟨x,hx,t.1⟩

theorem toF (h : T.IsQ p) (a : Idx n → {x // T.short x})
    (ha : ∀ i, T.tie (a i).val (p (embed i))) : T.cutTable.IsF a := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun i => (T.cut_lt _ _).mpr (T.lt_of_le_of_lt (ha i).1 (h.1.1 _))
  · intro i j ij
    exact (T.cut_lt _ _).mpr
      (T.lt_of_le_of_lt (ha i).1 (T.lt_of_lt_of_le (h.1.2 (embed i) (embed j) ij) (ha j).2))
  · intro i j k ij jk
    let l : Idx (more n) := ⟨n, by simp [more]⟩
    obtain ⟨x,hx,t,_⟩ := row h (show embed i < embed j from ij)
      (show embed j < embed k from jk) (show embed k < l from k.property)
    exact ⟨⟨x,hx⟩, (T.cut_three _ _ _ _).mpr
      (T.three_congr t (T.tie_symm (ha i)) (T.tie_symm (ha j)) (T.tie_symm (ha k)))⟩
  · intro i j k l ij jk kl
    obtain ⟨x,hx,t,v⟩ := row h (show embed i < embed j from ij)
      (show embed j < embed k from jk) (show embed k < embed l from kl)
    exact ⟨⟨x,hx⟩, (T.cut_three _ _ _ _).mpr
      (T.three_congr t (T.tie_symm (ha i)) (T.tie_symm (ha j)) (T.tie_symm (ha k))),
      T.cut_live _ _ _ (T.live_congr v (T.tie_symm (ha k)) (T.tie_symm (ha l)))⟩

end Rows

/-- The same operation code serves on the smaller carrier. The chosen marks
are equivalent in level to the original ones and may differ as labels. -/
theorem Data.reduce (H : Data true g e s m (more n)) :
    ∃ b u, Data false g e b u n := by
  let T : Table (Labels s) 4 := H.1.table
  let p := H.2.1.read
  have Q : T.IsQ p := H.spec
  obtain ⟨b,hb⟩ := shortSet g e s
  have key (x : Labels s) : x.val ∈ b ↔ T.short x :=
    by
      rw [hb, and_iff_right x.property]
      exact ⟨fun u => Subtype.ext u, fun u => congrArg Subtype.val u⟩
  have carrier (z : V) : z ∈ b ↔ ∃ x : {x // T.short x}, x.val.val = z := by
    constructor
    · intro hz
      let a : Labels s := ⟨z,((hb _).mp hz).1⟩
      exact ⟨⟨a, (key a).mp hz⟩, rfl⟩
    · rintro ⟨x,rfl⟩
      exact (key x.val).mpr x.property
  have C : Rep (q := false) T.cutTable (fun x => x.val.val) g e b :=
    ⟨fun _ _ h => Subtype.ext (Subtype.ext h), carrier, rfl, fun _ _ => rfl⟩
  have ok : ∀ i < n, ∃ y ∈ b, ties true g e y (zget m i) := by
    intro i hi
    obtain ⟨x,hx,t⟩ := representative Q ⟨i,hi⟩
    exact ⟨x.val,(key x).mpr hx, (H.1.rep.tied x (p (embed ⟨i,hi⟩))).mpr t⟩

  obtain ⟨u,hu⟩ := pick ok
  have lift (i : Idx n) := (carrier _).mp (hu i i.property).1
  choose a ha using lift
  have tied (i : Idx n) : T.tie (a i).val (p (embed i)) := by
    apply (H.1.rep.tied _ _).mp
    change ties true g e (a i).val.val (zget m i)
    rw [ha i]
    exact (hu i i.property).2
  exact ⟨b,u,(C.data (p := a) (m := u) (fun i => (ha i).symm)).mpr (toF Q a tied)⟩

theorem cut (n : V) (H : ∃ w, Check true (more n) w) : ∃ w, Check false n w := by
  obtain ⟨_,g,_,e,_,s,_,m,_,h⟩ := H
  obtain ⟨b,u,hf⟩ := Data.reduce h
  exact hf.bound

end Cardinals.Triples.Code
end
