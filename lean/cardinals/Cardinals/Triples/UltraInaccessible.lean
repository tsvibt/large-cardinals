module

public import Cardinals.Triples.UltraClosure
public import Cardinals.Triples.Positive

/-! Inaccessibility at all three points of the measure hypothesis.
The proof for the two larger points uses the internal increasing enumerations
from the seed. It compares short sequences and rows of bits directly, without
assuming an external well-order of the ordinals. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge
open Iteration Cardinals.Triples.Positive

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n : V}

theorem inj_eval {f X Y a b : V} (hf : f ∈ Y ^ X) (inj : Injective f)
    (ha : a ∈ X) (hb : b ∈ X) (eq : f ‘ a = f ‘ b) : a = b := by
  have p := (at_argument hf ha).1
  rw [eq] at p
  exact inj a b _ p (at_argument hf hb).1

/-- In a table of k many rows of b < k bits, two rows coincide. -/
theorem repeat_row (ik : Inaccessible k) {b : V} (hb : b ∈ k) (P : V → V → Prop)
    (defP : ℒₛₑₜ-relation P) :
    ∃ x ∈ k, ∃ y ∈ k, x ≠ y ∧ ∀ a ∈ b, (P x a ↔ P y a) := by
  let R (x B : V) := ∀ a, a ∈ B ↔ a ∈ b ∧ P x a
  have cover (x : V) (_ : x ∈ k) : ∃ B ∈ ℘ b, R x B := by
    obtain ⟨B,hB⟩ := separation_exists b (P x) (by definability)
    exact ⟨B,mem_power_iff.mpr (fun _ ha => ((hB _).mp ha).1),hB⟩
  obtain ⟨f,hf,rows⟩ := bounded_choice k (℘ b) R (by unfold R; definability) cover
  obtain ⟨d,hd,g,hg,inj⟩ := ik.2.2.2 b hb
  let S (i x : V) := (∃ y ∈ k, g ‘ (f ‘ y) = i) → g ‘ (f ‘ x) = i
  have total (i : V) (_ : i ∈ d) : ∃ x ∈ k, S i x := by
    by_cases h : ∃ y ∈ k, g ‘ (f ‘ y) = i
    · obtain ⟨y,hy,e⟩ := h
      exact ⟨y,hy,fun _ => e⟩
    · exact ⟨_,hd,fun p => (h p).elim⟩
  obtain ⟨r,hr,select⟩ := bounded_choice d k S (by unfold S; definability) total
  obtain ⟨x,hx,bound⟩ := ik.2.2.1 d hd r hr
  have xf := (at_argument hf hx).2
  let i := g ‘ (f ‘ x)
  have hi := (at_argument hg xf).2
  have hy := (at_argument hr hi).2
  have eq := inj_eval hg inj (at_argument hf hy).2 xf (select i hi ⟨x,hx,rfl⟩)
  refine ⟨_,hx,_,hy,(ne_of_mem (bound i hi)).symm,?_⟩
  intro a ha
  have p := rows _ hy a
  rw [eq] at p
  simpa [ha] using (rows x hx a).symm.trans p

namespace Ultra
variable (h : Ultra I U)
include h

theorem preimage_def (A : h.Model) : ℒₛₑₜ-predicate (fun a => h.j a ∈ A) := by
  obtain ⟨g,rfl⟩ := h.surj A
  let P (a : V) := ∃ D ∈ U, ∀ i ∈ D, a ∈ g.read i
  have d : ℒₛₑₜ-predicate P := by unfold P; definability
  refine Language.DefinablePred.of_iff d (fun a => ?_)
  simpa [Function.comp_def, Large, P] using h.at_point g “X a. a ∈ X” ![a]

theorem transfer {k : V} (ik : Inaccessible k) : Inaccessible (h.j k) := by
  simpa [Function.comp_def,ik] using h.elementary Inaccessible.dfn ![k]

end Ultra

namespace Witness
variable (W : Witness k l n U)
include W

/-- All subsets of smaller ordinals in the target come from the source. -/
theorem lift_small {b : V} (hb : b ∈ k) (A : W.ultra.Model) (sub : A ⊆ W.ultra.j b) :
    ∃ B : V, B ⊆ b ∧ W.ultra.j B = A := by
  let h := W.ultra
  obtain ⟨B,hB⟩ := separation_exists b (fun a => h.j a ∈ A) (h.preimage_def A)
  have small : B ⊆ b := fun _ hx => ((hB _).mp hx).1
  refine ⟨B,small,mem_ext_iff.mpr ?_⟩
  intro x
  rw [W.small_subset b hb B small]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ((hB _).mp ha).2
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (W.critical.1 b hb x).mp (sub x hx)
    exact ⟨a,(hB _).mpr ⟨ha,hx⟩,rfl⟩

theorem first_inaccessible : Inaccessible k := by
  let h := W.ultra
  let c := h.seed ∩ h.j k
  have hc : c ∈ h.j k := W.critical.2.1
  have : IsOrdinal k := W.first.1
  refine ⟨W.first.1,W.first.2.1,?_,?_⟩
  · intro b hb f hf
    have t := h.elementary
      (f“k b f. ∃ d ∈ k, ∀ i ∈ b, !value.dfn f i ∈ d”) ![k,b,f]
    simp [Function.comp_def] at t
    apply t.mpr
    refine ⟨c,hc,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (W.critical.1 b hb x).mp hx
    rw [h.j_eval]
    exact (W.critical.2.2 _).mpr ⟨_,(at_argument hf ha).2,rfl⟩
  · intro b hb
    apply (ordinal_comparison (k := k) (℘ b)).resolve_left
    rintro ⟨f,hf,inj⟩
    have t := h.elementary
      (f“k b f. f ∈ !function.dfn (!power.dfn b) k ∧ !Injective.dfn f”) ![k,b,f]
    have im : h.j f ∈ (℘ (h.j b)) ^ (h.j k) ∧ Injective (h.j f) := by
      simpa [Function.comp_def,hf,inj] using t
    obtain ⟨B,_,eq⟩ := W.lift_small hb _ (mem_power_iff.mp (at_argument im.1 hc).2)
    have s := h.elementary (f“k f B. ∃ x ∈ k, !value.dfn f x = B”) ![k,f,B]
    simp [Function.comp_def] at s
    obtain ⟨a,ha,fa⟩ := s.mpr ⟨c,hc,eq.symm⟩
    have ca := (W.critical.2.2 (h.j a)).mpr ⟨_,ha,rfl⟩
    exact ne_of_mem ca (inj_eval im.1 im.2 ((h.elementary.mem_iff _ _).mp ha) hc
      (by rw [h.j_eval,fa,eq]))

end Witness


namespace Ultra

/-- Transfer inaccessibility back along the internal enumeration of the
image. A short sequence is pulled across the enumeration by taking the
unique preimage of each value. Rows of bits need only be read on image
points, so equality there reflects back to the whole source row. -/
theorem Represents.inaccessible {h : Ultra I U} {B : h.Model}
    (rep : h.Represents k B) (card : UncountableCardinal k) (ib : Inaccessible B) :
    Inaccessible k := by
  obtain ⟨_,S,⟨e,bij,inc⟩,image⟩ := rep
  have : IsOrdinal k := card.1
  have index (a : V) (ha : a ∈ k) : ∃ x ∈ B, e ‘ x = h.j a :=
    bij.onto ((image _).mpr ⟨a,ha,rfl⟩)
  have read (x : h.Model) (hx : x ∈ B) : ∃ a ∈ k, h.j a = e ‘ x :=
    (image _).mp (bij.into hx)
  refine ⟨card.1,card.2.1,?_,?_⟩
  · intro b hb f hf
    obtain ⟨y,hy,ey⟩ := index b hb
    let R (x z : h.Model) := e ‘ z = (h.j f) ‘ (e ‘ x)
    have inside (x : h.Model) (hx : x ∈ y) : ∃ z ∈ B, R x z := by
      have xb := ib.1.toIsTransitive.mem_trans hx hy
      obtain ⟨a,_,ea⟩ := read x xb
      have ab := (h.elementary.mem_iff a b).mpr (by
        rw [ea,← ey]
        exact (inc _ xb _ hy).mp hx)
      obtain ⟨z,hz,ez⟩ := index _ (at_argument hf ab).2
      exact ⟨z,hz,by unfold R; rw [← ea,h.j_eval,ez]⟩
    obtain ⟨g,hg,eq⟩ := bounded_choice y B R (by unfold R; definability) inside
    obtain ⟨d,hd,bound⟩ := ib.2.2.1 y hy g hg
    obtain ⟨c,hc,ec⟩ := read d hd
    refine ⟨_,hc,?_⟩
    intro a ha
    obtain ⟨x,hx,ex⟩ := index a (card.1.toIsTransitive.mem_trans ha hb)
    have xy := (inc _ hx _ hy).mpr (by rw [ex,ey]; exact (h.elementary.mem_iff _ _).mp ha)
    have v := (inc _ (at_argument hg xy).2 _ hd).mp (bound x xy)
    have E : e ‘ (g ‘ x) = (h.j f) ‘ (e ‘ x) := eq x xy
    rw [E,ex,h.j_eval,← ec] at v
    exact (h.elementary.mem_iff _ _).mpr v
  · intro b hb
    apply (ordinal_comparison (k := k) (℘ b)).resolve_left
    rintro ⟨f,hf,inj⟩
    obtain ⟨d,hd,ed⟩ := index b hb
    let P (x y : h.Model) := e ‘ y ∈ (h.j f) ‘ (e ‘ x)
    obtain ⟨x,hx,y,hy,ne,same⟩ := repeat_row ib hd P (by unfold P; definability)
    obtain ⟨a,ha,ea⟩ := read x hx
    obtain ⟨c,hc,ec⟩ := read y hy
    have eq : f ‘ a = f ‘ c := by
      apply mem_ext_iff.mpr
      intro i
      by_cases hi : i ∈ b
      · obtain ⟨z,hz,ez⟩ := index i (card.1.toIsTransitive.mem_trans hi hb)
        have zd := (inc _ hz _ hd).mpr (by rw [ez,ed]; exact (h.elementary.mem_iff _ _).mp hi)
        have p := same z zd
        unfold P at p
        rw [ez,← ea,← ec,h.j_eval,h.j_eval,← h.elementary.mem_iff,← h.elementary.mem_iff] at p
        exact p
      · exact ⟨fun m => (hi ((mem_power_iff.mp (at_argument hf ha).2) _ m)).elim,
               fun m => (hi ((mem_power_iff.mp (at_argument hf hc).2) _ m)).elim⟩
    have ac := inj_eval hf inj ha hc eq
    exact ne (inj_eval bij.1 bij.2.1 hx hy (ea.symm.trans ((congrArg h.j ac).trans ec)))

end Ultra

/-- All three source cardinals meet the same internal definition of
inaccessibility used by the lower-bound scheme. -/
theorem Witness.inaccessible (W : Witness k l n U) :
    Inaccessible k ∧ Inaccessible l ∧ Inaccessible n := by
  have ik := W.first_inaccessible
  have il := W.first_image.inaccessible W.middle (W.ultra.transfer ik)
  exact ⟨ik,il,W.middle_image.inaccessible W.last (W.ultra.transfer il)⟩

end Cardinals.Triples.Huge
end
