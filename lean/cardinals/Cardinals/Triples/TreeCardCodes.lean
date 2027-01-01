module

public import Cardinals.Triples.TreeCardBasic

/-!
# Counting raw trees with a specified set of terminal labels

The address of a child need not be unique. Store the terminal values,
ordinary headers and the entire relation of child links on addresses.
Equality of the three relations determines the pointed tree by internal
descent. This keeps distinct labels with equal masks separate.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Iteration
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {μ X Y Z D S I E T x y a b s : V}

local macro "card_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- D bounds child indices, S bounds mask entries and lengths, and T
contains the exceptional labels where traversal stops. -/
structure BoundedTrees (E Y T S D : V) : Prop where
  empty : ∅ ∈ Y
  stop : ∅ ∈ T
  raw : ∀ z ∈ Y, z ∉ T → Raw E z
  header : ∀ z ∈ Y, z ∉ T → mask z ⊆ S ∧ len z ∈ S
  labels : ∀ z ∈ Y, z ∉ T → E ‘ (len z) ⊆ D
  closed : ∀ z ∈ Y, z ∉ T → ∀ i ∈ E ‘ (len z), child z i ∈ Y

namespace BoundedTrees

/-- The empty address points to the root. The remaining addresses
supply some occurrence of every child of every nonterminal value. -/
def Names (E Y T X x f : V) : Prop :=
  f ‘ ∅ = x ∧ ∀ a ∈ X, f ‘ a ∈ Y ∧ (f ‘ a ∉ T →
    ∀ i ∈ E ‘ (len (f ‘ a)), ∃ b ∈ X, f ‘ b = child (f ‘ a) i)

instance names_def (E Y T X : V) : ℒₛₑₜ-relation (Names E Y T X) := by
  unfold Names
  card_def

variable (h : BoundedTrees E Y T S D)
include h

theorem names (zero : ∅ ∈ X) (step : ∀ i ∈ D, ∀ a ∈ X, ⟨i,a⟩ₖ ∈ X)
    (hx : x ∈ Y) : ∃ f, Names E Y T X x f := by
  refine descend (fun z => z ∈ Y → ∃ f, Names E Y T X z f) (by card_def) ?_ x hx
  intro z ih hz
  let B := E ‘ (len z)
  let R (i f : V) := Names E Y T X (child z i) f
  obtain ⟨_,F,_,choose⟩ := Huge.internal_choice B R (by unfold R; card_def)
  have below (nz : z ∉ T) (i : V) (hi : i ∈ B) : Names E Y T X (child z i) (F ‘ i) :=
    choose i hi (ih _ ((h.raw z hz nz).below hi) (h.closed z hz nz i hi))
  let P (a w : V) := (a = ∅ ∧ w = z) ∨ (z ∉ T ∧
    ∃ i ∈ B, ∃ j ∈ X, a = ⟨i,j⟩ₖ ∧ w = (F ‘ i) ‘ j)
  have un : ∀ a ∈ X, ∀ v w, P a v → P a w → v = w := by
    rintro _ _ _ _ (⟨rfl,rfl⟩|⟨_,i,_,j,_,rfl,rfl⟩) b
    · rcases b with ⟨_,rfl⟩|⟨_,i,_,j,_,e,_⟩
      · rfl
      exact (pair_ne_root i j e.symm).elim
    rcases b with ⟨e,_⟩|⟨_,r,_,s,_,e,rfl⟩
    · exact (pair_ne_root i j e).elim
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    rfl
  obtain ⟨f,read,vals⟩ := partial_map X P (by unfold P; card_def) un
  have pick (nz : z ∉ T) (i : V) (hi : i ∈ B) (j : V) (hj : j ∈ X) :
      ⟨i,j⟩ₖ ∈ X ∧ f ‘ ⟨i,j⟩ₖ = (F ‘ i) ‘ j := by
    have m := step _ (h.labels _ hz nz _ hi) _ hj
    exact ⟨m,read _ m _ (.inr ⟨nz,i,hi,j,hj,rfl,rfl⟩)⟩
  refine ⟨f,read _ zero _ (.inl ⟨rfl,rfl⟩),?_⟩
  intro a ha
  rcases vals _ ha with e|⟨_,e⟩|⟨nz,i,hi,j,hj,_,e⟩
  · rw [e]
    exact ⟨h.empty,fun n => (n h.stop).elim⟩
  · rw [e]
    refine ⟨hz,fun nz i hi => ?_⟩
    obtain ⟨m,v⟩ := pick nz i hi _ zero
    exact ⟨_,m,v.trans (below nz i hi).1⟩
  rw [e]
  obtain ⟨mem,cl⟩ := (below nz i hi).2 j hj
  refine ⟨mem,fun n k hk => ?_⟩
  obtain ⟨b,hb,eq⟩ := cl n _ hk
  obtain ⟨m,v⟩ := pick nz i hi b hb
  exact ⟨_,m,v.trans eq⟩

omit h in
private theorem record (U : V) (P : V → Prop) (dP : ℒₛₑₜ-predicate P) :
    ∃ C ∈ ℘ U, ∀ p ∈ U, p ∈ C ↔ P p := by
  obtain ⟨C,c⟩ := separation_exists U P dP
  exact ⟨_,mem_power_iff.mpr (fun _ m => ((c _).mp m).1),
    fun p hp => (c p).trans (and_iff_right hp)⟩

/-- Codes are independent of the actual set of trees Y, which is still
to be bounded. The first relation can store arbitrary terminal values. -/
def space (X T S D : V) : V :=
  ℘ (X ×ˢ T) ×ˢ (℘ (X ×ˢ (℘ S ×ˢ S)) ×ˢ ℘ (X ×ˢ (D ×ˢ X)))

def Picture (X T S D f p : V) : Prop :=
  ∃ L H G, p = ⟨L,⟨H,G⟩ₖ⟩ₖ ∧
    (∀ a ∈ X, ∀ t ∈ T, ⟨a,t⟩ₖ ∈ L ↔ f ‘ a = t) ∧
    (∀ a ∈ X, ∀ B ∈ ℘ S, ∀ r ∈ S,
      ⟨a,⟨B,r⟩ₖ⟩ₖ ∈ H ↔ mask (f ‘ a) = B ∧ len (f ‘ a) = r) ∧
    (∀ a ∈ X, ∀ i ∈ D, ∀ b ∈ X,
      ⟨a,⟨i,b⟩ₖ⟩ₖ ∈ G ↔ f ‘ b = child (f ‘ a) i)

instance picture_def (X T S D : V) : ℒₛₑₜ-relation (Picture X T S D) := by
  unfold Picture
  card_def

omit h in
theorem picture (X T S D f : V) : ∃ p ∈ space X T S D, Picture X T S D f p := by
  open kpair in
    obtain ⟨L,l,Lh⟩ := record (X ×ˢ T) (fun p => f ‘ (π₁ p) = π₂ p) (by card_def)
  open kpair in
    obtain ⟨H,hH,Hh⟩ := record (X ×ˢ (℘ S ×ˢ S))
      (fun p => mask (f ‘ (π₁ p)) = π₁ (π₂ p) ∧ len (f ‘ (π₁ p)) = π₂ (π₂ p)) (by card_def)
  open kpair in
    obtain ⟨G,g,Gh⟩ := record (X ×ˢ (D ×ˢ X))
      (fun p => f ‘ (π₂ (π₂ p)) = child (f ‘ (π₁ p)) (π₁ (π₂ p))) (by card_def)
  refine ⟨_,kpair_mem_iff.mpr ⟨l,kpair_mem_iff.mpr ⟨hH,g⟩⟩,L,H,G,rfl,?_,?_,?_⟩
  · intro a ha t ht
    simpa using Lh _ (kpair_mem_iff.mpr ⟨ha,ht⟩)
  · intro a ha B hB r hr
    simpa using Hh _ (kpair_mem_iff.mpr ⟨ha,kpair_mem_iff.mpr ⟨hB,hr⟩⟩)
  intro a ha i hi b hb
  simpa using Gh _ (kpair_mem_iff.mpr ⟨ha,kpair_mem_iff.mpr ⟨hi,hb⟩⟩)

/-- A terminal label is compared directly. At all other values, compare
the headers and follow the links for every legal argument. -/
theorem recover {f g p : V} (zero : ∅ ∈ X)
    (u : Names E Y T X x f) (v : Names E Y T X y g)
    (fp : Picture X T S D f p) (gp : Picture X T S D g p) : x = y := by
  obtain ⟨L,H,G,rfl,fl,fh,fg⟩ := fp
  obtain ⟨L',H',G',e,gl,gh,gg⟩ := gp
  obtain ⟨rfl,e2⟩ := kpair_iff.mp e
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp e2
  have all : ∀ z : V, ∀ a ∈ X, f ‘ a = z → z = g ‘ a := by
    refine descend _ (by card_def) ?_
    intro z ih a ha eq
    subst z
    by_cases t : f ‘ a ∈ T
    · exact ((gl a ha _ t).mp ((fl a ha _ t).mpr rfl)).symm
    have n : g ‘ a ∉ T := fun q => t (((fl a ha _ q).mp ((gl a ha _ q).mpr rfl)).symm ▸ q)
    have m := (u.2 a ha).1
    have r := h.raw _ m t
    obtain ⟨sub,l⟩ := h.header _ m t
    have B := mem_power_iff.mpr sub
    obtain ⟨ms,ls⟩ := (gh a ha _ B _ l).mp ((fh a ha _ B _ l).mpr ⟨rfl,rfl⟩)
    apply r.ext (h.raw _ (v.2 a ha).1 n) ms.symm ls.symm
    intro i hi
    have d := h.labels _ m t i hi
    obtain ⟨b,hb,bf⟩ := (u.2 a ha).2 t i hi
    have bg := (gg a ha i d b hb).mp ((fg a ha i d b hb).mpr bf)
    exact (ih _ (r.below hi) b hb bf).trans bg
  exact (all x ∅ zero u.1).trans v.1

theorem short (m : Inaccessible μ) (t : Short μ T) (s : Short μ S) (d : Short μ D) :
    Short μ Y := by
  obtain ⟨X,k,z,step⟩ := d.words m
  have size : Short μ (space X T S D) :=
    ((k.prod t m).power m).prod
      (((k.prod ((s.power m).prod s m) m).power m).prod
        ((k.prod (d.prod k m) m).power m) m) m
  let R (x p : V) := ∃ f, Names E Y T X x f ∧ Picture X T S D f p
  apply size.mono
  apply card_of_codes R (by unfold R; card_def)
  · intro x hx
    obtain ⟨f,u⟩ := h.names z step hx
    obtain ⟨p,hp,fp⟩ := picture X T S D f
    exact ⟨p,hp,f,u,fp⟩
  rintro x _ y _ p ⟨f,u,fp⟩ ⟨g,v,gp⟩
  exact h.recover z u v fp gp

end BoundedTrees

theorem short_alphabet (m : Inaccessible μ) (hs : s ∈ μ)
    (earlier : ∀ r ∈ s, Short μ (E ‘ r)) :
    ∃ D, Short μ D ∧ ∀ r ∈ s, E ‘ r ⊆ D := by
  obtain ⟨B,hB⟩ := replacement_exists s (fun r => E ‘ r) (by card_def)
  let D := ⋃ˢ B
  have mem (i : V) : i ∈ D ↔ ∃ r ∈ s, i ∈ E ‘ r := by
    simp [D,mem_sUnion_iff,hB]
  refine ⟨D,?_,fun r hr i hi => (mem i).mpr ⟨_,hr,hi⟩⟩
  apply Short.cover m hs (fun r i => i ∈ E ‘ r) (by card_def) (fun _ => (mem _).mp)
  exact fun r hr => ⟨_,earlier r hr,fun _ _ h => h⟩

/-- Strict cardinal estimate at every earlier width. Only the raw tree
and header conditions of a forest are used. -/
theorem Forest.short_of_lt {A : V → V → Prop} (f : Forest I E A)
    (m : Inaccessible μ) (si : s ∈ I) (hs : s ∈ μ) : Short μ (E ‘ s) := by
  refine Huge.set_induction (fun u => u ∈ I → u ∈ μ → Short μ (E ‘ u))
    (by card_def) ?_ s si hs
  intro u ih ui hu
  obtain ⟨D,small,sub⟩ := short_alphabet (E := E) m hu
    (fun r hr => ih r hr (f.earlier ui hr) (m.1.transitive _ hu _ hr))
  have ne {z : V} (q : z ∉ ({∅} : V)) : z ≠ ∅ := fun e => q (mem_singleton_iff.mpr e)
  have h : BoundedTrees E (E ‘ u) {∅} u D := by
    refine ⟨f.empty ui,by simp,fun _ hz q => f.raw ui hz (ne q),?_,?_,?_⟩
    · exact fun _ hz q => ⟨(f.law ui hz (ne q)).1.2.1,f.len_mem ui hz (ne q)⟩
    · exact fun _ hz q => sub _ (f.len_mem ui hz (ne q))
    exact fun _ hz q _ hi => f.child_mem ui hz (ne q) hi
  exact h.short m (Short.singleton m _) (Short.ordinal hu) small

end Cardinals.Triples.Trees
end
