module

public import Cardinals.Triples.ConstructClass
public import Cardinals.Triples.TwinsTower

/-! Clubs and ordinals in a transitive class containing all ordinals. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

/-- No closure under arbitrary subsets of old sets is assumed. -/
structure InnerClub {V : Type} [SetStructure V] (C : V → Prop) : Prop where
  down : ∀ {x y : V}, C x → y ∈ x → C y
  ord : ∀ x : V, IsOrdinal x → C x

namespace InnerClub

variable {V : Type} [SetStructure V] {C : V → Prop} (c : InnerClub C)

variable {x y z : World C}
include c

theorem mem_val {u : V} : u ∈ x.val ↔ ∃ t ∈ x, t.val = u := by
  constructor
  · exact fun hu => ⟨⟨u,c.down x.property hu⟩,hu,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact ht

theorem subset_val (sub : x ⊆ y) : x.val ⊆ y.val := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := c.mem_val.mp hu
  exact sub t ht

theorem ordinal_iff (x : World C) : IsOrdinal x.val ↔ IsOrdinal x := by
  rw [isOrdinal_iff,isOrdinal_iff,isTransitive_def,isTransitive_def]
  constructor
  · rintro ⟨tr,o⟩
    refine ⟨fun a ha b hb => tr _ ha _ hb,?_⟩
    intro a ha b hb
    exact (o _ ha _ hb).imp_right (Or.imp_left Subtype.ext)
  rintro ⟨tr,o⟩
  constructor
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := c.mem_val.mp ha
    exact c.subset_val (tr _ hs)
  intro a ha b hb
  obtain ⟨s,hs,rfl⟩ := c.mem_val.mp ha
  obtain ⟨t,ht,rfl⟩ := c.mem_val.mp hb
  exact (o _ hs _ ht).imp_right (Or.imp_left (congrArg Subtype.val))

theorem cofinal_iff (x y : World C) : Cofinal x.val y.val ↔ Cofinal x y := by
  constructor
  · intro co a ha
    obtain ⟨b,hb,ab,by'⟩ := co a.val ha
    exact ⟨⟨b,c.down x.property hb⟩,hb,ab,by'⟩
  intro co u hu
  obtain ⟨a,ha,rfl⟩ := c.mem_val.mp hu
  obtain ⟨b,hb,ab,by'⟩ := co a ha
  exact ⟨b.val,hb,ab,by'⟩

theorem club_iff (x y : World C) : Club x.val y.val ↔ Club x y := by
  constructor
  · rintro ⟨sub,co,cl⟩
    refine ⟨fun a ha => sub a.val ha,(c.cofinal_iff _ _).mp co,?_⟩
    intro d hd ne h
    obtain ⟨a,ha⟩ := ne.nonempty
    exact cl d.val hd ⟨a.val,ha⟩ ((c.cofinal_iff _ _).mpr h)
  rintro ⟨sub,co,cl⟩
  refine ⟨c.subset_val sub,(c.cofinal_iff _ _).mpr co,?_⟩
  intro d hd ne h
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hd
  obtain ⟨a,ha⟩ := ne.nonempty
  exact cl z hz ⟨⟨a,c.down z.property ha⟩,ha⟩ ((c.cofinal_iff _ _).mp h)

end InnerClub
end Cardinals.Triples.Construct
end
