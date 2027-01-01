module

public import Cardinals.Triples.InternalGeneration
public import Cardinals.Triples.Pack
public import Cardinals.Triples.Extraction

/-! Relabel an internal finite carrier by an initial segment of the
interpreted naturals, retaining definability of both graphs. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace Cardinals.Triples.Internal
open Omega

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
local notation "N" => translation.Model V
abbrev Member (G : V) := {x : V // x ∈ G}
variable {G m f : V} {k n : translation.Model V}

theorem lookup {i : V} (b : Huge.Bij f k.val G) (hi : i ∈ (k.val : V)) :
    ⟨i,f ‘ i⟩ₖ ∈ f := by
  obtain ⟨y,_,h⟩ := exists_of_mem_function b.1 _ hi
  rw [Huge.value_eq b.1 h]
  exact h

def atIndex (b : Huge.Bij f k.val G) (i : Code.Idx k) : Member G :=
  ⟨f ‘ i.val.val,(mem_of_mem_functions b.1 (lookup b i.property)).2⟩

theorem bijective (b : Huge.Bij f k.val G) : Function.Bijective (atIndex b) := by
  constructor
  · intro i j eq
    have same : f ‘ i.val.val = f ‘ j.val.val := congrArg Subtype.val eq
    exact Subtype.ext (DirectTranslation.Model.val_inj_iff.mp
      (b.2.1 _ _ _ (lookup b i.property) (same.symm ▸ lookup b j.property)))
  · intro x
    have h : x.val ∈ range f := by rw [b.2.2]; exact x.property
    obtain ⟨i,hix⟩ := mem_range_iff.mp h
    have hi := (mem_of_mem_functions b.1 hix).1
    refine ⟨⟨num i (IsTransitive.ω.transitive _ (nat k) _ hi),hi⟩,Subtype.ext ?_⟩
    exact Huge.value_eq b.1 hix

def enumeration (b : Huge.Bij f k.val G) : Code.Idx k ≃ Member G :=
  Equiv.ofBijective (atIndex b) (bijective b)

theorem enum_iff (b : Huge.Bij f k.val G) (z : N) (x : Member G) :
    (z.val ∈ (k.val : V) ∧ f ‘ z.val = x.val) ↔ z = ((enumeration b).symm x).val := by
  constructor
  · rintro ⟨hz,e⟩
    have eq : enumeration b ⟨z,hz⟩ = x := Subtype.ext e
    rw [← eq,Equiv.symm_apply_apply]
  · rintro rfl
    exact ⟨((enumeration b).symm x).property,
      congrArg Subtype.val ((enumeration b).apply_symm_apply x)⟩

def Consecutive (T : Table (Member G) 4) (p : Code.Idx n → Member G) : Prop :=
  ∀ i j t l : Code.Idx n, j.val = i.val+1 → t.val = j.val+1 → l.val = t.val+1 →
    ∃ x, T.four x (p i) (p j) (p t) (p l)

/-- Transport the generated table and its internally definable marking to
the arithmetic indexing required by the packing argument. -/
theorem number (small : Small G) (T : Table (Member G) 4)
    (op : ∀ i j, (T.op i j).val = mul m i.val j.val)
    (p : Code.Idx n → Member G) (mark : V → V) (df : ℒₛₑₜ-function₁ mark)
    (point : ∀ i, (p i).val = mark i.val.val) (inc : T.Marked p) (win : Consecutive T p) :
    ∃ k, Nonempty (Listed k n) := by
  obtain ⟨a,ha,f,hf⟩ := small.enumerate
  let k : N := num a ha
  have b : Huge.Bij f k.val G := hf
  let u := (enumeration b).symm
  refine ⟨k,⟨⟨T.relabel u,u ∘ p,T.relabel_marked u inc,?_,?_,?_⟩⟩⟩
  · refine ⟨fun i j z => z ∈ a ∧ f ‘ z = mul m (f ‘ i) (f ‘ j), by definability, ?_⟩
    intro i j z
    have h := enum_iff b z (T.op (enumeration b i) (enumeration b j))
    rw [op] at h
    exact h
  · refine ⟨fun i z => z ∈ a ∧ f ‘ z = mark i, by definability, ?_⟩
    intro i z
    have h := enum_iff b z (p i)
    rw [point] at h
    exact h
  · intro i j t l ij jt tl
    obtain ⟨x,h⟩ := win i j t l ij jt tl
    exact ⟨u x,by
      simp only [Function.comp_apply,Table.four,Table.three,Table.tie,T.relabel_op,T.relabel_le]
      exact h⟩

end Cardinals.Triples.Internal
end

