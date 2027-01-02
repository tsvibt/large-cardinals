module

public import Cardinals.FourthMark.Reduction

/-! The local separation from singular.md §1. No comparison of the global principles. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark

theorem rich_all {k n : ℕ} (C : Col k n) (le : k ≤ 2^n) :
    Rich (Set.univ : Family k n) := by
  intro R card
  let A := R.image (fun x => (x,C))
  have size : A.card = 2^n :=
    (Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans card
  obtain ⟨K,sub,hK⟩ := Finset.exists_subset_card_eq (le.trans size.ge)
  let e : Fin (Fintype.card (Col k n) ^ k) ≃ (↥K → Col k n) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_coe K,hK])
  refine ⟨fun i => ⟨K,hK,e i⟩, fun _ => Set.mem_univ _, ?_, ?_⟩
  · intro _ p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hp)
    exact hx
  · intro i j ne
    by_contra bad
    apply ne
    apply e.injective
    funext x
    by_contra diff
    exact bad ⟨x,x.property,x.property,diff⟩

namespace Example

def full : Col 4 5 := ⟨{1,2,3,4,5}, by unfold columns through; decide⟩
def zeroA : Strategy false 5 := ⟨fun _ _ => false,fun _ _ _ _ => rfl⟩

def freeBits (u : Fin 2 → Bool) (i : Fin 5) : Bool :=
  if h : i.val < 2 then u ⟨i.val,h⟩ else false

def start (u : Fin 2 → Bool) : Start 4 5 := (zeroA.row (freeBits u),full)

theorem distinct : Function.Injective start := by
  intro u v eq
  have e := zeroA.injective (show zeroA.row (freeBits u) = zeroA.row (freeBits v) from
    congrArg Prod.fst eq)
  funext i
  simpa [freeBits,i.isLt] using congrFun e (⟨i.val,by omega⟩ : Fin 5)

def loops : Diagram 4 5 :=
  ⟨Finset.univ.image start, by
    rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fun]
    simp, fun _ => full⟩

theorem info {p : Start 4 5} (hp : p ∈ loops.dom) :
    p.1 ∈ zeroA.rows ∧ p.2 = full := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨Finset.mem_image.mpr ⟨freeBits u,Finset.mem_univ _,rfl⟩, rfl⟩

theorem advances (p : ↥loops.dom) : Advance 4 5 p.val (loops.val p) := by
  have e := (info p.property).2
  exact ⟨.inl (by rw [e]; rfl),show 4 < (through full.val 5).card by decide⟩

theorem fourth : Pass 4 Set.univ loops 4 5 := by
  constructor
  · intro p
    exact ⟨⟨p.val,⟨loops,Set.mem_univ _,p.property⟩,fun _ _ _ => rfl,by
      rw [(info p.property).2]; rfl⟩,.inr (advances p)⟩
  intro p q _ _
  by_cases eq : p.val.1 = q.val.1
  · exact .inl ⟨eq,rfl⟩
  obtain ⟨j,first⟩ := first_exists eq
  have par := zeroA.parity (info p.property).1 (info q.property).1 first
  have mark : Mark 4 full.val 4 := by unfold Mark; decide
  exact .inr ⟨eq,j,4,4,first,mark,mark,par.symm,par.symm⟩

theorem third {a h : ℕ} (ka : 4 ≤ a) (ah : a < h) (hn : h ≤ 5) :
    ¬Pass 3 Set.univ loops a h := by
  obtain rfl : a = 4 := by omega
  obtain rfl : h = 5 := by omega
  intro pass
  let p : ↥loops.dom := ⟨start (fun _ => false),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let q : ↥loops.dom := ⟨start (fun _ => true),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rcases pass.2 p q (advances p) (advances q) with ⟨eq,_⟩ | ⟨_,j,u,_,first,m,_,par,_⟩
  · have absurd : false = true := congrFun (congrFun eq true) 0
    contradiction
  have odd : ∀ z ∈ full.val, (through full.val (z-1)).card + 1 = 3 → z % 2 = 1 := by
    simp only [full, Finset.mem_insert, Finset.mem_singleton]
    intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide
  have even : j % 2 = 0 := zeroA.parity (info p.property).1 (info q.property).1 first
  have one := odd u m.1 m.2
  omega

theorem local_separation :
    Rich (Set.univ : Family 4 5) ∧ Pass 4 Set.univ loops 4 5 ∧
    ∀ a h, 4 ≤ a → a < h → h ≤ 5 → ¬Pass 3 Set.univ loops a h :=
  ⟨rich_all full (by decide),fourth,fun _ _ => third⟩

end Example
end Cardinals.FourthMark
