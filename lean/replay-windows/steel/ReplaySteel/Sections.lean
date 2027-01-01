module
public import ReplaySteel.Boards
public import ReplaySteel.Numerals

@[expose] public section
/-! Numerical sections for an internal pairing graph and a table of tuple codes. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
open Numerals
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {M : ℕ} {n j G P u Y : V}

def addr (P a b : V) : V := app P (opair a b)

@[defn] theorem dtAddr {P a b : (Fin M → V) → V} (h : DT P) (ha : DT a) (hb : DT b) :
    DT fun c => addr (P c) (a c) (b c) := by unfold addr; prove_def

structure Addresses (P : V) : Prop where
  num : ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) → addr P a b ∈ (omega : V)
  grows : ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) → b ⊆ addr P a b
  left : ∀ a b c d, a ∈ (omega : V) → b ∈ (omega : V) → c ∈ (omega : V) →
    d ∈ (omega : V) → addr P a b = addr P c d → a = c

def prefixNumber (u j : V) := key (succ j) (word (succ j) u)

@[defn] theorem dtPrefixNumber {u j : (Fin M → V) → V} (hu : DT u) (hj : DT j) :
    DT fun c => prefixNumber (u c) (j c) := by unfold prefixNumber; prove_def

def SectionCode (P n G u p : V) : Prop :=
  ∀ j, j ∈ n → ∀ Y, Y ∈ (omega : V) →
    (Bit p (addr P j Y) ↔ Bit G (addr P (prefixNumber u j) (addr P j Y)))

/-- The suffix ranges over all of omega, even outside the tuple table. -/
theorem section_exists (pair : Addresses P) (hn : n ∈ (omega : V)) (hg : G ∈ (omega : V))
    (u : V) : ∃ p, p ∈ (omega : V) ∧ SectionCode P n G u p := by
  let D := fun i : V => ∃ j, j ∈ n ∧ ∃ Y, Y ∈ (omega : V) ∧ addr P j Y = i ∧
    Bit G (addr P (prefixNumber u j) i)
  obtain ⟨p,hp,h⟩ := encode hg (sep G D)
    (mem_power.2 fun i hi => by rw [mem_sep (by unfold D; prove_def)] at hi; exact hi.1)
  refine ⟨p,hp,?_⟩
  intro j hj Y hy
  have oj := mem_omega_subset hn _ hj
  have oi := pair.num _ _ oj hy
  have ok : prefixNumber u j ∈ (omega : V) :=
    (key_spec (succ_mem_omega oj) (word_mem _ _)).1
  rw [h _ oi,mem_sep (by unfold D; prove_def)]
  constructor
  · rintro ⟨_,l,hl,z,hz,e,b⟩
    rwa [pair.left _ _ _ _ (mem_omega_subset hn _ hl) hz oj hy e] at b
  intro b
  have lt := bit_lt (pair.num _ _ ok oi) _ hg b
  have small := pair.grows _ _ ok oi
  have bound := (isOrd_of_mem_omega oi).mem_or_subset (isOrd_of_mem_omega hg)
  exact ⟨bound.resolve_right (fun sub => mem_irrefl _ (small _ (sub _ lt))),j,hj,Y,hy,rfl,b⟩

/-- T assigns the packed numerical suffix to each (j,tuple) in its domain. -/
def numericBoard (P T n G : V) : V :=
  sep (prod (dom T) (power n)) fun z =>
    Bit G (addr P (key (succ (pfst (pfst z))) (psnd z))
      (addr P (pfst (pfst z)) (app T (pfst z))))

theorem prefix_cut (hn : n ∈ (omega : V)) (hj : j ∈ n) (u : V) :
    cut (word n u) (succ j) = word (succ j) u := by
  apply SetModel.ext
  intro i
  rw [cut,mem_sep,word,mem_sep,word,mem_sep]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  rcases mem_succ.1 h.1 with lt|rfl
  · exact (isOrd_of_mem_omega hn).trans lt hj
  exact hj

theorem board_section {T t p : V} (hn : n ∈ (omega : V)) (hj : j ∈ n)
    (ht : opair j t ∈ dom T) (hy : app T (opair j t) ∈ (omega : V))
    (hs : SectionCode P n G u p) :
    opair j t ∈ app (board n (numericBoard P T n G)) (word n u) ↔
      Bit p (addr P j (app T (opair j t))) := by
  have hw : cut (word n u) (succ j) ∈ power n := by
    rw [prefix_cut hn hj]
    apply mem_power.2
    intro i hi
    rw [word,mem_sep] at hi
    rcases mem_succ.1 hi.1 with lt|rfl
    · exact (isOrd_of_mem_omega hn).trans lt hj
    exact hj
  rw [board_entry (word_mem _ _),numericBoard,mem_sep,opair_mem_prod,
    and_iff_right (And.intro ht hw),pfst_opair,psnd_opair,pfst_opair,prefix_cut hn hj]
  exact (hs j hj _ hy).symm

/-- A numerical policy has low bit one for A. The existential case
is therefore inequality of the policy bit and the column parity. -/
theorem numerical_tail (n d F k a l B t S R s P m i p q : V)
    (hn : n ∈ (omega : V)) (side : Bit q ∅ ↔ s = ∅) :
    WinsTail n d F (ctx (succ k) a l B t S R) (job s P m (succ i) p) ↔
    (¬ (Bit q ∅ ↔ Bit m ∅) ∧ ∃ x, x ∈ (omega : V) ∧
      Continue n d F k a l B t S R s P m i p (word n x)) ∨
    ((Bit q ∅ ↔ Bit m ∅) ∧ ∀ x, x ∈ (omega : V) →
      Continue n d F k a l B t S R s P m i p (word n x)) := by
  classical
  have e : (Bit q ∅ ↔ Bit m ∅) ↔ ¬ (m ∈ (evs : V) ↔ s = ∅) := by
    rw [side,bit_zero]
    tauto
  rw [tail_step,e,not_not]
  apply or_congr <;> apply and_congr_right <;> intro _
  · constructor
    · rintro ⟨w,hw,c⟩
      obtain ⟨x,hx,rfl⟩ := onto hn hw
      exact ⟨x,hx,c⟩
    exact fun ⟨x,_,c⟩ => ⟨_,word_mem _ x,c⟩
  constructor
  · exact fun h x _ => h _ (word_mem _ x)
  intro h w hw
  obtain ⟨x,hx,rfl⟩ := onto hn hw
  exact h x hx

end
end ReplaySteel.Internal.Finite
