module
public import ReplaySteel.Addresses
public import ReplaySteel.Powers
public import Replay.RelayVariable

@[expose] public section
/-! The numerical host for feedback, on the internal natural numbers. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical

structure NatObj (V : Type) [L.Structure V] [IsZFC V] where
  val : V
  mem : val ∈ (omega : V)

variable {V : Type} [L.Structure V] [IsZFC V]

theorem NatObj.ext {x y : NatObj V} (e : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem NatObj.ord (x : NatObj V) : IsOrd x.val := isOrd_of_mem_omega x.mem

instance : LinearOrder (NatObj V) where
  le x y := x.val ⊆ y.val
  lt x y := x.val ∈ y.val
  le_refl _ _ h := h
  le_trans _ _ _ h g _ t := g _ (h _ t)
  le_antisymm _ _ h g := NatObj.ext (SetModel.ext fun _ => ⟨h _,g _⟩)
  le_total x y := (x.ord.mem_or_subset y.ord).imp_left (y.ord.1 _)
  lt_iff_le_not_ge x y := by
    rw [← x.ord.not_mem_iff y.ord,not_not]
    exact ⟨fun h => ⟨y.ord.1 _ h,h⟩,And.right⟩
  toDecidableLE := Classical.decRel _

def zero : NatObj V := ⟨∅,empty_mem_omega⟩
def next (x : NatObj V) : NatObj V := ⟨succ x.val,succ_mem_omega x.mem⟩
def digitN (x i : NatObj V) := decide (Bit x.val i.val)

theorem digit_true (x i : NatObj V) : digitN x i = true ↔ Bit x.val i.val := by
  simp [digitN]

def First (w t i : NatObj V) := i ≤ t ∧ digitN w i = true ∧ ∀ j, j < i → digitN w j = false

def decode (w t : NatObj V) : NatObj V :=
  if h : ∃ i, First w t i then h.choose else zero

theorem decode_first (w t i : NatObj V) (h : First w t i) : decode w t = i := by
  have ex : ∃ j, First w t j := ⟨i,h⟩
  rw [decode,dite_eq_left ex]
  have g := ex.choose_spec
  rcases lt_trichotomy ex.choose i with l|e|l
  · exact (Bool.false_ne_true ((h.2.2 _ l).symm.trans g.2.1)).elim
  · exact e
  exact (Bool.false_ne_true ((g.2.2 _ l).symm.trans h.2.1)).elim

def probe (V : Type) [L.Structure V] [IsZFC V] : Probe (NatObj V) where
  ops := ⟨zero,next,fun x y => ⟨_,addN_mem x.mem y.mem⟩,fun x y => ⟨_,times_mem x.mem y.mem⟩⟩
  exp x := ⟨_,pow_mem x.mem⟩
  digit := digitN
  dec := decode

def prefixKey (w k : NatObj V) : NatObj V :=
  ⟨_,(key_spec k.mem (word_mem k.val w.val)).1⟩

theorem prefix_bit (w k j : NatObj V) :
    Bit (prefixKey w k).val j.val ↔ (j < k ∧ Bit w.val j.val) ∨ j = k := by
  rw [prefixKey,(key_spec k.mem (word_mem k.val w.val)).2 _ j.mem,word,mem_sep]
  exact or_congr Iff.rfl ⟨NatObj.ext,fun e => congrArg NatObj.val e⟩

def binary (V : Type) [L.Structure V] [IsZFC V] : Binary (probe V) where
  key := prefixKey
  zero j := by
    change digitN zero j = false
    exact Bool.eq_false_iff.mpr (fun h => zero_bit j.mem ((digit_true _ _).1 h))
  single i j := by
    change digitN ⟨_,pow_mem i.mem⟩ j = true ↔ _
    rw [digit_true,single i.mem _ j.mem]
    exact ⟨NatObj.ext,fun e => congrArg NatObj.val e⟩
  range w k := by
    apply (interval k.mem (prefixKey w k).mem).2
    refine ⟨(prefix_bit w k k).2 (.inr rfl),?_⟩
    intro j hj b
    rcases (prefix_bit w k ⟨j,hj⟩).1 b with t|e
    · exact mem_succ.2 (.inl t.1)
    exact mem_succ.2 (.inr (congrArg NatObj.val e))
  low w k j lt := by
    apply Bool.eq_iff_iff.mpr
    change digitN (prefixKey w k) j = true ↔ digitN w j = true
    rw [digit_true,digit_true,prefix_bit,or_iff_left (ne_of_lt lt),and_iff_right lt]
  unique w k r lo hi h := by
    obtain ⟨b,bd⟩ := (interval k.mem r.mem).1 ⟨lo,hi⟩
    apply NatObj.ext
    apply bit_ext r.mem (prefixKey w k).mem
    intro i oi
    let j : NatObj V := ⟨i,oi⟩
    change Bit r.val j.val ↔ Bit (prefixKey w k).val j.val
    rw [prefix_bit]
    have l (lt : j < k) : Bit r.val j.val ↔ Bit w.val j.val := by
      rw [← digit_true,← digit_true]
      exact iff_of_eq (congrArg (· = true) (show digitN r j = digitN w j from h j lt))
    constructor
    · intro a
      rcases mem_succ.1 (bd _ oi a) with lt|e
      · exact .inl ⟨lt,(l lt).1 a⟩
      exact .inr (NatObj.ext e)
    rintro (⟨lt,t⟩|e)
    · exact (l lt).2 t
    rwa [e]
  write w i b := by
    let D := sep (succ i.val) fun j => (j ∈ i.val ∧ Bit w.val j) ∨ (j = i.val ∧ b = true)
    obtain ⟨x,hx,h⟩ := encode (succ_mem_omega i.mem) D
      (mem_power.2 fun _ t => by unfold D at t; rw [mem_sep] at t; exact t.1)
    refine ⟨⟨x,hx⟩,Bool.eq_iff_iff.mpr ?_,fun j lt => Bool.eq_iff_iff.mpr ?_⟩
    · change digitN ⟨x,hx⟩ i = true ↔ _
      rw [digit_true,h _ i.mem,mem_sep,and_iff_right (mem_succ.2 (.inr rfl))]
      simp [mem_irrefl]
    change digitN ⟨x,hx⟩ j = true ↔ digitN w j = true
    have ne : j.val ≠ i.val := fun e => ne_of_lt lt (NatObj.ext e)
    have lt' : j.val ∈ i.val := lt
    rw [digit_true,digit_true,h _ j.mem,mem_sep,and_iff_right (mem_succ.2 (.inl lt'))]
    simp [lt',ne]
  decode w t h := by
    change decode w t = zero
    apply dite_eq_right
    exact fun ⟨i,g⟩ => Bool.false_ne_true ((h i g.1).symm.trans g.2.1)
  first w t i le b h := decode_first w t i ⟨le,b,h⟩

theorem section_iff (n G u p : NatObj V) :
    Relay.sectionCode (binary V) n G u p ↔ SectionCode (graph V) n.val G.val u.val p.val := by
  have atIndex (j Y : NatObj V) :
      ((probe V).digit p ((probe V).pair j Y) =
        (probe V).digit G ((probe V).pair ((binary V).key u ((probe V).ops.next j))
          ((probe V).pair j Y))) ↔
      (Bit p.val (addr (graph V) j.val Y.val) ↔ Bit G.val
        (addr (graph V) (prefixNumber u.val j.val) (addr (graph V) j.val Y.val))) := by
    have hk : prefixNumber u.val j.val ∈ (omega : V) := (prefixKey u (next j)).mem
    rw [addr_eq j.mem Y.mem,addr_eq hk (pair_mem j.mem Y.mem)]
    exact Bool.eq_iff_iff.trans (iff_congr (digit_true _ _) (digit_true _ _))
  constructor
  · exact fun h j hj Y hy => (atIndex ⟨j,mem_omega_subset n.mem _ hj⟩ ⟨Y,hy⟩).1 (h _ hj _)
  exact fun h j hj Y => (atIndex j Y).2 (h _ hj _ Y.mem)

theorem section_number (n G u : NatObj V) : ∃ p, Relay.sectionCode (binary V) n G u p := by
  obtain ⟨p,hp,h⟩ := section_exists addresses n.mem G.mem u.val
  exact ⟨⟨p,hp⟩,(section_iff _ _ _ _).2 h⟩

theorem entry_iff (n G u p j : NatObj V) (T t : V) (hj : j < n)
    (ht : opair j.val t ∈ dom T) (hy : app T (opair j.val t) ∈ (omega : V))
    (hs : Relay.sectionCode (binary V) n G u p) :
    opair j.val t ∈ app (board n.val (numericBoard (graph V) T n.val G.val))
      (word n.val u.val) ↔
    (probe V).digit p ((probe V).pair j ⟨_,hy⟩) = true := by
  rw [board_section n.mem hj ht hy ((section_iff _ _ _ _).1 hs),addr_eq j.mem hy]
  exact (digit_true p ((probe V).pair j ⟨_,hy⟩)).symm

end
end ReplaySteel.Internal.Numerals
