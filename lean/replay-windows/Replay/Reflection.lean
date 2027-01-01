module
public import Replay.Fragments
public import Replay.ArTranslation
public import Replay.BinaryAxioms
public import Replay.Derivation

@[expose] public section

/-! External reflection for a concrete deductive system. The theorems
quantify over ordinary Lean derivations, with no internal proof predicate.
In particular they do not yet give a derivation inside PA. -/
set_option autoImplicit false
namespace Replay
open Product Product.Family Logic

/-- The schemata are open in their number and set parameters. The
parameter f has one distinguished number for comprehension and induction,
and two distinguished sets for determinacy. -/
inductive Scheme
  | arithmetic | order | binary
  | comprehension (f : Two)
  | induction (f : Two)
  | determinacy (f : Two)

def Scheme.sentence : Scheme → Two
  | .arithmetic => .robinson
  | .order => .order
  | .binary => .binary
  | .comprehension f => f.comp
  | .induction f => f.induct
  | .determinacy f => f.det

def Scheme.cost : Scheme → ℕ
  | .arithmetic | .order | .binary => 0
  | .comprehension f | .induction f | .determinacy f => f.depth

/-- Full two-sorted theory in the relational presentation of this package. -/
def Theory (p : Two) : Prop := ∃ s : Scheme, s.sentence = p

def TheoryAt (d : ℕ) (p : Two) : Prop := ∃ s : Scheme, s.cost ≤ d ∧ s.sentence = p

theorem TheoryAt.mono {d e : ℕ} {p : Two} (hp : TheoryAt d p) (hle : d ≤ e) :
    TheoryAt e p := by
  obtain ⟨s,hs,hp⟩ := hp
  exact ⟨s,le_trans hs hle,hp⟩

theorem theory_support (l : List Two) (hl : ∀ p ∈ l, Theory p) :
    ∃ d, ∀ p ∈ l, TheoryAt d p := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨s,hs⟩ := hl p List.mem_cons_self
    obtain ⟨d,hd⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨max s.cost d,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨s,le_max_left _ _,hs⟩
    · exact (hd q h).mono (le_max_right _ _)

theorem proof_depth {p : Two} (hp : Two.Provable Theory p) :
    ∃ d, Two.Provable (TheoryAt d) p := by
  obtain ⟨l,hl,h⟩ := hp.finite
  obtain ⟨d,hd⟩ := theory_support l hl
  exact ⟨d,h.mono hd⟩

theorem theory_on_cut {d : ℕ} {G : Family d} {I : G.Tick → Prop}
    (h : Arithmetic G) (hc : G.Cut I) (hi : ∀ f : Two, f.depth ≤ d → Instances h hc f) :
    ∀ p, TheoryAt d p → ∀ ns ss, p.eval h hc ns ss := by
  rintro _ ⟨s,hs,rfl⟩ ns ss
  cases s with
  | arithmetic => exact Two.robinson_eval h hc ns ss
  | order => exact Two.order_eval h hc ns ss
  | binary => exact Two.binary_eval h hc ns ss
  | comprehension f => exact (hi f hs ns ss).1
  | induction f => exact (hi f hs ns ss).2.1
  | determinacy f => exact (hi f hs ns ss).2.2

theorem fixed_model {d : ℕ} (hq : Qd d) :
    ∃ (G : Family d) (I : G.Tick → Prop) (h : Arithmetic G) (hc : G.Cut I),
      HasBounded G ∧ TapeClosed G ∧ ∀ p, TheoryAt d p → ∀ ns ss, p.eval h hc ns ss := by
  obtain ⟨G,I,h,hc,_,hb,ht,hi⟩ := fixed_fragments hq
  exact ⟨G,I,h,hc,hb,ht,theory_on_cut h hc hi⟩

/-- Every finite proof of contradiction would be refuted on its own cut. -/
theorem replay_consistent (hr : RW) : Two.Consistent Theory := by
  apply Two.consistent_of_finite_cuts
  intro l hl
  obtain ⟨d,hd⟩ := theory_support l hl
  obtain ⟨G,I,h,hc,_,_,hm⟩ := fixed_model (diagonal_Q.mp (replay_equiv.mp hr) d)
  exact ⟨d,G,I,h,hc,fun f hf => hm f (hd f hf)⟩

/-- Standard truth of each arithmetic conclusion with bounded matrix
provable at the indicated depth. The numerical witness may depend on
the input. The derivation need not be bounded in length. -/
theorem fixed_reflection {d : ℕ} (hq : Qd d) (φ : ArForm)
    (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    ∀ a : ℕ, ∃ b : ℕ, φ.sat natOps [b,a] := by
  obtain ⟨G,I,h,hc,hb,_,hm⟩ := fixed_model hq
  have hs := (φ.piTwo_eval h hc).mp (hp.sound h hc hm [] [])
  intro a
  by_contra he
  obtain ⟨x,hx⟩ := standard_failure h hc hb φ a (not_exists.mp he)
  obtain ⟨b,hb⟩ := hs x
  exact hx b hb

/-- One depth works for each proof. It is fixed before the input a,
and before any winning horizons or strategies are supplied. -/
theorem depth_reflection (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, RWd d → ∀ a : ℕ, ∃ b : ℕ, φ.sat natOps [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fun hr => fixed_reflection ((fixed_equiv d).mp hr) φ hd⟩

theorem replay_reflection (hr : RW) (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∀ a : ℕ, ∃ b : ℕ, φ.sat natOps [b,a] := by
  obtain ⟨d,hd⟩ := depth_reflection φ hp
  exact hd (diagonal_RW.mp hr d)

end Replay
