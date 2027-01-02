module

public import Cardinals.GreedyWords.Number

/-! Reduce the needed vocabulary to a single predicate on finite sequences.
Padding lengths serve as tags, so no tag letters need to be fixed. -/

@[expose] public section

namespace Cardinals.GreedyWords
universe u
variable {α : Type u} {m d : ℕ}

namespace Coding
open Classical

variable (R : α → α → α → Prop) (U : Finset (Word α d → Prop))

noncomputable def pack (K : Word α d → Prop) (w : Word α d) (pad : α) : List α :=
  List.ofFn (ofLex w) ++ List.replicate (4 + U.toList.idxOf K) pad

def code (l : List α) : Prop :=
  (∃ x y z, l = [x,y,z] ∧ R x y z) ∨
    ∃ K ∈ U, ∃ w pad, l = pack U K w pad ∧ K w

theorem long (K : Word α d → Prop) (w : Word α d) (pad : α) :
    4 ≤ (pack U K w pad).length := by
  simp only [pack, List.length_append, List.length_ofFn, List.length_replicate]
  omega

theorem triple (x y z : α) : code R U [x,y,z] ↔ R x y z := by
  constructor
  · rintro (h | ⟨K, _, w, a, e, _⟩)
    · simpa using h
    · have := long U K w a
      rw [← e] at this
      contradiction
  · exact fun h => .inl ⟨x,y,z,rfl,h⟩

theorem word {K : Word α d → Prop} (h : K ∈ U) (w : Word α d) (a : α) :
    code R U (pack U K w a) ↔ K w := by
  refine ⟨?_, fun hw => .inr ⟨K,h,w,a,rfl,hw⟩⟩
  rintro (⟨x,y,z,e,_⟩ | ⟨J,_,v,b,e,hv⟩)
  · have := long U K w a
    rw [e] at this
    contradiction
  have len := congrArg List.length e
  simp only [pack, List.length_append, List.length_ofFn, List.length_replicate] at len
  have eq : K = J := (List.idxOf_inj (Finset.mem_toList.mpr h)).mp (by omega)
  have same : w = v := ofLex.injective (List.ofFn_injective
    (List.append_inj_left e (by simp)))
  rwa [eq, same]

end Coding

variable [LinearOrder α] {B : Layout α m}

/-- Only order and a single unary predicate on lists. The latter need only be
preserved and reflected on lists of letters at most q. -/
def SequenceEmbeddings (B : Layout α m) : Prop :=
  ∀ (c : Fin m) (H : List α → Prop) (l : α), B.color l = c →
    ∃ p, B.color p = c ∧ l < p ∧
    ∀ q, B.color q = c → p < q →
    ∃ f : α → α, Increasing q f ∧ B.color (f q) ≤ c ∧ (∀ x < p, f x = x) ∧ q < f p ∧
      ∀ s : List α, (∀ x ∈ s, x ≤ q) → (H s ↔ H (s.map f))

theorem SequenceEmbeddings.expand (h : SequenceEmbeddings B) : Embeddings B := by
  classical
  intro c d R U l hl
  obtain ⟨p, cp, lp, all⟩ := h c (Coding.code R U) l hl
  refine ⟨p, cp, lp, ?_⟩
  intro q cq pq
  obtain ⟨f, inc, below, fix, past, pres⟩ := all q cq pq
  refine ⟨f, inc, below, fix, past, ?_, ?_⟩
  · intro x hx y hy z hz
    rw [← Coding.triple R U, ← Coding.triple R U]
    exact pres [x,y,z] (by simp [hx,hy,hz])
  · intro K hk w hw
    rw [← Coding.word R U hk w q, ← Coding.word R U hk _ (f q)]
    have low : ∀ x ∈ Coding.pack U K w q, x ≤ q := by
      intro x hx
      rcases List.mem_append.mp hx with h' | h'
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h'
        exact hw i
      · exact le_of_eq (List.mem_replicate.mp h').2
    simpa only [Coding.pack, List.map_append, List.map_ofFn, List.map_replicate,
      renameWord, ofLex_toLex] using pres _ low

end Cardinals.GreedyWords
