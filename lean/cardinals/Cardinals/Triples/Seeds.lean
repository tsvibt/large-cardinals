module

public import Cardinals.Triples.Compression
public import Cardinals.Triples.Standard

/-! Consequences of the arithmetic sentence F for the paired-column geometry.
The table is coded in the given model. The requested height, length and
numerical support in these statements are ordinary Lean natural numbers. -/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples
open Code

/-- The initial segment of standard marks in any model of IΣ₁ + F
supports all fixed finite requests for the two-copy construction.
No external finiteness of the decoded table is assumed. -/
theorem seed_in_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (f : M↓[ℒₒᵣ] ⊧ F) (h l n : ℕ) (pos : 0 < h) :
    ∃ g e s m : M, ∃ a : Data false g e s m (↑(h+1+(l+3+n)*(2*h+4))),
      ∃ B S p U V, a.1.table.Available h h B S ∧ a.1.table.Pair h l S p U V ∧
        a.1.table.Present h B (U 0) n := by
  let k := h+1+(l+3+n)*(2*h+4)
  obtain ⟨_,g,_,e,_,s,_,m,_,a⟩ := (sentence_iff false).mp f (k : M)
  let i (j : Fin k) : Idx (k : M) := ⟨(j.val : M), Nat.cast_lt.mpr j.isLt⟩
  have spec : a.1.table.IsF (a.2.1.read ∘ i) :=
    thin a.spec i (fun a b hij => show (a.val : M) < (b.val : M) from Nat.cast_lt.mpr hij)
  obtain ⟨B,S,p,U,V,_,base,pair,support⟩ := spec.paired_supported (l := l) (n := n) pos le_rfl
  exact ⟨g,e,s,m,a,B,S,p,U,V,base,pair,support⟩

/-- The standard conclusion supplies a genuinely finite carrier. -/
theorem finite_seed (f : ℕ↓[ℒₒᵣ] ⊧ F) (h l n : ℕ) (pos : 0 < h) :
    ∃ k, ∃ T : Table (Fin k) 3,
      ∃ B S p U V, T.Available h h B S ∧ T.Pair h l S p U V ∧ T.Present h B (U 0) n := by
  obtain ⟨k,T,_,hf⟩ := F_iff.mp f (h+1+(l+3+n)*(2*h+4))
  obtain ⟨B,S,p,U,V,_,base,pair,support⟩ := hf.paired_supported (l := l) (n := n) pos le_rfl
  exact ⟨k,T,B,S,p,U,V,base,pair,support⟩

end Cardinals.Triples
