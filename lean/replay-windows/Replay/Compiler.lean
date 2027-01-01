module
public import Replay.Atoms
public import Replay.Prenex

@[expose] public section

/-! A single causal table evaluates a prenex matrix on successively longer
prefixes. Its unbounded hits express truth in the common cut. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Upper Lower Logic
noncomputable section
variable {d n : ℕ} {G : Family d} {I : G.Tick → Prop}

abbrev Expr := Formula Logic.Relation
abbrev TestMatrix := Matrix Logic.Relation

theorem matrix_stable (h : Arithmetic G) (hc : G.Cut I) (M : TestMatrix) (xs : List Name) :
    Later (I := I) fun t i e =>
      (M.eval observe (zero _) (Tracks I xs t i e) ↔
       M.eval (meaning h hc) (silent I) (xs.map (embed I))) := by
  induction M with
  | atom a args =>
    have H := observe_stable h hc a (args.map fun j => xs.getD j root)
    simp only [Matrix.eval,track,visible_track]
    simpa only [Tracks,List.map_map,Function.comp_def] using H
  | neg f ih => exact ih.mono fun _ _ _ hh => not_congr hh
  | conj f g ih jh => exact (ih.and jh).mono fun _ _ _ hh => and_congr hh.1 hh.2

/-- A label reads its own column and earlier columns only. Parameters have
the full horizon but are truncated to that same prefix before evaluation. -/
def compileTable (d : ℕ) (M : TestMatrix) (params : List (Word n)) : Table d n := by
  classical
  exact fun j x y zs => decide (M.eval observe (zero (j.val+1))
    (List.ofFn zs ++ (x :: y :: params.map fun w => trunc w _ j.isLt)))

theorem of_tracks (zs : List (Word n)) (hz : zs.length = d) (j : Fin n) :
    (List.ofFn fun l : Fin d => trunc (zs.getD l.val (zero n)) _ j.isLt) =
      zs.map fun z => trunc z _ j.isLt := by
  apply List.ext_getElem (by simp [hz])
  intro i hi _
  have h : i < zs.length := by simpa [hz] using hi
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem compiled_bit (M : TestMatrix) (params : List (Word n)) (x y : Word n)
    (zs : List (Word n)) (hz : zs.length = d) (j : Fin n) :
    output (compileTable d M params) x y zs j = true ↔
      M.eval observe (zero (j.val+1)) ((zs ++ x :: y :: params).map fun w => trunc w _ j.isLt) := by
  classical
  simp only [output,compileTable,decide_eq_true_eq,of_tracks zs hz j,
    List.map_append,List.map_cons]

/-- Closure under table generation is a property of the countable family of
names. The matrix and its parameter names are the only inputs. -/
def HasTables (G : Family d) : Prop :=
  ∀ (M : TestMatrix) (ps : List Name), ∃ p : Name, ∀ i,
    G.tab p i = compileTable d M (ps.map fun v => G.word v i)

theorem stabilizes_iff (hc : G.Cut I) (w : Name) (q : Prop)
    (hf : Later (I := I) (fun t i _ =>
      (readBit (G.word w i) (coord t.val i) = true ↔ q))) :
    Often (embed I w) ↔ q := by
  obtain ⟨b,hb⟩ := hf
  have eq (t : Subtype I) (ht : b ≤ t) : (embed I w).val t = true ↔ q := by
    obtain ⟨i,hi,he,hd⟩ := ((inside hc t).and ((hb t ht).and (G.digit_eq w t.val))).exists
    exact (iff_of_eq (congrArg (· = true) hd.symm)).trans (he hi)
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := h b
    exact (eq t ht).mp he
  · intro h t
    exact ⟨max b t,le_max_right _ _,(eq _ (le_max_left _ _)).mpr h⟩

theorem compiled_trace (h : Arithmetic G) (hc : G.Cut I) (M : TestMatrix) (params : List Name)
    (p : Name) (hp : ∀ i, G.tab p i = compileTable d M (params.map fun v => G.word v i))
    (x y : Name) (zs : List Name) (hz : zs.length = d) :
    Often (embed I (result p x y zs)) ↔
      M.eval (meaning h hc) (silent I) ((zs ++ x :: y :: params).map (embed I)) := by
  apply stabilizes_iff hc
  apply (matrix_stable h hc M (zs ++ x :: y :: params)).mono
  intro t i e he
  rw [h.out,hp,readBit,dite_eq_left e,compiled_bit _ _ _ _ _ (by simp [hz])]
  simpa only [Tracks,piece,List.map_append,List.map_cons,List.map_map,Function.comp_def] using he

theorem compiled_matrix (h : Arithmetic G) (hc : G.Cut I) (ht : HasTables G)
    (M : TestMatrix) (params : List (Domain I)) :
    ∃ p : Name, ∀ x y : Domain I, ∀ zs : List (Domain I), zs.length = d →
      (Often (table p x y zs) ↔ M.eval (meaning h hc) (silent I) (zs ++ x :: y :: params)) := by
  obtain ⟨ps,rfl⟩ := (embed_onto I).list_map params
  obtain ⟨p,hp⟩ := ht M ps
  refine ⟨p,fun x y zs hz => ?_⟩
  obtain ⟨x,rfl⟩ := embed_onto I x
  obtain ⟨y,rfl⟩ := embed_onto I y
  obtain ⟨zs,rfl⟩ := (embed_onto I).list_map zs
  rw [actual_output h.toClosed hc]
  simpa only [List.map_append,List.map_cons] using
    compiled_trace h hc M ps p hp x y zs (by simpa using hz)

/-- The depth bound is independent of all parameters, including both public
streams. No prior comprehension for the formula is assumed. -/
theorem compile_game (h : Arithmetic G) (hc : G.Cut I) (ht : HasTables G)
    (f : Expr) (hd : f.depth ≤ d) (params : List (Domain I)) :
    ∃ p : Name, ∀ x y : Domain I,
      Game p x y ↔ f.eval (meaning h hc) (silent I) (x :: y :: params) := by
  obtain ⟨p,hp⟩ := compiled_matrix h hc ht (f.compile d) params
  refine ⟨p,fun x y => ?_⟩
  rw [Formula.correct f d hd]
  exact alt_congr (hp x y)

end
end Replay.Product.Family
