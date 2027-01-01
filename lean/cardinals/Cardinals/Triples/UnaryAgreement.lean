module

public import Cardinals.Triples.BoundedRows

/-!
# Unary arithmetic records at the bottom

For a fixed second argument, record the first arguments where a name
for the interpreted result passes the numerical equation. The result
name is existential and can be chosen separately at each input. Only
one positive recording cell is needed for this test.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded
open Language SetTheory

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {u : M}
    {U : Names M} {R : M → M → M → Prop} {p : L.rows.Naming U R}
    {h : L.rows.Codes} [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {op : M → M → M}

def agreeOn (p : L.rows.Naming U R) (h : L.rows.Codes) (f : h.World → h.World → h.World)
    (sel : M → Prop) (token : M → M → M → M) (j : M) (z : D.Label) :=
  ∃ i k, p.bot i ∧ p.bot k ∧ p.label i = z ∧
    (p.presents h).view k = f ((p.presents h).view i) ((p.presents h).view j) ∧
    sel (token i j k)

def UnaryRequests (p : L.rows.Naming U R) (h : L.rows.Codes) (f : h.World → h.World → h.World)
    (Q : Requests M) (T : Trials M) (u : M) (token : M → M → M → M) :=
  ∀ j, p.bot j → ∃ c, c ≠ D.bottom ∧
    Q.Provides T u L c (fun _ => agreeOn p h f (Q.chosen T u) token j)

theorem unary_agreement (hs : T.Open u)
    {d : (p.presents h).BottomTests (Q.plan T) u} (names : d.bot = p.bot)
    (o : d.Ordered) (g : GraphTests Q T u d.bot d.value op)
    {f : h.World → h.World → h.World} (rows : UnaryRequests p h f Q T u g.token) :
    d.Agreement op f := by
  intro j hj
  obtain ⟨c,hc,request⟩ := rows j (names ▸ hj)
  have row : L.rows.Row c (agreeOn p h f (Q.chosen T u) g.token j) :=
    L.row (fun _ => request.record hs)
  have safe : ∀ z, agreeOn p h f (Q.chosen T u) g.token j z → L.rows.WF z := by
    rintro _ ⟨i,_,hi,_,rfl,_⟩
    exact p.valid _ hi.1
  obtain ⟨r,spec⟩ := h.collect row safe
  have view (i : M) (hi : p.bot i) :
      (p.presents h).view i = h.obj (p.label i) (p.valid i hi.1) :=
    ((p.presents h).view_eq hi.1).trans (p.value_eq h hi.1)
  refine ⟨fun x => x ∈ r,by clear spec; definability,fun i k hi hk e => ?_⟩
  dsimp only at e ⊢
  rw [spec]
  constructor
  · rintro ⟨z,_,⟨i',k',hi',hk',rfl,out,tok⟩,ez⟩
    have ei := ez.trans (view i' hi').symm
    have ek : (p.presents h).view k = (p.presents h).view k' := by rw [e,out,ei]
    have hi' : d.bot i' := names.symm ▸ hi'
    have hk' : d.bot k' := names.symm ▸ hk'
    exact o.replace_graph hi hi' hk hk' ei ek (((g.decide i' j k' hi' hj hk').iff_support hs).mp tok)
  intro graph
  have tok := ((g.decide i j k hi hj hk).iff_support hs).mpr graph
  rw [names] at hi hk
  have low : L.rows.Low c (p.label i) := by
    change L.below (D.qcell (p.label i)) c
    rw [hi.2]
    exact (L.positive _).mpr hc
  exact ⟨_,low,⟨i,k,hi,hk,rfl,e,tok⟩,view i hi⟩

end Cardinals.Triples.Selection.Bounded
end
