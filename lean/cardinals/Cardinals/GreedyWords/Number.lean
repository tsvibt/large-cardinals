module

public import Cardinals.GreedyWords.Transport
public import Cardinals.GreedyWords.Upper
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Cardinals.GreedyWords
open Finset
universe u

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {d m n : ℕ}
    {P : Test d} {T : Table α} {B : Layout α m} {L : Finset α}
    {X : Stages α} {b : Peaks α m} {A : Rows α m} {D : Set (Word α d)}

def Numbered (m n : ℕ) (P : Test d) (k : ℕ) : Prop :=
  ∃ B : Layout (Fin k) m, ∃ T D X b A, Witness P n univ B T D X b A

omit [WellFoundedLT α] in
theorem pull_laws {β : Type*} [LinearOrder β] {R : Table β} (e : β ↪o α)
    (graph : ∀ x y z, R x y = some z ↔ T (e x) (e y) = some (e z))
    (h : Laws T) : Laws R where
  below a := by
    have k := h.below ((graph _ _ _).mp a)
    exact ⟨e.lt_iff_lt.mp k.1, e.lt_iff_lt.mp k.2⟩
  inc a b l := e.lt_iff_lt.mp (h.inc ((graph _ _ _).mp a) ((graph _ _ _).mp b) (e.lt_iff_lt.mpr l))
  copy a b c := by
    rw [graph, graph]
    exact h.copy ((graph _ _ _).mp a) ((graph _ _ _).mp b) ((graph _ _ _).mp c)

theorem Witness.number (h : Witness P n L B T D X b A) (hm : 0 < m) :
    Numbered m n P L.card := by
  classical
  have incl {i : ℕ} (hi : i ≤ n) {x : α} (hx : x ∈ X i) : x ∈ L :=
    h.inside (h.nested hi le_rfl hx)
  have base (c) := incl (Nat.zero_le _) (h.start c)
  let e := L.orderEmbOfFin rfl
  let r := fun x : α => if hx : x ∈ L then (L.orderIsoOfFin rfl).symm ⟨x,hx⟩
    else (L.orderIsoOfFin rfl).symm ⟨_,base ⟨0,hm⟩⟩
  have undo {x} (hx : x ∈ L) : e (r x) = x := by
    unfold r e
    rw [dite_eq_left hx, ← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  let C : Layout (Fin L.card) m := {
    color := fun z => B.color (e z)
    mono := B.mono.comp e.monotone
    base := fun c => r (B.base c)
    tag := fun c => by rw [undo (base c), B.tag]
    least := fun x => e.le_iff_le.mp (by rw [undo (base _)]; exact B.least _) }
  let R : Table (Fin L.card) := fun a x => (T (e a) (e x)).map r
  have map (a x) : (R a x).map e = T (e a) (e x) := by
    unfold R
    cases eq : T (e a) (e x) with
    | none => rfl
    | some y => exact congrArg some (undo (h.graph _ _ _ eq).2.2)
  have graph (a x y) : R a x = some y ↔ T (e a) (e x) = some (e y) := by
    rw [← map]
    simp
  let E := liftWord (d := d) e ⁻¹' D
  let s := P.scan T D
  let t := P.scan R E
  have onto : ∀ w ∈ s.dict, ∃ v, liftWord e v = w := by
    intro w hw
    exact ⟨liftWord r w, congrArg toLex (funext fun i => undo (h.words w hw i))⟩
  have same := s.transport t (liftWord e) (lift_order e) (fun _ => Iff.rfl) onto
    (P.lift_hit T R e map)
  have kept (w) : t.kept w ↔ s.kept (liftWord e w) := by
    by_cases hw : w ∈ t.dict
    · exact (same _ hw).1
    exact iff_of_false (fun k => hw (t.mem k)) (fun k => hw (s.mem k))
  let Y : Stages (Fin L.card) := fun i => univ.filter fun x => e x ∈ X i
  have mem (i x) : x ∈ Y i ↔ e x ∈ X i := by simp [Y]
  have peak (i) (hi : i ≤ n) (c) := undo (incl hi (h.peak i hi c).1)
  have name (c i j) (ij : i < j) (jn : j < n) := undo (incl jn (h.name c i j ij jn))
  have over (i) (w : Word (Fin L.card) d) (hw : Over (Y i) w) :
      Over (X i) (liftWord e w) := fun l => (mem _ _).mp (hw l)
  refine ⟨C, R, E, Y, fun i c => r (b i c), fun c i j => r (A c i j),
    ⟨?_, subset_univ _, fun _ _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩,
      fun _ _ _ => mem_univ _, ?_⟩⟩
  · refine ⟨pull_laws e graph h.laws, fun w hw => h.full _ (over n w hw), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro i j ij jn x hx
      exact (mem _ _).mpr (h.nested ij jn ((mem _ _).mp hx))
    · intro c
      apply (mem _ _).mpr
      change e (r _) ∈ _
      rw [undo (base c)]
      exact h.start c
    · intro i hi c
      change r _ ∈ _ ∧ B.color (e (r _)) = c ∧ _
      rw [mem, peak i hi]
      refine ⟨(h.peak i hi c).1, (h.peak i hi c).2.1, ?_⟩
      intro x hx col
      apply e.le_iff_le.mp
      rw [peak i hi]
      exact (h.peak i hi c).2.2 _ ((mem _ _).mp hx) col
    · intro i j ij jn c
      apply e.lt_iff_lt.mp
      rw [peak i (by omega), peak j jn]
      exact h.rise i j ij jn c
    · intro i hi x hx y hy z eq
      exact (mem _ _).mpr (h.prod i hi _ ((mem _ _).mp hx) _ ((mem _ _).mp hy) _
        ((graph _ _ _).mp eq))
    · intro i hi w hw l
      have hd : w ∈ t.dict := h.full _ ((over i w hw).mono (h.nested hi.le le_rfl))
      apply (mem _ _).mpr
      change ofLex (liftWord e (t.rep w)) l ∈ X (i+1)
      rw [(same _ hd).2]
      exact h.reps i hi _ (over i w hw) l
    · intro c i j ij jn
      rw [mem, name c i j ij jn]
      exact h.name c i j ij jn
    · intro c i j ij jn
      have old := h.jump c i j ij jn
      have dom (x) (hx : x ∈ Y (n-1) ∧ x ≤ r (b j c)) :
          e x ∈ X (n-1) ∧ e x ≤ b j c := by
        have le := e.monotone hx.2
        rw [peak j jn.le] at le
        exact ⟨(mem _ _).mp hx.1, le⟩
      have row (x y) : R (r (A c i j)) x = some y ↔ T (A c i j) (e x) = some (e y) := by
        rw [graph, name c i j ij jn]
      constructor
      · intro x hx
        obtain ⟨y,hy,eq⟩ := old.total _ (dom x hx)
        exact ⟨r y, (mem _ _).mpr (by rwa [undo (h.inside hy)]),
          (row _ _).mpr (by rwa [undo (h.inside hy)])⟩
      · intro x hx lt
        have l := e.strictMono lt
        rw [peak i (by omega)] at l
        exact (row _ _).mpr (old.fixes _ (dom x hx) l)
      · obtain ⟨u,v,hu,hv,lt,le,col⟩ := old.past
        have eu := undo (h.graph _ _ _ hu).2.2
        have ev := undo (h.graph _ _ _ hv).2.2
        refine ⟨r u, r v, ?_, ?_, e.lt_iff_lt.mp ?_, e.le_iff_le.mp ?_, ?_⟩
        · rwa [row, peak i (by omega), eu]
        · rwa [row, peak j jn.le, ev]
        · rwa [peak j jn.le, eu]
        · rwa [eu, ev]
        · change B.color (e (r v)) = c
          rwa [ev]
      · intro w v move
        refine (kept w).trans (Iff.trans (old.preserves _ _ ?_) (kept v).symm)
        intro l
        rcases move l with ⟨hx,eq⟩ | ⟨zero,hz,eq⟩
        · exact Or.inl ⟨dom _ hx, (row _ _).mp eq⟩
        · refine Or.inr ⟨zero, ?_, congrArg e eq⟩
          unfold prev at hz ⊢
          split at hz
          · exact (notMem_empty _ hz).elim
          · rw [ite_eq_right (by assumption)]
            exact (mem _ _).mp hz
  · exact (power d (univ : Finset (Fin L.card))).finite_toSet.subset
      (fun _ _ => mem_power.mpr fun _ => mem_univ _)

theorem numbered_iff (hm : 0 < m) :
    Solves.{0} m n P (fun _ => True) ↔ ∃ k ≤ bound m d n, Numbered m n P k := by
  constructor
  · intro sol
    obtain ⟨_, _, _, L, _, _, _, _, _, _, w, size⟩ := thinning.mp sol
    exact ⟨L.card, size, w.number hm⟩
  · rintro ⟨k, _, B, T, D, X, b, A, w⟩
    exact ⟨Fin k, inferInstance, inferInstance, univ, B, T, D, X, b, A, w, trivial⟩

theorem Embeddings.numbered (r : Room α) (h : Embeddings B) (hm : 0 < m) (P : Test d) (n : ℕ) :
    ∃ k ≤ bound m d n, Numbered m n P k := by
  obtain ⟨_, _, _, L, _, _, _, _, _, _, w, size⟩ := h.bounded r P n
  exact ⟨L.card, size, w.number hm⟩

theorem finite_upper (r : Room α) (h : Embeddings B) (hm : 0 < m) : GW.{0} m :=
  fun _ P n _ => (numbered_iff hm).mpr (h.numbered r hm P n)

theorem finite_upper_two {B : Layout α 2} (r : Room α) (h : Embeddings B) : GW₂.{0} :=
  finite_upper r h (by decide)

end Cardinals.GreedyWords
