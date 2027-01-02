module

public import Cardinals.GreedyWords.Principle

/-! Transport the scan across a change of labels, including changes of universe. -/

@[expose] public section

namespace Cardinals.GreedyWords

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {d : ℕ}

theorem Scan.transport [WellFoundedLT α] [WellFoundedLT β] (s : Scan α) (t : Scan β)
    (f : β → α) (order : ∀ v w, f v < f w ↔ v < w)
    (dict : ∀ w, w ∈ t.dict ↔ f w ∈ s.dict)
    (onto : ∀ x ∈ s.dict, ∃ w, f w = x)
    (hit : ∀ w v, t.hit w v ↔ s.hit (f w) (f v)) :
    ∀ w ∈ t.dict, (t.kept w ↔ s.kept (f w)) ∧ f (t.rep w) = s.rep (f w) := by
  intro w
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    intro hw
    have forward : ∀ v ∈ t.blockers w, f v ∈ s.blockers (f w) := by
      rintro v ⟨l,k,a⟩
      exact ⟨(order _ _).mpr l, (ih _ l (t.mem k)).1.mp k, (hit _ _).mp a⟩
    have back : ∀ x ∈ s.blockers (f w), ∃ v ∈ t.blockers w, f v = x := by
      rintro x ⟨l,k,a⟩
      obtain ⟨v, rfl⟩ := onto x (s.mem k)
      have lt := (order _ _).mp l
      exact ⟨v, ⟨lt, (ih v lt ((dict v).mpr (s.mem k))).1.mpr k, (hit _ _).mpr a⟩, rfl⟩
    have same : t.kept w ↔ s.kept (f w) := by
      rw [t.step, s.step, dict]
      refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
      · rintro ⟨v,h⟩
        exact ⟨_, forward v h⟩
      · rintro ⟨x,h⟩
        obtain ⟨v,hv,_⟩ := back x h
        exact ⟨v,hv⟩
    refine ⟨same, ?_⟩
    by_cases k : t.kept w
    · rw [t.self k, s.self (same.mp k)]
    have b := t.blocks hw k
    have a := forward _ b
    refine ((s.first_iff a.1).mpr ⟨a, ?_⟩).symm
    intro x hx
    obtain ⟨v,hv,rfl⟩ := back x hx
    exact le_of_not_gt fun e => (not_lt_of_ge ((t.first ⟨_, b⟩).2 v hv)) ((order _ _).mp e)

def liftWord (e : β → α) (w : Word β d) : Word α d := toLex (e ∘ ofLex w)

theorem lift_order (e : β ↪o α) (w v : Word β d) :
    liftWord e w < liftWord e v ↔ w < v := by
  simp [earlier, liftWord]

theorem Test.lift_hit (P : Test d) (T : Table α) (R : Table β) (e : β ↪o α)
    (graph : ∀ x y, (R x y).map e = T (e x) (e y)) (w v : Word β d) :
    P.hit R w v ↔ P.hit T (liftWord e w) (liftWord e v) := by
  have read (w : Word β d) (j : Pos d) :
      P.read T (liftWord e w) j = (P.read R w j).map e := by
    cases j with
    | some => rfl
    | none => exact (graph _ _).symm
  refine exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [read, read]
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨e x, by rw [h]; rfl, by rw [k]; rfl⟩
  · rintro ⟨x,h,k⟩
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp k
    obtain rfl := e.injective eq
    exact ⟨_,hy,hz⟩

end Cardinals.GreedyWords
