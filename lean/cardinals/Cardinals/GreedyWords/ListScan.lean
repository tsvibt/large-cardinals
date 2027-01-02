module

public import Cardinals.GreedyWords.Table
public import Mathlib.Data.Finset.Sort

/-! Independent finite scan, recording a pair (word, assignment) on each visit. -/

@[expose] public section

namespace Cardinals.GreedyWords
variable {W : Type*}

def visit (test : W → W → Bool) (kept : List W) : List W → List (W × W)
  | [] => []
  | w :: rest =>
    match kept.find? (test w) with
    | some v => (w,v) :: visit test kept rest
    | none => (w,w) :: visit test (kept ++ [w]) rest

variable [LinearOrder W]

theorem find_first {p : W → Bool} {K : List W} {v : W}
    (ord : K.Pairwise (· < ·)) (e : K.find? p = some v) :
    v ∈ K ∧ p v ∧ ∀ u ∈ K, p u → v ≤ u := by
  obtain ⟨pv, before, after, rfl, skip⟩ := List.find?_eq_some_iff_append.mp e
  refine ⟨by simp, pv, ?_⟩
  intro u hu pu
  rcases List.mem_append.mp hu with h | h
  · have := skip u h
    simp [pu] at this
  · rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 u h).le

variable [WellFoundedLT W]

theorem Scan.visit_eq (s : Scan W) (test : W → W → Bool)
    (ok : ∀ w v, test w v ↔ s.hit w v) (K rest : List W)
    (ord : K.Pairwise (· < ·)) (sorted : rest.Pairwise (· < ·))
    (prior : ∀ v ∈ K, ∀ w ∈ rest, v < w)
    (valid : ∀ w ∈ rest, w ∈ s.dict) (sound : ∀ v ∈ K, s.kept v)
    (cover : ∀ v, s.kept v → v ∈ K ∨ v ∈ rest) :
    visit test K rest = rest.map (fun w => (w,s.rep w)) := by
  induction rest generalizing K with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted
    have before (v) (hv : v ∈ K) := prior v hv w List.mem_cons_self
    have earlier' (v) (hv : v ∈ s.blockers w) : v ∈ K := by
      rcases cover v hv.2.1 with h | h
      · exact h
      rcases List.mem_cons.mp h with rfl | h
      · exact (lt_irrefl _ hv.1).elim
      · exact (not_lt_of_ge (lt _ h).le hv.1).elim
    have restOK := fun u (hu : u ∈ rest) => valid u (List.mem_cons_of_mem _ hu)
    have first := fun v (hv : v ∈ K) u (hu : u ∈ rest) =>
      prior v hv u (List.mem_cons_of_mem _ hu)
    cases e : K.find? (test w) with
    | none =>
      have k : s.kept w := by
        refine (s.step w).mpr ⟨valid w List.mem_cons_self, ?_⟩
        rintro ⟨v,hv⟩
        exact List.find?_eq_none.mp e v (earlier' _ hv) ((ok w v).mpr hv.2.2)
      simp only [visit, e, List.map_cons, s.self k]
      congr 1
      refine ih _ ?ord tail ?prior restOK ?_ ?_
      · simpa [List.pairwise_append, ord] using before
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact first v h
        · rw [List.mem_singleton.mp h]
          exact lt
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact sound v h
        · rwa [List.mem_singleton.mp h]
      · intro v hv
        simpa [or_assoc] using cover v hv
    | some v =>
      obtain ⟨hv,pv,least⟩ := find_first ord e
      have l := before v hv
      have b : v ∈ s.blockers w := ⟨l, sound v hv, (ok w v).mp pv⟩
      have r := (s.first_iff l).mpr ⟨b, fun u hu =>
        least u (earlier' u hu) ((ok w u).mpr hu.2.2)⟩
      simp only [visit, e, List.map_cons, r]
      congr 1
      apply ih K ord tail first restOK sound
      intro u hu
      rcases cover u hu with h | h
      · exact Or.inl h
      rcases List.mem_cons.mp h with rfl | h
      · exact (((s.step _).mp hu).2 ⟨_, b⟩).elim
      · exact Or.inr h

theorem Scan.sorted_visit (s : Scan W) (test : W → W → Bool)
    (ok : ∀ w v, test w v ↔ s.hit w v) (D : Finset W) (dict : s.dict = D) :
    visit test [] D.sort = D.sort.map (fun w => (w,s.rep w)) := by
  apply s.visit_eq test ok _ _ (by simp) D.sortedLT_sort.pairwise (by simp)
  · simp [dict]
  · simp
  · intro w hw
    simpa [dict] using s.mem hw

namespace Test
variable {α : Type*} {d : ℕ}

def equalPresent [DecidableEq α] (a b : Option α) : Bool :=
  a.isSome && decide (a = b)

theorem equalPresent_iff [DecidableEq α] (a b : Option α) :
    equalPresent a b ↔ ∃ x, a = some x ∧ b = some x := by
  cases a <;> cases b <;> simp [equalPresent, eq_comm]

def compareWords [DecidableEq α] (P : Test d) (T : Table α) (w v : Word α d) : Bool :=
  P.patterns.any fun p => decide (∀ ij ∈ p,
    equalPresent (P.read T w ij.1) (P.read T v ij.2) = true)

theorem compareWords_iff [DecidableEq α] (P : Test d) (T : Table α) (w v : Word α d) :
    P.compareWords T w v ↔ P.hit T w v := by
  simp only [compareWords, List.any_eq_true, decide_eq_true_eq, equalPresent_iff, hit]

theorem scan_eq_visit [LinearOrder α] [WellFoundedLT α]
    (P : Test d) (T : Table α) (D : Finset (Word α d)) :
    visit (P.compareWords T) [] D.sort =
      D.sort.map (fun w => (w, (P.scan T D).rep w)) :=
  (P.scan T D).sorted_visit _ (P.compareWords_iff T) D rfl

end Test
end Cardinals.GreedyWords
