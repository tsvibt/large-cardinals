module
public import Replay.OrderedDraw

@[expose] public section

/-! The Kleene–Brouwer order of a sequence of finite words. Repeated
words are ordered by their numerical indices. If this order is ill
founded, leftmost search gives a tape approximated by those words. -/
set_option autoImplicit false
namespace Replay.Hom.Ordered
open ClosedGame Code
noncomputable section

def kb : List ℕ → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => True
  | i :: u, j :: v => i < j ∨ i = j ∧ kb u v

theorem kb_irrefl (u : List ℕ) : ¬kb u u := by
  induction u with
  | nil => exact id
  | cons i u ih => simp [kb,ih]

theorem kb_total (u v : List ℕ) : u = v ∨ kb u v ∨ kb v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [kb]
  | cons i u ih =>
    cases v with
    | nil => exact Or.inr (Or.inl trivial)
    | cons j v =>
      rcases Nat.lt_trichotomy i j with h|rfl|h
      · exact Or.inr (Or.inl (Or.inl h))
      · simpa only [List.cons.injEq,kb,lt_self_iff_false,false_or,true_and] using ih v
      exact Or.inr (Or.inr (Or.inl h))

theorem kb_trans {u v w : List ℕ} (h : kb u v) (g : kb v w) : kb u w := by
  induction u generalizing v w with
  | nil => exact False.elim h
  | cons i u ih =>
    cases v with
    | nil => exact False.elim g
    | cons j v =>
      cases w with
      | nil => trivial
      | cons k w =>
        rcases h with ij|⟨rfl,uv⟩ <;> rcases g with jk|⟨rfl,vw⟩
        · exact Or.inl (Nat.lt_trans ij jk)
        · exact Or.inl ij
        · exact Or.inl jk
        exact Or.inr ⟨rfl,ih uv vw⟩

theorem under (u : List ℕ) (i : ℕ) (v : List ℕ) : kb (u ++ i :: v) u := by
  induction u with
  | nil => trivial
  | cons _ _ ih => exact Or.inr ⟨rfl,ih⟩

theorem before (u : List ℕ) {i j : ℕ} (ij : i < j) (v : List ℕ) :
    kb (u ++ [i]) (u ++ j :: v) := by
  induction u with
  | nil => exact Or.inl ij
  | cons _ _ ih => exact Or.inr ⟨rfl,ih⟩

def lex (w : ℕ → List ℕ) (i j : ℕ) :=
  kb (w i) (w j) ∨ w i = w j ∧ i < j

theorem lex_trans {w : ℕ → List ℕ} {i j k : ℕ} (h : lex w i j) (g : lex w j k) :
    lex w i k := by
  rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨d,g⟩
  · exact Or.inl (kb_trans h g)
  · exact Or.inl (d ▸ h)
  · exact Or.inl (e.symm ▸ g)
  exact Or.inr ⟨e.trans d,Nat.lt_trans h g⟩

def byWord (w : ℕ → List ℕ) : Order where
  lt := lex w
  asym := by
    intro i j h g
    rcases lex_trans h g with a|⟨_,a⟩
    · exact kb_irrefl _ a
    exact Nat.lt_irrefl _ a
  total := by
    intro i j ne
    rcases kb_total (w i) (w j) with e|a|a
    · rcases Nat.lt_or_gt_of_ne ne with h|h
      · exact Or.inl (Or.inr ⟨e,h⟩)
      exact Or.inr (Or.inr ⟨e.symm,h⟩)
    · exact Or.inl (Or.inl a)
    exact Or.inr (Or.inl a)
  trans := lex_trans

variable (w : ℕ → List ℕ)

def Bad (i : ℕ) := ¬ Acc (lex w) i
def Below (v : List ℕ) := ∃ i, Bad w i ∧ ∃ t, w i = v ++ t
def Leftmost (v : List ℕ) := Below w v ∧
  ∀ i, Bad w i → (∃ t, w i = v ++ t) ∨ kb v (w i)

private theorem least {P : ℕ → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ex : ∃ j, j < i ∧ P j
    · obtain ⟨j,lt,hj⟩ := ex
      exact ih j lt hj
    exact ⟨i,hi,fun j hj => Nat.le_of_not_gt fun lt => ex ⟨j,lt,hj⟩⟩

theorem child (v : List ℕ) (h : Leftmost w v) : ∃ j, Leftmost w (v ++ [j]) := by
  classical
  have deeper : ∃ j, Below w (v ++ [j]) := by
    by_contra none
    have first (i) (hi : Bad w i) (ext : ∃ t, w i = v ++ t) : w i = v := by
      obtain ⟨t,e⟩ := ext
      rcases t with _|⟨j,t⟩
      · simpa using e
      exact (none ⟨j,i,hi,t,by simpa using e⟩).elim
    have root : ∃ i, Bad w i ∧ w i = v := by
      obtain ⟨i,hi,e⟩ := h.1
      exact ⟨i,hi,first i hi e⟩
    obtain ⟨i,⟨bi,ei⟩,mi⟩ := least root
    apply bi
    apply Acc.intro
    intro j ji
    by_contra bj
    rcases h.2 j bj with ext|vj
    · have ej := first j bj ext
      rcases ji with lt|⟨_,lt⟩
      · rw [ej,ei] at lt
        exact kb_irrefl v lt
      exact Nat.not_lt.mpr (mi j ⟨bj,ej⟩) lt
    have ij : lex w i j := Or.inl (by rw [show w i = v from ei]; exact vj)
    exact (byWord w).asym ij ji
  obtain ⟨j,bj,mj⟩ := least deeper
  refine ⟨j,bj,?_⟩
  intro i hi
  rcases h.2 i hi with ⟨t,e⟩|vi
  · cases t with
    | nil => exact Or.inr (by rw [e,List.append_nil]; exact under v j [])
    | cons k t =>
      have le : j ≤ k := mj k ⟨i,hi,t,by simpa using e⟩
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · exact Or.inl ⟨t,by simp [e,eq]⟩
      exact Or.inr (by rw [e]; exact before v lt t)
  exact Or.inr (kb_trans (under v j []) vi)

theorem branch (h : ¬WellFounded (byWord w).lt) :
    ∃ u : Tape, ∀ n, ∃ i t, w i = past u (n+1) ++ t := by
  have start : Leftmost w [] := by
    have ex : ∃ i, Bad w i := by
      by_contra no
      exact h ⟨fun i => Classical.byContradiction fun hi => no ⟨i,hi⟩⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨⟨i,hi,w i,rfl⟩,fun j _ => Or.inl ⟨w j,rfl⟩⟩
  let next := fun v : {v // Leftmost w v} => Classical.choose (child w v.1 v.2)
  let a : ℕ → {v // Leftmost w v} := Nat.rec ⟨[],start⟩
    (fun _ v => ⟨v.1 ++ [next v],Classical.choose_spec (child w v.1 v.2)⟩)
  let u := fun n => next (a n)
  have eq (n : ℕ) : past u n = (a n).1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [snoc,ih]
  refine ⟨u,fun n => ?_⟩
  rw [eq]
  obtain ⟨i,_,t,e⟩ := (a (n+1)).2.1
  exact ⟨i,t,e⟩

end
end Replay.Hom.Ordered
