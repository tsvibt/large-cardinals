module
public import Replay.OrderedLift
public import Replay.KBOrder

@[expose] public section

/-! A countably complete measure with well-founded tails represents
the complement of every analytic predicate by a strong tower. -/
set_option autoImplicit false
namespace Replay.Hom.Ordered
open ClosedGame Code
noncomputable section
open scoped Classical
variable {I Y : Type} (s : Seed I Y) (b : Y) (C : Test)

theorem length_le (v : List ℕ) : v.length ≤ encode v := by
  induction v with
  | nil => exact Nat.zero_le _
  | cons i v ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.right_le_pair i (encode v)))

def sees (x y : List Bool) (z : List (List Bool)) (v : List ℕ) :=
  ∃ q : Input, passes C q ∧ ∀ j, j < v.length →
    view q j = (x.take (j+1),y.take j,z.map (fun u => u.take (j+1)),v.take (j+1))

def word (x y : List Bool) (z : List (List Bool)) (i : ℕ) :=
  if (decode i).length ≤ i ∧ sees C x y z (decode i) then decode i else []

variable (x y : Stream) (z : List Stream)

def visibleWord (n : ℕ) : ℕ → List ℕ :=
  word C (past x (n+1)) (past y n) (z.map fun u => past u (n+1))

def keys (i : ℕ) := visibleWord C x y z i i

theorem local_view {j n : ℕ} (h : j ≤ n) :
    (past x (n+1)).take (j+1) = past x (j+1) ∧
    (past y n).take j = past y j ∧
    (z.map (fun u => past u (n+1))).map (fun u => u.take (j+1)) =
      z.map (fun u => past u (j+1)) := by
  refine ⟨past_take x (Nat.succ_le_succ h),past_take y h,?_⟩
  simp only [List.map_map,Function.comp_def,past_take _ (Nat.succ_le_succ h)]

theorem stable {i n : ℕ} (hi : i < n+1) :
    visibleWord C x y z n i = keys C x y z i := by
  have same (v : List ℕ) (hv : v.length ≤ i) :
      sees C (past x (n+1)) (past y n) (z.map fun u => past u (n+1)) v ↔
      sees C (past x (i+1)) (past y i) (z.map fun u => past u (i+1)) v := by
    unfold sees
    apply exists_congr
    intro q
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    obtain ⟨a,d,e⟩ := local_view x y z (show j ≤ i by omega)
    obtain ⟨a',d',e'⟩ := local_view x y z (show j ≤ n by omega)
    rw [a,d,e,a',d',e']
  unfold keys visibleWord word
  by_cases h : (decode i).length ≤ i
  · simp only [h,true_and,same _ h]
  simp only [h,false_and,↓reduceIte]

theorem level_eq (n : ℕ) :
    measures s (byWord (visibleWord C x y z n)) b (past y n).length =
    measures s (byWord (keys C x y z)) b n := by
  have e := (byWord (visibleWord C x y z n)).run_eq (byWord (keys C x y z)) (n+1)
    (by
      intro i j hi hj
      simp only [byWord,lex,stable C x y z hi,stable C x y z hj])
  rw [past_length]
  unfold measures
  rw [e]

def system : StrongTower I Y where
  μ a d t := measures s (byWord (word C a d t)) b d.length
  laws := by
    intro x y z
    change TowerLaws I (fun n => measures s (byWord (visibleWord C x y z n)) b (past y n).length)
    rw [funext (level_eq s b C x y z)]
    exact laws s _ b

theorem path_keys {u : Tape} (hu : C x y z u) (n : ℕ) :
    keys C x y z (encode (past u n)) = past u n := by
  let i := encode (past u n)
  have h := length_le (past u n)
  have a : sees C (past x (i+1)) (past y i) (z.map (fun v => past v (i+1))) (past u n) := by
    refine ⟨(x,y,z,u),hu,?_⟩
    intro j hj
    obtain ⟨e,f,g⟩ := local_view x y z (Nat.le_trans (Nat.le_of_lt hj) h)
    have jn : j+1 ≤ n := by rw [past_length] at hj; exact hj
    simp only [view,i,e,f,g,past_take u jn]
  unfold keys visibleWord word
  rw [decode_encode]
  exact ite_eq_left ⟨h,a⟩

theorem wf_iff (hc : Closed C) :
    WellFounded (byWord (keys C x y z)).lt ↔ ¬∃ u, C x y z u := by
  constructor
  · rintro wf ⟨u,hu⟩
    apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    refine ⟨fun i => encode (past u i),fun i => Or.inl ?_⟩
    rw [path_keys C x y z hu,path_keys C x y z hu,snoc u i]
    exact under (past u i) (u i) []
  intro no
  by_contra h
  obtain ⟨u,hu⟩ := branch _ h
  apply no
  refine ⟨u,(possible_iff hc (x,y,z,u)).mp ?_⟩
  intro n
  obtain ⟨i,t,e⟩ := hu n
  have ne : past u (n+1) ++ t ≠ [] := by
    intro emp
    have len := congrArg List.length emp
    rw [List.length_append,past_length,List.length_nil] at len
    omega
  unfold keys visibleWord word at e
  split at e
  next a =>
    obtain ⟨q,hq,g⟩ := a.2
    refine ⟨q,hq,?_⟩
    intro j hj
    have le : j < (decode i).length := by
      rw [e,List.length_append,past_length]
      omega
    obtain ⟨p,r,m⟩ := local_view x y z (show j ≤ i from Nat.le_trans (Nat.le_of_lt le) a.1)
    rw [g j le,p,r,m,e]
    have eq : (past u (n+1) ++ t).take (j+1) = past u (j+1) := by
      rw [List.take_append_of_le_length (by rw [past_length]; exact Nat.succ_le_succ hj)]
      exact past_take u (Nat.succ_le_succ hj)
    simp only [eq,view]
  exact (ne e.symm).elim

theorem system_iff (hc : Closed C) :
    (system s b C).accept x y z ↔ ¬∃ u, C x y z u := by
  change Lifts (fun n => measures s (byWord (visibleWord C x y z n)) b (past y n).length) ↔ _
  rw [funext (level_eq s b C x y z),lifts_iff,wf_iff C x y z hc]

include s b in
theorem coanalytic {P : Predicate} (h : Analytic P) :
    StrongAt I (fun x y z => ¬P x y z) := by
  obtain ⟨T,ht,e⟩ := h
  refine ⟨Y,⟨b⟩,system s b T,?_⟩
  funext x y z
  exact propext ((not_congr (e x y z)).trans (system_iff s b T x y z ht).symm)

end
end Replay.Hom.Ordered
