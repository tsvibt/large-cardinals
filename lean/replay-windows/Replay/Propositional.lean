module
public import Replay.Limit

@[expose] public section

/-! Finite propositional tableaux for the ground fragment.
A proof uses a list of instances from the axiom schema. Closure of
each branch is witnessed by complementary formulas on that branch. -/
set_option autoImplicit false
namespace Replay.Host.Ground
open Filter

inductive PropForm (α : Type)
  | atom (a : α)
  | neg (p : PropForm α)
  | conj (p q : PropForm α)
  | imp (p q : PropForm α)
  | iff (p q : PropForm α)

variable {α : Type}

def PropForm.eval (v : α → Prop) : PropForm α → Prop
  | .atom a => v a
  | .neg p => ¬p.eval v
  | .conj p q => p.eval v ∧ q.eval v
  | .imp p q => p.eval v → q.eval v
  | .iff p q => p.eval v ↔ q.eval v

/-- The first two lists record true and false atoms. The work list
consists of formulas paired with their required truth values. -/
inductive Tableau : List α → List α → List (Bool × PropForm α) → Prop
  | clash {T F a} : a ∈ T → a ∈ F → Tableau T F []
  | pos {T F r a} : Tableau (a :: T) F r → Tableau T F ((true,.atom a) :: r)
  | neg {T F r a} : Tableau T (a :: F) r → Tableau T F ((false,.atom a) :: r)
  | negT {T F r p} : Tableau T F ((false,p) :: r) → Tableau T F ((true,.neg p) :: r)
  | negF {T F r p} : Tableau T F ((true,p) :: r) → Tableau T F ((false,.neg p) :: r)
  | conjT {T F r p q} : Tableau T F ((true,p) :: (true,q) :: r) →
      Tableau T F ((true,.conj p q) :: r)
  | conjF {T F r p q} : Tableau T F ((false,p) :: r) → Tableau T F ((false,q) :: r) →
      Tableau T F ((false,.conj p q) :: r)
  | impT {T F r p q} : Tableau T F ((false,p) :: r) → Tableau T F ((true,q) :: r) →
      Tableau T F ((true,.imp p q) :: r)
  | impF {T F r p q} : Tableau T F ((true,p) :: (false,q) :: r) →
      Tableau T F ((false,.imp p q) :: r)
  | iffT {T F r p q} : Tableau T F ((true,p) :: (true,q) :: r) →
      Tableau T F ((false,p) :: (false,q) :: r) → Tableau T F ((true,.iff p q) :: r)
  | iffF {T F r p q} : Tableau T F ((true,p) :: (false,q) :: r) →
      Tableau T F ((false,p) :: (true,q) :: r) → Tableau T F ((false,.iff p q) :: r)

/-- A finite list of axiom instances closes a tableau against the goal. -/
def Proves (axioms : PropForm α → Prop) (goal : PropForm α) : Prop :=
  ∃ ps : List (PropForm α), (∀ p ∈ ps, axioms p) ∧
    Tableau [] [] ((false,goal) :: ps.map (fun p => (true,p)))

namespace Tableau

def signed (v : α → Prop) : Bool × PropForm α → Prop
  | (true,p) => p.eval v
  | (false,p) => ¬p.eval v

def Sat (v : α → Prop) (T F : List α) (r : List (Bool × PropForm α)) : Prop :=
  (∀ a ∈ T, v a) ∧ (∀ a ∈ F, ¬v a) ∧ ∀ x ∈ r, signed v x

theorem sound {T F : List α} {r : List (Bool × PropForm α)}
    (h : Tableau T F r) (v : α → Prop) : ¬ Sat v T F r := by
  induction h with
  | clash ht hf => exact fun h => h.2.1 _ hf (h.1 _ ht)
  | _ =>
    simp only [Sat,List.forall_mem_cons,signed,PropForm.eval] at *
    grind only

private def size : PropForm α → ℕ
  | .atom _ => 1
  | .neg p => size p + 1
  | .conj p q | .imp p q | .iff p q => size p + size q + 1

private def weight : List (Bool × PropForm α) → ℕ
  | [] => 0
  | (_,p) :: r => size p + weight r

theorem complete {T F : List α} {r : List (Bool × PropForm α)}
    (h : ∀ v : α → Prop, ¬ Sat v T F r) : Tableau T F r := by
  induction r using (measure weight).wf.induction generalizing T F with
  | h r ih =>
    cases r with
    | nil =>
      have bad := h (fun a => a ∈ T)
      by_contra hn
      exact bad ⟨fun _ => id,fun _ hf ht => hn (.clash ht hf),by simp⟩
    | cons s r =>
      rcases s with ⟨b,p⟩
      cases p <;> cases b <;> constructor
      all_goals
        apply ih
        · change weight _ < weight _
          simp only [weight,size]
          omega
        intro v
        specialize h v
        simp only [Sat,List.forall_mem_cons,signed,PropForm.eval] at *
        grind only

end Tableau

private theorem root_sat (v : α → Prop) (ps : List (PropForm α)) (goal : PropForm α) :
    Tableau.Sat v [] [] ((false,goal) :: ps.map (fun p => (true,p))) ↔
      ¬ goal.eval v ∧ ∀ p ∈ ps, p.eval v := by
  simp [Tableau.Sat,Tableau.signed]

theorem Proves.sound {axioms : PropForm α → Prop} {goal : PropForm α}
    (hp : Proves axioms goal) (v : α → Prop) (hv : ∀ p, axioms p → p.eval v) :
    goal.eval v := by
  obtain ⟨ps,hps,ht⟩ := hp
  by_contra hn
  exact ht.sound v ((root_sat v ps goal).mpr ⟨hn,fun p h => hv p (hps p h)⟩)

/-- Each fixed finite formula agrees with the limit valuation on a set
in the ultrafilter. This does not require the atoms to be countable. -/
private theorem agrees {ι : Type} (U : Ultrafilter ι)
    (v : ι → α → Prop) (p : PropForm α) :
    ∀ᶠ i in U.toFilter, p.eval (fun a => ∀ᶠ j in U.toFilter, v j a) ↔ p.eval (v i) := by
  induction p with
  | atom a =>
    by_cases h : ∀ᶠ i in U.toFilter, v i a
    · exact h.mono fun _ hi => iff_of_true h hi
    exact (Ultrafilter.eventually_not.mpr h).mono fun _ hi => iff_of_false h hi
  | neg p ih => exact ih.mono fun _ hi => not_congr hi
  | conj p q ih jh => exact (ih.and jh).mono fun _ h => and_congr h.1 h.2
  | imp p q ih jh => exact (ih.and jh).mono fun _ h => imp_congr h.1 h.2
  | iff p q ih jh => exact (ih.and jh).mono fun _ h => iff_congr h.1 h.2

/-- If no finite list closes, take a countervaluation for each finite
set of axiom instances. An ultrafilter containing all upper cones then
gives a single countervaluation for the whole schema. -/
theorem finite_proof (axioms : PropForm α → Prop) (goal : PropForm α)
    (h : ∀ v : α → Prop, (∀ p, axioms p → p.eval v) → goal.eval v) :
    Proves axioms goal := by
  classical
  by_contra hn
  let I := Finset {p // axioms p}
  have counter (s : I) : ∃ v : α → Prop, ¬ goal.eval v ∧ ∀ p ∈ s, p.val.eval v := by
    by_contra bad
    apply hn
    refine ⟨s.toList.map Subtype.val,?_,Tableau.complete ?_⟩
    · simp only [List.forall_mem_map]
      exact fun p _ => p.property
    intro v hv
    obtain ⟨hg,ha⟩ := (root_sat v _ goal).mp hv
    exact bad ⟨v,hg,fun p hp => ha p.val (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩)⟩
  choose v hv using counter
  let U := Ultrafilter.of (atTop : Filter I)
  let w (a : α) := ∀ᶠ i in U.toFilter, v i a
  have hw (p : PropForm α) (hp : axioms p) : p.eval w := by
    let q : {p // axioms p} := ⟨p,hp⟩
    have cone : ∀ᶠ i in U.toFilter, ({q} : I) ≤ i :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i,hi,he⟩ := (cone.and (agrees U v p)).exists
    exact he.mpr ((hv i).2 q (Finset.singleton_subset_iff.mp hi))
  obtain ⟨i,hi⟩ := (agrees U v goal).exists
  exact (hv i).1 (hi.mp (h w hw))

end Replay.Host.Ground
