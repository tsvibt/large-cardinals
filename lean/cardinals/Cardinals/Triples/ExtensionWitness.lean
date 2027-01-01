module

public import Cardinals.Triples.ExtensionRelativize

/-!
# A reflecting transitive set containing each specified parameter

One witness simultaneously satisfies the given finite list of ZF axioms
and reflects every formula in the second list for every tuple in the
witness. The formulas may have different arities.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection
namespace Cardinals.Triples
namespace CodedPair
variable {U W : Type} [SetStructure U] [SetStructure W] {j : U → W} {w : W} {n : ℕ}

/-- Bind the n parameters inside the last slot w. -/
def closeInside : (n : ℕ) → SetTheorySemisentence (n+1) → SetTheorySemisentence 1
  | 0,p => p
  | n+1,p => closeInside n (∀¹[guard n] p)

theorem close_inside (a : CodedPair j w) (p : SetTheorySemisentence (n+1))
    (ok : ∀ (e : Fin n → U) (t : Fin (n+1) → W), Names j w e t → (W ⊧/t p)) :
    W ⊧/![w] (closeInside n p) := by
  induction n with
  | zero => exact ok ![] ![w] ⟨fun i => Fin.elim0 i,rfl⟩
  | succ n ih =>
    apply ih (∀¹[guard n] p)
    intro e t h
    apply Semiformula.eval_ball.mpr
    intro y hy
    rw [guard_iff,h.endpt,a.code] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ok _ _ (h.push x)

abbrev Test := Σ n, SetTheorySemisentence n

def correct (p : SetTheorySemisentence n) :=
  closeInside n (within p 🡘 (Rew.castLE (Nat.le_succ n) ▹ p))

def reflects : List Test → SetTheorySemisentence 1
  | [] => ⊤
  | ⟨_,p⟩ :: ps => correct p ⋏ reflects ps

def fragment : List SetTheorySentence → SetTheorySemisentence 1
  | [] => ⊤
  | p :: ps => within p ⋏ fragment ps

theorem correct_at (a : CodedPair j w) (p : SetTheorySemisentence n) :
    W ⊧/![w] (correct p) := by
  apply a.close_inside
  intro e t h
  simpa using
    (a.within_iff p h).symm.trans (a.lifted p h)

theorem reflects_at (a : CodedPair j w) (ps : List Test) : W ⊧/![w] (reflects ps) := by
  induction ps with
  | nil => simp [reflects]
  | cons p ps ih => exact ⟨a.correct_at p.2,ih⟩

theorem fragment_at [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (a : CodedPair j w)
    (ps : List SetTheorySentence) (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) :
    W ⊧/![w] (fragment ps) := by
  induction ps with
  | nil => simp [fragment]
  | cons p ps ih =>
    have h : Names j w ![] ![w] := ⟨fun i => Fin.elim0 i,rfl⟩
    have yes : U↓[ℒₛₑₜ] ⊧ p := models_theory_iff.mp inferInstance _ (base p (by simp))
    exact ⟨(a.within_iff p h).mp yes,ih fun σ hs => base σ (List.mem_cons_of_mem _ hs)⟩

def closed : SetTheorySemisentence 1 :=
  “w. ∀ x ∈ w, (∀ y ∈ x, y ∈ w) ∧ ∀ z, z ⊆ x → z ∈ w”

theorem closed_at (a : CodedPair j w) : W ⊧/![w] closed := by
  suffices ∀ x ∈ w, (∀ y ∈ x, y ∈ w) ∧ ∀ z, z ⊆ x → z ∈ w by
    simpa [closed,subset_def] using this
  intro x hx
  obtain ⟨u,rfl⟩ := (a.code x).mp hx
  exact ⟨fun y hy => (a.code y).mpr (a.transitive u y hy),
    fun z hz => (a.code z).mpr (a.subsets u z hz)⟩

def witness (ps : List SetTheorySentence) (ts : List Test) : SetTheorySemisentence 1 :=
  closed ⋏ (fragment ps ⋏ reflects ts)

def finds (p : SetTheorySemisentence 1) : SetTheorySemisentence 1 :=
  ∃¹ ((“w x. x ∈ w” : SetTheorySemisentence 2) ⋏ (Rew.castLE (Nat.le_succ 1) ▹ p))

theorem finds_at (a : CodedPair j w) (p : SetTheorySemisentence 1)
    (h : W ⊧/![w] p) (x : U) : U ⊧/![x] (finds p) := by
  apply (a.elementary (finds p) ![x]).mpr
  have old := (a.code (j x)).mpr ⟨x,rfl⟩
  refine ⟨w,old,?_⟩
  have eq : (fun i : Fin 1 => (w :> j ∘ ![x]) (i.castLE (Nat.le_succ 1))) = ![w] := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  exact (Semiformula.eval_castLE (b₂ := (w :> j ∘ ![x])) (f := Empty.elim) (Nat.le_succ 1) p).mpr
    (by rw [eq]; exact h)

end CodedPair
open CodedPair

def reflectingSet (ps : List SetTheorySentence) (ts : List Test) : SetTheorySentence :=
  ∀¹ (finds (witness ps ts))

theorem reflectingSet_pair (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) : PairConsequence (reflectingSet ps ts) := by
  intro U W _ _ _ _ _ _ j w a
  have h : W ⊧/![w] (witness ps ts) :=
    ⟨a.closed_at,a.fragment_at ps base,a.reflects_at ts⟩
  have eq : (U↓[ℒₛₑₜ] ⊧ reflectingSet ps ts) ↔ (W↓[ℒₛₑₜ] ⊧ reflectingSet ps ts) := by
    simpa [Matrix.empty_eq] using a.elementary (reflectingSet ps ts) ![]
  exact eq.mp fun x => a.finds_at _ h x

theorem f_implies_reflecting_set_reflection (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection {reflectingSet ps ts} := by
  refine f_implies_extension_reflection _ ?_
  intro σ h
  rw [Finset.mem_singleton.mp h]
  exact reflectingSet_pair ps ts base

end Cardinals.Triples
end
