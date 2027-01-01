module
public import Replay.Bounded

@[expose] public section

/-! A presentation of finite proofs suitable for an arithmetic checker.
Zero is freely available and one is the distinguished contradiction.
Both premises may refer to the same earlier line. -/
set_option autoImplicit false
namespace Replay.Refutation

inductive Derives (r : ℕ → ℕ → ℕ → Prop) : ℕ → Prop where
  | zero : Derives r 0
  | step {a b c : ℕ} : Derives r a → Derives r b → r a b c → Derives r c

def Lines (r : ℕ → ℕ → ℕ → Prop) (xs : List ℕ) : Prop :=
  ∀ i, ∀ hi : i < xs.length, xs[i] = 0 ∨
    ∃ j k, ∃ hj : j < i, ∃ hk : k < i, r (xs[j]'(hj.trans hi)) (xs[k]'(hk.trans hi)) xs[i]

variable {r : ℕ → ℕ → ℕ → Prop} {xs : List ℕ} {x : ℕ}

theorem Lines.derive (h : Lines r xs) (hx : x ∈ xs) : Derives r x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  clear hx
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases h i hi with hz | ⟨j,k,hj,hk,step⟩
    · rw [hz]
      exact .zero
    exact .step (ih j hj (hj.trans hi)) (ih k hk (hk.trans hi)) step

private theorem Lines.push (h : Lines r xs)
    (hx : x = 0 ∨ ∃ a ∈ xs, ∃ b ∈ xs, r a b x) :
    Lines r (xs ++ [x]) := by
  intro i hi
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt]
    rcases h i lt with hz | ⟨j,k,hj,hk,step⟩
    · exact Or.inl hz
    refine Or.inr ⟨j,k,hj,hk,?_⟩
    rwa [List.getElem_append_left (hj.trans lt),List.getElem_append_left (hk.trans lt)]
  have eq : i = xs.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hi
    omega
  subst i
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  rcases hx with hz | ⟨a,ha,b,hb,step⟩
  · exact Or.inl hz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hb
  refine Or.inr ⟨j,k,hj,hk,?_⟩
  rwa [List.getElem_append_left hj,List.getElem_append_left hk]

/-- Build the proof below an arbitrary valid prefix. This keeps both
branches of a deduction available without renumbering earlier lines. -/
theorem Derives.emit (p : Derives r x) (h : Lines r xs) :
    ∃ ys, Lines r ys ∧ xs ⊆ ys ∧ x ∈ ys := by
  induction p generalizing xs with
  | zero =>
    exact ⟨xs ++ [0],h.push (x := 0) (.inl rfl),List.subset_append_left _ _,by simp⟩
  | @step a b c _ _ step ih jh =>
    obtain ⟨ys,hy,xy,ha⟩ := ih h
    obtain ⟨zs,hz,yz,hb⟩ := jh hy
    exact ⟨zs ++ [c],hz.push (.inr ⟨a,yz ha,b,hb,step⟩),
      (xy.trans yz).trans (List.subset_append_left _ _),by simp⟩

theorem derives_iff : Derives r x ↔ ∃ xs : List ℕ, Lines r xs ∧ x ∈ xs := by
  constructor
  · intro p
    obtain ⟨ys,h,_,hx⟩ := p.emit (xs := []) (by simp [Lines])
    exact ⟨ys,h,hx⟩
  rintro ⟨ys,h,hx⟩
  exact h.derive hx

theorem safe_iff : ¬ Derives r 1 ↔
    ∃ v : ℕ → Prop, v 0 ∧ ¬ v 1 ∧ ∀ a b c, v a → v b → r a b c → v c := by
  constructor
  · exact fun h => ⟨Derives r,.zero,h,fun _ _ _ => Derives.step⟩
  rintro ⟨v,h0,h1,hs⟩
  have sound {i} (p : Derives r i) : v i := by
    induction p with
    | zero => exact h0
    | step _ _ hr ih jh => exact hs _ _ _ ih jh hr
  exact fun p => h1 (sound p)

/-! Compare an external calculus with the numerical presentation.
Only steps whose inputs are zero or genuine codes need to be decoded.
A unary rule can use its premise twice. -/

variable {A : Type} {ax : A → Prop} {step : A → A → A → Prop}

inductive Proof (ax : A → Prop) (step : A → A → A → Prop) : A → Prop where
  | given {a} : ax a → Proof ax step a
  | apply {a b c} : Proof ax step a → Proof ax step b → step a b c → Proof ax step c

structure Coding (ax : A → Prop) (step : A → A → A → Prop) (r : ℕ → ℕ → ℕ → Prop) where
  code : A → ℕ
  nonzero : ∀ a, code a ≠ 0
  unique : Function.Injective code
  start : ∀ a, ax a → r 0 0 (code a)
  rule : ∀ a b c, step a b c → r (code a) (code b) (code c)
  read : ∀ i j k, (i = 0 ∨ ∃ a, code a = i) → (j = 0 ∨ ∃ b, code b = j) →
    r i j k → k = 0 ∨ (∃ c, code c = k ∧ ax c) ∨
      ∃ a b c, code a = i ∧ code b = j ∧ code c = k ∧ step a b c

namespace Coding

variable (C : Coding ax step r)

theorem encode {a : A} (p : Proof ax step a) : Derives r (C.code a) := by
  induction p with
  | given h => exact .step .zero .zero (C.start _ h)
  | apply _ _ h ih jh => exact .step ih jh (C.rule _ _ _ h)

theorem decode (p : Derives r x) : x = 0 ∨ ∃ a, C.code a = x ∧ Proof ax step a := by
  let valid := fun i => i = 0 ∨ ∃ a, C.code a = i ∧ Proof ax step a
  have shaped {i} (h : valid i) : i = 0 ∨ ∃ a, C.code a = i :=
    h.imp_right fun ⟨a,e,_⟩ => ⟨a,e⟩
  have recover {i a} (h : valid i) (e : C.code a = i) : Proof ax step a := by
    subst i
    rcases h with h | ⟨b,eq,hb⟩
    · exact (C.nonzero _ h).elim
    exact C.unique eq ▸ hb
  induction p with
  | zero => exact .inl rfl
  | step _ _ h ih jh =>
    rcases C.read _ _ _ (shaped ih) (shaped jh) h with hz | ⟨c,e,hc⟩ | ⟨a,b,c,ea,eb,ec,hs⟩
    · exact Or.inl hz
    · exact .inr ⟨c,e,.given hc⟩
    exact .inr ⟨c,ec,.apply (recover ih ea) (recover jh eb) hs⟩

theorem proof_iff (a : A) : Proof ax step a ↔ Derives r (C.code a) := by
  refine ⟨C.encode,fun p => ?_⟩
  obtain ⟨b,h,hb⟩ := (C.decode p).resolve_left (C.nonzero a)
  exact C.unique h ▸ hb

theorem contradiction_iff {bot : A} (e : C.code bot = 1) :
    Proof ax step bot ↔ ∃ xs : List ℕ, Lines r xs ∧ 1 ∈ xs := by
  rw [C.proof_iff,e,derives_iff]

end Coding
end Replay.Refutation
