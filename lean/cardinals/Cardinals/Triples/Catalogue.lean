module

public import Cardinals.Triples.OrdinalRun

/-! Choose the first missing output of operations on earlier parts of
an ordinal enumeration. Only Separation is needed for this step. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Catalogue
open OrdinalRun
set_option maxHeartbeats 4000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- An instruction receives a prefix, two indices and an operation number.
All three indices are below the length of the prefix. -/
abbrev Program := SetTheorySemisentence 5

def Deterministic (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (P : Program) :=
  ∀ f : V, Seq f → ∀ b ∈ lh f, ∀ c ∈ lh f, ∀ d ∈ lh f, ∃! x, V ⊧/![f,b,c,d,x] P

def Before (a b c d i j k l : V) :=
  a ∈ i ∨ (a = i ∧ (b ∈ j ∨ (b = j ∧ (c ∈ k ∨ (c = k ∧ d ∈ l)))))

def Pending (P : Program) (f a b c d x : V) :=
  a ∈ lh f ∧ b ∈ a ∧ c ∈ a ∧ d ∈ a ∧ (V ⊧/![f ↾ a,b,c,d,x] P) ∧ x ∉ range f

def First (P : Program) (f x : V) :=
  ∃ a b c d, Pending P f a b c d x ∧
    ∀ i j k l z, Pending P f i j k l z → ¬Before i j k l a b c d

def Next (P : Program) (f x : V) :=
  First P f x ∨ ((¬∃ a b c d y, Pending P f a b c d y) ∧ x = range f)

def pend (P : Program) : SetTheorySemisentence 6 :=
  “f a b c d x. (∃ l, !lh.dfn l f ∧ a ∈ l) ∧ b ∈ a ∧ c ∈ a ∧ d ∈ a ∧
    (∃ g, !restrict.dfn g f a ∧ !P g b c d x) ∧ ¬ (∃ r, !range.dfn r f ∧ x ∈ r)”

def step (P : Program) : SetTheorySemisentence 2 :=
  “f x. (∃ a b c d, !(pend P) f a b c d x ∧
      ∀ i j k l z, !(pend P) f i j k l z →
        ¬ (i ∈ a ∨ (i = a ∧ (j ∈ b ∨ (j = b ∧ (k ∈ c ∨ (k = c ∧ l ∈ d))))))) ∨
    ((¬ ∃ a b c d y, !(pend P) f a b c d y) ∧ !range.dfn x f)”

@[simp] theorem pend_iff (P : Program) (f a b c d x : V) :
    (V ⊧/![f,a,b,c,d,x] (pend P)) ↔ Pending P f a b c d x := by
  simp [pend, Pending, ← imp_iff_not_or]

@[simp] theorem step_iff (P : Program) (f x : V) :
    (V ⊧/![f,x] (step P)) ↔ Next P f x := by
  simp [step, Next, First, Before, ← imp_iff_not_or]

variable {P : Program} {f x y : V}

theorem Next.fresh (h : Next P f x) : x ∉ range f := by
  rcases h with ⟨_,_,_,_,p,_⟩ | ⟨_,rfl⟩
  · exact p.2.2.2.2.2
  exact mem_irrefl _

theorem functional (det : Deterministic V P) : Functional V (step P) := by
  intro f sf x y u v
  rw [step_iff] at u v
  rcases u with ⟨a,b,c,d,h,first⟩ | ⟨no,rfl⟩ <;>
    rcases v with ⟨i,j,k,l,g,least⟩ | ⟨none,rfl⟩
  · have one := first i j k l y g
    have two := least a b c d x h
    obtain ⟨ha,hb,hc,hd,hx,_⟩ := h
    obtain ⟨hi,hj,hk,hl,hy,_⟩ := g
    have ai : a = i := ((isOrdinal_lh f).trichotomy a ha i hi).resolve_left
      (fun e => two (.inl e)) |>.resolve_right (fun e => one (.inl e))
    subst a
    have oi := Seq.isOrdinal_of_mem_lh hi
    have bj : b = j := (oi.trichotomy b hb j hj).resolve_left
      (fun e => two (.inr ⟨rfl,.inl e⟩)) |>.resolve_right (fun e => one (.inr ⟨rfl,.inl e⟩))
    subst b
    have ck : c = k := (oi.trichotomy c hc k hk).resolve_left
      (fun e => two (.inr ⟨rfl,.inr ⟨rfl,.inl e⟩⟩)) |>.resolve_right
        (fun e => one (.inr ⟨rfl,.inr ⟨rfl,.inl e⟩⟩))
    subst c
    have dl : d = l := (oi.trichotomy d hd l hl).resolve_left
      (fun e => two (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩)) |>.resolve_right
        (fun e => one (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩))
    subst d
    rw [← lh_before sf hi] at hj hk hl
    exact (det _ (seq_before sf hi) _ hj _ hk _ hl).unique hx hy
  · exact (none ⟨a,b,c,d,x,h⟩).elim
  · exact (no ⟨i,j,k,l,y,g⟩).elim
  · rfl

instance pending_def (P : Program) (f : V) : ℒₛₑₜ-relation₅ (Pending P f) := by
  use (Rew.embSubsts ![&f,#0,#1,#2,#3,#4]) ▹ pend P
  intro v
  simp [Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]

theorem minimal (A : V) (R : V → Prop) (d : ℒₛₑₜ-predicate R)
    (e : ∃ x ∈ A, R x) : ∃ x ∈ A, R x ∧ ∀ y ∈ A, R y → y ∉ x := by
  obtain ⟨B,m⟩ := separation_exists A R d
  obtain ⟨x,hx,ok⟩ := e
  have : IsNonempty B := ⟨x,(m x).mpr ⟨hx,ok⟩⟩
  obtain ⟨b,hb,first⟩ := foundation B
  exact ⟨b,((m _).mp hb).1,((m _).mp hb).2,fun y hy hr => first y ((m y).mpr ⟨hy,hr⟩)⟩

theorem total (P : Program) : Total V (step P) := by
  intro f _
  by_cases ex : ∃ a b c d x, Pending P f a b c d x
  · obtain ⟨a,b,c,d,x,h⟩ := ex
    obtain ⟨i,_,⟨j,k,l,y,p⟩,mi⟩ := minimal (lh f) (fun i => ∃ j k l y, Pending P f i j k l y)
      (by
        let φ : SetTheorySemisentence 2 := “a f. ∃ j k l y, !(pend P) f a j k l y”
        use (Rew.embSubsts ![#0,&f]) ▹ φ
        intro v
        simp [Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
        simp [φ]) ⟨a,h.1,b,c,d,x,h⟩
    obtain ⟨j,_,⟨k,l,y,q⟩,mj⟩ := minimal i (fun j => ∃ k l y, Pending P f i j k l y)
      (by
        let φ : SetTheorySemisentence 3 := “a i f. ∃ k l y, !(pend P) f i a k l y”
        use (Rew.embSubsts ![#0,&i,&f]) ▹ φ
        intro v
        simp [Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
        simp [φ]) ⟨j,p.2.1,k,l,y,p⟩
    obtain ⟨k,_,⟨l,y,r⟩,mk⟩ := minimal i (fun k => ∃ l y, Pending P f i j k l y)
      (by
        let φ : SetTheorySemisentence 4 := “a i j f. ∃ l y, !(pend P) f i j a l y”
        use (Rew.embSubsts ![#0,&i,&j,&f]) ▹ φ
        intro v
        simp [Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
        simp [φ]) ⟨k,q.2.2.1,l,y,q⟩
    obtain ⟨l,_,⟨y,s⟩,ml⟩ := minimal i (fun l => ∃ y, Pending P f i j k l y)
      (by
        let φ : SetTheorySemisentence 5 := “a i j k f. ∃ y, !(pend P) f i j k a y”
        use (Rew.embSubsts ![#0,&i,&j,&k,&f]) ▹ φ
        intro v
        simp [Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
        simp [φ]) ⟨l,r.2.2.2.1,y,r⟩
    refine ⟨y,(step_iff _ _ _).mpr (.inl ⟨i,j,k,l,s,?_⟩)⟩
    rintro a b c d z u (lt|⟨rfl,lt|⟨rfl,lt|⟨rfl,lt⟩⟩⟩)
    · exact mi _ u.1 ⟨_,_,_,_,u⟩ lt
    · exact mj _ u.2.1 ⟨_,_,_,u⟩ lt
    · exact mk _ u.2.2.1 ⟨_,_,u⟩ lt
    exact ml _ u.2.2.2.1 ⟨_,u⟩ lt
  exact ⟨_,(step_iff _ _ _).mpr (.inr ⟨ex,rfl⟩)⟩

end Cardinals.Triples.Catalogue
end
