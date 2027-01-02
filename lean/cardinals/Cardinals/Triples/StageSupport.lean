module

public import Cardinals.Triples.SecondTower

/-! A single formula for a tower of supports. The first coordinate ranges
over set ordinals, independently of the code recursion in arithmetic. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.StageSupport
open Iteration
set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {n k a : V} (P : SetTheorySemisentence 2) (T : SetTheorySemisentence 1)

def Supports (R : V) :=
  ∀ l x d : V, ⟨l,⟨x,d⟩ₖ⟩ₖ ∈ R → (V ⊧/![x,x] P) ∧
    (∀ m ∈ l, ⟨m,⟨x,x⟩ₖ⟩ₖ ∈ R) ∧
    ∀ b ∈ d, ∀ C : V, (V ⊧/![C] T) → Club x C →
      ∃ y ∈ C, b ∈ y ∧ ⟨l,⟨y,b⟩ₖ⟩ₖ ∈ R

def Tower (n k a : V) := ∃ R : V, ⟨n,⟨k,a⟩ₖ⟩ₖ ∈ R ∧ Supports P T R

def towerDef : SetTheorySemisentence 3 :=
  f“n k a. ∃ R, !kpair.dfn n (!kpair.dfn k a) ∈ R ∧
    ∀ l x d, !kpair.dfn l (!kpair.dfn x d) ∈ R → !P x x ∧
      (∀ m ∈ l, !kpair.dfn m (!kpair.dfn x x) ∈ R) ∧
      ∀ b ∈ d, ∀ C, !T C → !Club.dfn x C →
        ∃ y ∈ C, b ∈ y ∧ !kpair.dfn l (!kpair.dfn y b) ∈ R”

@[simp] theorem tower_iff (n k a : V) :
    (V ⊧/![n,k,a] (towerDef P T)) ↔ Tower P T n k a := by
  simp [towerDef,Tower,Supports]

instance tower_defined : ℒₛₑₜ-relation₃[V] (Tower P T) via (towerDef P T) :=
  ⟨fun v => by rw [Matrix.fun_eq_vec_three v]; exact tower_iff P T (v 0) (v 1) (v 2)⟩

instance tower_definable : ℒₛₑₜ-relation₃[V] (Tower P T) :=
  (tower_defined P T).to_definable

theorem split (h : Tower P T n k a) :
    (V ⊧/![k,k] P) ∧ (∀ m ∈ n, Tower P T m k k) ∧
    ∀ b ∈ a, ∀ C : V, (V ⊧/![C] T) → Club k C →
      ∃ y ∈ C, b ∈ y ∧ Tower P T n y b := by
  obtain ⟨R,p,s⟩ := h
  obtain ⟨base,lower,step⟩ := s _ _ _ p
  refine ⟨base,fun m hm => ⟨R,lower m hm,s⟩,fun b hb C c club => ?_⟩
  obtain ⟨y,hy,byy,t⟩ := step b hb C c club
  exact ⟨y,hy,byy,R,t,s⟩

/-- Reassemble all subtrees at once by Separation. A vertical move
resets the last coordinate, so both spatial slots use the same bound. -/
theorem assemble [IsOrdinal n] [IsOrdinal k] (ak : a ∈ succ k)
    (base : V ⊧/![k,k] P) (lower : ∀ m ∈ n, Tower P T m k k)
    (step : ∀ b ∈ a, ∀ C : V, (V ⊧/![C] T) → Club k C →
      ∃ y ∈ C, b ∈ y ∧ Tower P T n y b) :
    Tower P T n k a := by
  have on' : IsOrdinal (succ n) := inferInstance
  have ok' : IsOrdinal (succ k) := inferInstance
  obtain ⟨S,mem⟩ := separation_exists (succ n ×ˢ (succ k ×ˢ succ k))
    (fun z => ∃ l x d, z = ⟨l,⟨x,d⟩ₖ⟩ₖ ∧ Tower P T l x d) (by definability)
  let R : V := insert ⟨n,⟨k,a⟩ₖ⟩ₖ S
  have load (l x d : V) (hl : l ∈ succ n) (hx : x ∈ succ k) (hd : d ∈ succ k)
      (t : Tower P T l x d) : ⟨l,⟨x,d⟩ₖ⟩ₖ ∈ R :=
    mem_insert.mpr (.inr ((mem _).mpr
      ⟨kpair_mem_iff.mpr ⟨hl,kpair_mem_iff.mpr ⟨hx,hd⟩⟩,l,x,d,rfl,t⟩))
  refine ⟨R,mem_insert.mpr (.inl rfl),?_⟩
  intro l x d pair
  have info : (l ∈ succ n ∧ x ∈ succ k ∧ d ∈ succ k) ∧
      (V ⊧/![x,x] P) ∧ (∀ m ∈ l, Tower P T m x x) ∧
      ∀ b ∈ d, ∀ C : V, (V ⊧/![C] T) → Club x C → ∃ y ∈ C, b ∈ y ∧ Tower P T l y b := by
    rcases mem_insert.mp pair with eq | rest
    · obtain ⟨rfl,e⟩ := kpair_iff.mp eq
      obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
      exact ⟨⟨mem_succ_self _,mem_succ_self _,ak⟩,base,lower,step⟩
    obtain ⟨bd,u,v,w,eq,t⟩ := (mem _).mp rest
    obtain ⟨rfl,e⟩ := kpair_iff.mp eq
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    rw [kpair_mem_iff,kpair_mem_iff] at bd
    exact ⟨bd,split P T t⟩
  obtain ⟨⟨hl,hx,hd⟩,good,prev,move⟩ := info
  refine ⟨good,fun m hm => load m x x (on'.transitive _ hl _ hm) hx hx (prev m hm),?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,t⟩ := move b hb C c club
  exact ⟨y,hy,byy,load l y b hl (ok'.transitive _ hx _ (club.1 y hy))
    (ok'.transitive _ hd _ hb) t⟩

/-- The horizontal section of a successor support witnesses a single
application of the binary constructor with the old diagonal as base. -/
theorem slice [IsOrdinal k] (h : Tower P T (succ n) k k) :
    ∃ S : V, ⟨k,k⟩ₖ ∈ S ∧ ∀ x d : V, ⟨x,d⟩ₖ ∈ S →
      Tower P T n x x ∧ ∀ b ∈ d, ∀ C : V, (V ⊧/![C] T) → Club x C →
        ∃ y ∈ C, b ∈ y ∧ ⟨y,b⟩ₖ ∈ S := by
  obtain ⟨R,p,s⟩ := h
  obtain ⟨S,mem⟩ := separation_exists (succ k ×ˢ succ k)
    (fun z => ⟨succ n,z⟩ₖ ∈ R) (by definability)
  have os : IsOrdinal (succ k) := inferInstance
  refine ⟨S,(mem _).mpr ⟨kpair_mem_iff.mpr ⟨mem_succ_self _,mem_succ_self _⟩,p⟩,?_⟩
  intro x d q
  obtain ⟨bnd,seen⟩ := (mem _).mp q
  obtain ⟨hx,hd⟩ := kpair_mem_iff.mp bnd
  obtain ⟨_,prev,move⟩ := s _ _ _ seen
  refine ⟨⟨R,prev n (mem_succ_self n),s⟩,?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,t⟩ := move _ hb C c club
  exact ⟨y,hy,byy,(mem _).mpr ⟨kpair_mem_iff.mpr
    ⟨os.transitive _ hx _ (club.1 y hy),os.transitive _ hd _ hb⟩,t⟩⟩

theorem ordinal_induction (Q : V → Prop) (defQ : ℒₛₑₜ-predicate Q)
    (step : ∀ x : V, IsOrdinal x → (∀ y ∈ x, Q y) → Q x) (x : V) (ox : IsOrdinal x) :
    Q x := by
  obtain ⟨B,mem⟩ := separation_exists (succ x) (fun y => ¬Q y) (by definability)
  by_contra fail
  have : IsNonempty B := ⟨x,(mem _).mpr ⟨mem_succ_self _,fail⟩⟩
  obtain ⟨y,hy,minimal⟩ := foundation B
  obtain ⟨lt,no⟩ := (mem _).mp hy
  have os : IsOrdinal (succ x) := inferInstance
  apply no
  apply step y (IsOrdinal.of_mem lt)
  intro z hz
  exact not_not.mp fun bad => minimal z ((mem _).mpr ⟨os.transitive _ lt _ hz,bad⟩) hz

end Cardinals.Triples.StageSupport
end
