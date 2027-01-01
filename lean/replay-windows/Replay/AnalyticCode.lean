module
public import Replay.Projection
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! A closed Baire witness for the starting projection. Use convergence
on each finite observation so a reindexing of the witness tape need not
be synchronous. The number of auxiliary tracks is itself observable. -/
set_option autoImplicit false
namespace Replay.Hom.Code
open Filter

abbrev Tape := ℕ → ℕ
abbrev Test := Stream → Stream → List Stream → Tape → Prop

def Converges (u : ℕ → Tape) (v : Tape) : Prop :=
  ∀ j, ∀ᶠ i in atTop, u i j = v j

def Tracks (s : ℕ → List Stream) (t : List Stream) : Prop :=
  ∀ k, ∀ᶠ i in atTop,
    (s i).map (fun z => initial z k) = t.map (fun z => initial z k)

def Bits (s : ℕ → Stream) (t : Stream) : Prop :=
  ∀ k, ∀ᶠ i in atTop, initial (s i) k = initial t k

def Closed (C : Test) : Prop :=
  ∀ (x y : ℕ → Stream) (z : ℕ → List Stream) (u : ℕ → Tape) a b c v,
    Bits x a → Bits y b → Tracks z c → Converges u v →
    (∀ᶠ i in atTop, C (x i) (y i) (z i) (u i)) → C a b c v

def Analytic (P : Predicate) : Prop :=
  ∃ C : Test, Closed C ∧ ∀ x y z, P x y z ↔ ∃ u, C x y z u

variable {P : Predicate} {F : ℕ → Predicate}

theorem cylinder (k : ℕ) (B : Word k → Word k → List (Word k) → Prop) :
    Analytic fun x y z => B (initial x k) (initial y k) (z.map fun r => initial r k) := by
  refine ⟨fun x y z _ => B (initial x k) (initial y k) (z.map fun r => initial r k),?_,?_⟩
  · intro x y z u a b c v hx hy hz _ h
    obtain ⟨i,hi,ex,ey,ez⟩ := (h.and ((hx k).and ((hy k).and (hz k)))).exists
    rw [← ex, ← ey, ← ez]
    exact hi
  exact fun _ _ _ => ⟨fun h => ⟨fun _ => 0,h⟩,fun ⟨_,h⟩ => h⟩

def tail (u : Tape) : Tape := fun i => u (i+1)

def push (j : ℕ) (u : Tape) : Tape
  | 0 => j
  | i+1 => u i

theorem union (h : ∀ j, Analytic (F j)) : Analytic fun x y z => ∃ j, F j x y z := by
  unfold Analytic at h
  obtain ⟨C,hC⟩ := Classical.skolem.mp h
  refine ⟨fun x y z u => C (u 0) x y z (tail u),?_,?_⟩
  · intro x y z u a b c v hx hy hz hu hs
    apply (hC (v 0)).1 x y z (fun i => tail (u i)) a b c (tail v) hx hy hz
      (fun j => hu (j+1))
    exact (hs.and (hu 0)).mono fun i hi => by rw [← hi.2]; exact hi.1
  intro x y z
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨u,hu⟩ := ((hC j).2 x y z).mp hj
    exact ⟨push j u,hu⟩
  exact fun ⟨u,hu⟩ => ⟨u 0,((hC (u 0)).2 x y z).mpr ⟨tail u,hu⟩⟩

def column (u : Tape) (j : ℕ) : Tape := fun i => u (Nat.pair j i)
def pack (w : ℕ → Tape) : Tape := fun i => w i.unpair.1 i.unpair.2

theorem unpack (w : ℕ → Tape) (j : ℕ) : column (pack w) j = w j := by
  funext i
  simp only [column,pack,Nat.unpair_pair]

theorem inter (h : ∀ j, Analytic (F j)) : Analytic fun x y z => ∀ j, F j x y z := by
  unfold Analytic at h
  obtain ⟨C,hC⟩ := Classical.skolem.mp h
  refine ⟨fun x y z u => ∀ j, C j x y z (column u j),?_,?_⟩
  · intro x y z u a b c v hx hy hz hu hs j
    exact (hC j).1 x y z (fun i => column (u i) j) a b c (column v j) hx hy hz
      (fun k => hu (Nat.pair j k)) (hs.mono fun _ hi => hi j)
  intro x y z
  constructor
  · intro hf
    obtain ⟨w,hw⟩ := Classical.skolem.mp (fun j => ((hC j).2 x y z).mp (hf j))
    exact ⟨pack w,fun j => by rw [unpack]; exact hw j⟩
  exact fun ⟨u,hu⟩ j => ((hC j).2 x y z).mpr ⟨column u j,hu j⟩

/-- Simultaneous construction for a Borel code and its complement. -/
theorem both (h : BorelBase P) : Analytic P ∧ Analytic (fun x y z => ¬P x y z) := by
  induction h with
  | cylinder k B => exact ⟨cylinder k B,cylinder k (fun x y z => ¬B x y z)⟩
  | neg _ ih =>
    exact ⟨ih.2,by simpa only [not_not] using ih.1⟩
  | union F _ ih =>
    refine ⟨union (F := F) (fun j => (ih j).1),?_⟩
    simpa only [not_exists] using
      (inter (F := fun j x y z => ¬F j x y z) fun j => (ih j).2)

def read (u : Tape) : Stream := fun i => decide (u i = 1)
def write (s : Stream) : Tape := fun i => if s i then 1 else 0

theorem read_write (s : Stream) : read (write s) = s := by
  funext i
  cases h : s i <;> simp [read,write,h]

theorem read_limit {u : ℕ → Tape} {v : Tape} (h : Converges u v) :
    Bits (fun i => read (u i)) (read v) := by
  intro k
  have e : ∀ᶠ i in atTop, ∀ j : Fin k, u i j.val = v j.val :=
    eventually_all.mpr fun j => h j.val
  exact e.mono fun i hi => funext fun j => by simp only [initial,read,hi j]

theorem extra {z : ℕ → List Stream} {c : List Stream} {x : ℕ → Stream} {a : Stream}
    (hz : Tracks z c) (hx : Bits x a) : Tracks (fun i => z i ++ [x i]) (c ++ [a]) := by
  intro k
  apply ((hz k).and (hx k)).mono
  rintro i ⟨hi,hj⟩
  simp only [List.map_append,List.map_cons,List.map_nil,hi,hj]

def project (P : Predicate) : Predicate := fun x y z => ∃ r, P x y (z ++ [r])

theorem projection (h : Analytic P) : Analytic (project P) := by
  obtain ⟨C,hc,e⟩ := h
  refine ⟨fun x y z u => C x y (z ++ [read (column u 0)]) (column u 1),?_,?_⟩
  · intro x y z u a b c v hx hy hz hu hs
    have hu0 : Converges (fun i => column (u i) 0) (column v 0) :=
      fun k => hu (Nat.pair 0 k)
    exact hc x y (fun i => z i ++ [read (column (u i) 0)]) (fun i => column (u i) 1)
      a b (c ++ [read (column v 0)]) (column v 1) hx hy (extra hz (read_limit hu0))
      (fun k => hu (Nat.pair 1 k)) hs
  intro x y z
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨v,hv⟩ := (e _ _ _).mp hr
    let w : ℕ → Tape := fun j => if j = 0 then write r else v
    refine ⟨pack w,?_⟩
    change C x y (z ++ [read (column (pack w) 0)]) (column (pack w) 1)
    rw [unpack,unpack]
    change C x y (z ++ [read (write r)]) v
    rwa [read_write]
  exact fun ⟨u,hu⟩ => ⟨read (column u 0),(e _ _ _).mpr ⟨column u 1,hu⟩⟩

end Replay.Hom.Code
