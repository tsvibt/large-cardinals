module

public import Cardinals.FourthMark.HeaderGame

/-! Closed projections on bit streams. The auxiliary real records growth heights
as well as membership bits. -/

@[expose] public section
namespace Cardinals.FourthMark

namespace DST

/-- Closure under adherent points in Cantor space × Baire space.
Simultaneous initial segments form a neighborhood basis. -/
def Closed (R : (ℕ → Bool) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ x w, (∀ n : ℕ, ∃ y v, R y v ∧ ∀ i ≤ n, y i = x i ∧ v i = w i) → R x w

/-- Boldface analytic, by closed projection. -/
def Analytic (P : (ℕ → Bool) → Prop) : Prop :=
  ∃ R, Closed R ∧ ∀ x, P x ↔ ∃ w, R x w

def Coanalytic (P : (ℕ → Bool) → Prop) : Prop :=
  Analytic (fun x => ¬ P x)

theorem analytic_const (p : Prop) : Analytic (fun _ => p) := by
  refine ⟨fun _ _ => p, fun _ _ h => ?_, fun _ => ⟨fun hp => ⟨fun _ => 0,hp⟩,
    fun ⟨_,hp⟩ => hp⟩⟩
  obtain ⟨_,_,hp,_⟩ := h 0
  exact hp

end DST

/-- Read the alternating play as all of its finite projections. Bit zero is A's. -/
def readPlay (x : Moves) : Path := fun _ s i => x (turn s i.val - 1)

/-- Interleave the plan's moves and the free moves in chronological order. -/
def Plan.stream {s : Bool} (σ : Plan s) (u : Moves) : Moves :=
  fun i => if decide (i % 2 = 1) = s then σ.play u (i/2) else u (i/2)

theorem Plan.read_stream {s : Bool} (σ : Plan s) (u : Moves) :
    readPlay (σ.stream u) = σ.outcome u := by
  funext h t i
  have div : (turn t i.val - 1) / 2 = i.val := by unfold turn; split <;> omega
  have bit : decide ((turn t i.val - 1) % 2 = 1) = t := by
    cases t <;> simp [turn]
  simp only [readPlay,stream,div,bit,outcome]

namespace PrefixTests

def decode (w : ℕ → ℕ) : Trace :=
  fun h => (Finset.range (h+1)).filter fun i => w (2*i) = 1

def encode (T : Trace) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (if i/2 ∈ T (i/2) then 1 else 0) else g (i/2)

variable (C : PrefixTests) {x : Moves} {T : Trace}

theorem Branch.decode_encode (b : C.Branch (readPlay x) T) (g : ℕ → ℕ) :
    decode (encode T g) = T := by
  funext h
  ext i
  simp only [decode,Finset.mem_filter,Finset.mem_range]
  simp only [encode,
    show 2*i % 2 = 0 by omega, show 2*i / 2 = i by omega, ite_true]
  constructor
  · rintro ⟨lt,e⟩
    have mem : i ∈ T i := by split at e <;> first | assumption | contradiction
    rw [← b.2.1 i h (Nat.le_of_lt_succ lt)] at mem
    exact (Finset.mem_filter.mp mem).1
  · intro mem
    have small : i ≤ h := (Finset.mem_filter.mp
      (show i ∈ through (T h) h by rwa [b.2.1 h h le_rfl])).2
    have diag : i ∈ T i := by
      rw [← b.2.1 i h small]
      exact Finset.mem_filter.mpr ⟨mem,le_rfl⟩
    exact ⟨Nat.lt_succ_of_le small,ite_eq_left diag⟩

def Certificate (H : Finset ℕ) (j : ℕ) (x : Moves) (w : ℕ → ℕ) : Prop :=
  C.Branch (readPlay x) (decode w) ∧ decode w j = H ∧
  ∀ a, a < (decode w (w (2*a+1))).card

variable (H : Finset ℕ) (j : ℕ)

theorem certificate_closed : DST.Closed (C.Certificate H j) := by
  intro x w near
  have approx (n : ℕ) : ∃ y v, C.Certificate H j y v ∧
      ∀ i ≤ n, readPlay y i = readPlay x i ∧ decode v i = decode w i ∧ v i = w i := by
    obtain ⟨y,v,hv,e⟩ := near (2*n+2)
    refine ⟨y,v,hv,fun i hi => ⟨?_,?_,(e i (by omega)).2⟩⟩
    · funext s r
      exact (e _ (show turn s r.val - 1 ≤ 2*n+2 by unfold turn; split <;> omega)).1
    · ext r
      simp only [decode,Finset.mem_filter,Finset.mem_range]
      by_cases hr : r < i+1
      · rw [(e (2*r) (by omega)).2]
      simp [hr]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro h
    obtain ⟨y,v,hv,e⟩ := approx h
    exact C.local_test h _ _ _ _ (fun i hi => ⟨(e i hi).1,(e i hi).2.1⟩) (hv.1.1 h)
  · intro i l le
    obtain ⟨y,v,hv,e⟩ := approx l
    rw [← (e l le_rfl).2.1,← (e i le).2.1]
    exact hv.1.2.1 i l le
  · obtain ⟨y,v,hv,e⟩ := approx 0
    exact (e 0 le_rfl).2.1.symm.trans hv.1.2.2
  · obtain ⟨y,v,hv,e⟩ := approx j
    exact (e j le_rfl).2.1.symm.trans hv.2.1
  · intro a
    obtain ⟨y,v,hv,e⟩ := approx (max (2*a+1) (w (2*a+1)))
    have ha := hv.2.2 a
    rw [(e _ (le_max_left _ _)).2.2,(e _ (le_max_right _ _)).2.1] at ha
    exact ha

theorem certificate_iff :
    (∃ T, C.Branch (readPlay x) T ∧ Grows T ∧ T j = H) ↔ ∃ w, C.Certificate H j x w := by
  constructor
  · rintro ⟨T,b,g,e⟩
    let f := fun a => Classical.choose (g a)
    refine ⟨encode T f,?_⟩
    unfold Certificate
    rw [Branch.decode_encode C b]
    refine ⟨b,e,fun a => ?_⟩
    have eq : encode T f (2*a+1) = f a := by
      simp [encode,show (2*a+1)/2 = a by omega]
    rw [eq]
    exact Classical.choose_spec (g a)
  · rintro ⟨w,b,e,g⟩
    exact ⟨decode w,b,fun a => ⟨_,g a⟩,e⟩

theorem appears_analytic (k : ℕ) :
    DST.Analytic (fun x => C.Appears k (readPlay x) H j) := by
  by_cases legal : H ∈ columns k j ∧ H.card = 4 ∧ Mark 4 H j
  · refine ⟨_,C.certificate_closed H j,fun x => ?_⟩
    rw [← C.certificate_iff]
    exact ⟨fun h => h.2.2.2,fun h => ⟨legal.1,legal.2.1,legal.2.2,h⟩⟩
  have eq : (fun x => C.Appears k (readPlay x) H j) = (fun _ => False) := by
    funext x
    exact propext ⟨fun h => legal ⟨h.1,h.2.1,h.2.2.1⟩,False.elim⟩
  rw [eq]
  exact DST.analytic_const _

end PrefixTests
end Cardinals.FourthMark
