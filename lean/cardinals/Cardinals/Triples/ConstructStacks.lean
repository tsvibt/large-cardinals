module

public import Cardinals.Triples.ConstructInternal

/-!
# Arithmetic stacks and projection graphs at internal depths
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

variable {α : Type} [SetStructure α] {E : V → V → Prop} {L : V → Prop}
variable [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {G H : V → V → V → Prop} {A t : V}

namespace Stack
open Construct
local notation "C" => Construct.Member (V := α) operations
variable (W : Matrix.Presentation E L α)
local notation "J" => domain W C

def pairTest : SetTheorySemisentence 3 := f“x y z. x = !kpair.dfn y z”
def edgeTest : SetTheorySemisentence 3 := f“x y z. !kpair.dfn x y ∈ z”

def Room (B : V) := (⌜pairTest⌝ : V)+3 ≤ B ∧ (⌜edgeTest⌝ : V)+3 ≤ B

def test (G : V → V → V → Prop) (φ : SetTheorySemisentence 3) (x y z : V) :=
  G ⌜φ⌝ 3 (prepend x (prepend y (prepend z 0)))

omit [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem test_read (sat : Truth B E G L) (φ : SetTheorySemisentence 3)
    (cost : (⌜φ⌝ : V)+3 ≤ B) (hx : L x) (hy : L y) (hz : L z) :
    test G φ x y z ↔ α ⊧/![W.obj x hx,W.obj y hy,W.obj z hz] φ := by
  have h := sat.read_standard φ (((one W hz 0).push hy).push hx) (by norm_num; exact cost)
  rw [show ((3 : ℕ) : V) = 3 by norm_num] at h
  exact h

/-- The path p contains the successive tails of a nested pair. The entry
at n can be any ambient object. A contains the heads and the free block. -/
structure Row (n I A p : V) : Prop where
  args : Matrix.Allowed J A
  path : Matrix.Allowed L p
  free : ∀ i, zget A (i+n) = zget I i
  step : ∀ i < n, W.obj _ (path i) =
    ⟨W.obj _ (args i).choose,W.obj _ (path (i+1))⟩ₖ

variable {W}

def Row.input (h : Row W n I A p) := W.obj _ (h.path 0)
def Row.valAt (h : Row W n I A p) (i : V) := W.obj _ (h.args i).choose
def Row.tailAt (h : Row W n I A p) (i : V) := W.obj _ (h.path i)

theorem Row.push (h : Row W n I A p) (hy : J y) :
    ∃ q, ∃ g : Row W (n+1) I (prepend y A) q, g.input = ⟨W.obj y hy.choose,h.input⟩ₖ := by
  obtain ⟨x,hx,eq⟩ := W.onto ⟨W.obj y hy.choose,h.input⟩ₖ
  have path := h.path.push hx
  have args := h.args.push hy
  have first : W.obj _ (path 0) = ⟨W.obj y hy.choose,h.input⟩ₖ := by
    simpa only [hd_addr] using eq
  refine ⟨_,⟨args,path,fun i => by rw [← add_assoc,tl_addr,h.free],?_⟩,first⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [first]
    simp only [hd_addr,tl_addr,Row.input]
  simpa only [tl_addr] using h.step i (by simpa using hi)

variable (W)

def Rows (I n A p : V) := Row W n I A p
theorem row_def (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (I : V) :
    ℒₒᵣ-relation₃ (Rows W I) := by
  change ℒₒᵣ-relation₃ (fun n A p => Row W n I A p)
  have eq : (fun n A p => Row W n I A p) = fun n A p =>
      Matrix.Allowed J A ∧ Matrix.Allowed L p ∧ (∀ i, zget A (i+n) = zget I i) ∧
      ∀ i < n, test G pairTest (zget p i) (zget A i) (zget p (i+1)) := by
    funext n A p
    apply propext
    have read (a : Matrix.Allowed J A) (b : Matrix.Allowed L p) (i : V) :=
      test_read W sat pairTest room.1 (b i) (a i).choose (b (i+1))
    constructor
    · intro h
      exact ⟨h.args,h.path,h.free,fun i hi => (read h.args h.path i).mpr
        (by simpa [pairTest] using h.step i hi)⟩
    rintro ⟨a,b,f,s⟩
    exact ⟨a,b,f,fun i hi => by simpa [pairTest] using (read a b i).mp (s i hi)⟩
  rw [eq]
  have := sat.defined
  unfold Matrix.Allowed test
  definability

/-- Track just on valid inputs. There is no decoding condition on the
other members of X. -/
def Tracked (n I : V) (X : α) (f : ∀ {A p}, Row W n I A p → α) :=
  ∃ r : α, C r ∧ ∀ A p (h : Row W n I A p), h.input ∈ X →
    ∀ v : α, ⟨h.input,v⟩ₖ ∈ r ↔ v = f h

variable {W}

theorem tail_graph (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (de : ℒₒᵣ-relation E) {X : α} (hx : C X)
    (n I : V) : ∀ i ≤ n, Tracked W n I X (fun h => h.tailAt i) := by
  obtain ⟨x,hx',rfl⟩ := W.onto X
  let Q := fun i => i ≤ n → Tracked W n I (W.obj x hx') (fun h => h.tailAt i)
  let R := fun i => i ≤ n → ∃ r, J r ∧ ∀ A p, Rows W I n A p →
    Profile.Member E (zget p 0) x → ∀ v, L v →
    (test G edgeTest (zget p 0) v r ↔ Related E v (zget p i))
  have eq : Q = R := by
    funext i
    apply propext
    apply imp_congr_right
    intro _
    constructor
    · rintro ⟨r,m,t⟩
      obtain ⟨r,hr,rfl⟩ := W.onto r
      refine ⟨r,⟨hr,m⟩,fun A p h a v hv => ?_⟩
      rw [test_read W sat _ room.2 (h.path 0) hv hr,← W.obj_eq (hx := hv) (hy := h.path i)]
      simpa [edgeTest,Row.input,Row.tailAt] using t A p h (W.obj_mem.mpr a) (W.obj v hv)
    rintro ⟨r,hr,t⟩
    refine ⟨_,hr.choose_spec,fun A p h a v => ?_⟩
    obtain ⟨v,hv,rfl⟩ := W.onto v
    have e := t A p h (W.obj_mem.mp a) v hv
    rw [test_read W sat _ room.2 (h.path 0) hv hr.choose,← W.obj_eq (hx := hv) (hy := h.path i)] at e
    simpa [edgeTest,Row.input,Row.tailAt] using e
  have dr : ℒₒᵣ-predicate Q := by
    rw [eq]
    have := row_def W sat room dl dj I
    have := member_def de
    have := related_def de
    have := sat.defined
    unfold R test
    definability
  have ad := adequate α
  refine Descent.induction dr ?_ ?_
  · intro _
    obtain ⟨r,m,t⟩ := ad.identity hx
    exact ⟨r,m,fun _ _ h a => t h.input a⟩
  intro i ih hi
  have lt := lt_iff_succ_le.mpr hi
  obtain ⟨r,m,t⟩ := ih lt.le
  refine ⟨_,operate (ad.tests _ rightOp_mem) m m ((rightOp_iff ..).mpr rfl),?_⟩
  intro A p h a v
  have e : h.tailAt i = ⟨h.valAt i,h.tailAt (i+1)⟩ₖ := h.step i lt
  simp [t A p h a,e]

theorem coordinate (sat : Truth B E G L) (room : Room B) (dl : ℒₒᵣ-predicate L)
    (dj : ℒₒᵣ-predicate J) (de : ℒₒᵣ-relation E) {X : α} (hx : C X)
    (ok : Matrix.Allowed J I) (n i : V) :
    Tracked W n I X (fun h => h.valAt i) := by
  have ad := adequate α
  rcases lt_or_ge i n with lt | ge
  · obtain ⟨r,m,t⟩ := tail_graph sat room dl dj de hx n I i lt.le
    refine ⟨_,operate (ad.tests _ leftOp_mem) m m ((leftOp_iff ..).mpr rfl),?_⟩
    intro A p h a v
    have e : h.tailAt i = ⟨h.valAt i,h.tailAt (i+1)⟩ₖ := h.step i lt
    simp [t A p h a,e]
  obtain ⟨j,rfl⟩ := le_iff_exists_add.mp ge
  rw [add_comm n j]
  obtain ⟨r,m,t⟩ := ad.constant hx (ok j).choose_spec
  refine ⟨r,m,fun A p h a v => (t h.input a v).trans ?_⟩
  have e : h.valAt (j+n) = W.obj _ (ok j).choose :=
    W.obj_eq.mpr (by rw [h.free]; exact W.obj_eq.mp (rfl : W.obj _ (ok j).choose = _))
  change v = W.obj _ (ok j).choose ↔ v = h.valAt (j+n)
  rw [e]

end Stack
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
