module

public import Cardinals.Triples.Coherence
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-!
# The iterated ineffability scheme in the membership language

Two nested recursions compute families of subsets of κ. A round takes a family
as its continuation. A block takes the intersection over all internal lengths
of rounds. Both recursions run inside the membership model, including at
nonstandard indices. The external index i of an axiom selects the numeral i+1
in a fixed formula with one block variable.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.NaturalNumberRec

namespace Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Regularity is expressed by strict bounds on short sequences, which also
rules out bijections with smaller ordinals. The powerset test uses injections. -/
def Inaccessible (k : V) : Prop :=
  IsOrdinal k ∧ ω ∈ k ∧
  (∀ b ∈ k, ∀ f ∈ k ^ b, ∃ d ∈ k, ∀ i ∈ b, f ‘ i ∈ d) ∧
  (∀ b ∈ k, ∃ d ∈ k, CardLE (℘ b) d)

def Inaccessible.dfn : SetTheorySemisentence 1 :=
  f“k. !IsOrdinal.dfn k ∧ !isω ∈ k ∧
    (∀ b ∈ k, ∀ f ∈ !function.dfn k b, ∃ d ∈ k, ∀ i ∈ b, !value.dfn f i ∈ d) ∧
    (∀ b ∈ k, ∃ d ∈ k, !CardLE.dfn (!power.dfn b) d)”

instance Inaccessible.defined : ℒₛₑₜ-predicate[V] Inaccessible via Inaccessible.dfn :=
  ⟨fun _ => by simp [Inaccessible, dfn]⟩

def Cofinal (k C : V) : Prop :=
  ∀ i ∈ k, ∃ j ∈ k, i ∈ j ∧ j ∈ C

def Cofinal.dfn : SetTheorySemisentence 2 :=
  “k C. ∀ i ∈ k, ∃ j ∈ k, i ∈ j ∧ j ∈ C”

instance Cofinal.defined : ℒₛₑₜ-relation[V] Cofinal via Cofinal.dfn :=
  ⟨fun _ => by simp [Cofinal, dfn]⟩

/-- Closure is tested only at nonempty limit points. -/
def Club (k C : V) : Prop :=
  C ⊆ k ∧ Cofinal k C ∧ ∀ d ∈ k, IsNonempty d → Cofinal d C → d ∈ C

def Club.dfn : SetTheorySemisentence 2 :=
  “k C. C ⊆ k ∧ !Cofinal.dfn k C ∧
    ∀ d ∈ k, ¬ !isEmpty d → !Cofinal.dfn d C → d ∈ C”

instance Club.defined : ℒₛₑₜ-relation[V] Club via Club.dfn :=
  ⟨fun _ => by simp [Club, dfn]⟩

def Stationary (k Y : V) : Prop :=
  ∀ C, Club k C → ∃ i ∈ Y, i ∈ C

def Stationary.dfn : SetTheorySemisentence 2 :=
  “k Y. ∀ C, !Club.dfn k C → ∃ i ∈ Y, i ∈ C”

instance Stationary.defined : ℒₛₑₜ-relation[V] Stationary via Stationary.dfn :=
  ⟨fun _ => by simp [Stationary, dfn]⟩

instance Stationary.definable : ℒₛₑₜ-relation[V] Stationary :=
  Stationary.defined.to_definable

/-- An arbitrary set f codes the list by its bits ⟨b,i⟩ for i ∈ b.
Entries away from the lower triangle are ignored. -/
def Thin (Q Y : V) : Prop :=
  ∀ f, ∃ Z, Z ⊆ Y ∧ Locality.Homogeneous f Z ∧ Z ∈ Q

def Thin.dfn : SetTheorySemisentence 2 :=
  “Q Y. ∀ f, ∃ Z, Z ⊆ Y ∧ !Locality.homogeneousDef f Z ∧ Z ∈ Q”

instance Thin.defined : ℒₛₑₜ-relation[V] Thin via Thin.dfn :=
  ⟨fun _ => by simp [Thin, dfn]⟩

instance Thin.definable : ℒₛₑₜ-relation[V] Thin := Thin.defined.to_definable

/-- The strict lower triangle suffices for all challenges. -/
def ListCode (k f : V) : Prop :=
  ∀ z ∈ f, ∃ b ∈ k, ∃ i ∈ b, z = ⟨b,i⟩ₖ

theorem thin_iff_lists {k Y : V} [IsOrdinal k] (sub : Y ⊆ k) (Q : V) :
    Thin Q Y ↔
      ∀ f : V, ListCode k f → ∃ Z : V, Z ⊆ Y ∧ Locality.Homogeneous f Z ∧ Z ∈ Q := by
  constructor
  · exact fun t f _ => t f
  intro h f
  obtain ⟨g,hg⟩ := separation_exists f (fun z => ∃ b ∈ k, ∃ i ∈ b, z = ⟨b,i⟩ₖ)
    (by definability)
  obtain ⟨Z,s,c,p⟩ := h g (fun z hz => ((hg z).mp hz).2)
  have bits (a i : V) (ha : a ∈ Z) (hi : i ∈ a) : ⟨a,i⟩ₖ ∈ g ↔ ⟨a,i⟩ₖ ∈ f := by
    rw [hg]
    exact and_iff_left ⟨a,sub a (s a ha),i,hi,rfl⟩
  refine ⟨Z,s,?_,p⟩
  intro a ha b hb hab i hi
  have ord := IsOrdinal.of_mem (sub b (s b hb))
  exact ((bits a i ha hi).symm.trans (c a ha b hb hab i hi)).trans
    (bits b i hb (ord.transitive a hab i hi))

/-- Repeated thinning, starting at Q. -/
def roundSpec : Blueprint 2 where
  zero := “z k Q. z = Q”
  succ := “u z n k Q. ∀ Y, Y ∈ u ↔ Y ⊆ k ∧ !Thin.dfn z Y”

def roundRec : Construction V roundSpec where
  zero v := v 1
  succ v _ z := {Y ∈ ℘ (v 0) ; Thin z Y}
  zero_defined := ⟨fun _ => by simp [roundSpec]⟩
  succ_defined := ⟨fun _ => by simp [roundSpec, mem_ext_iff]⟩

def rounds (n k Q : V) : V := roundRec.result ![k,Q] n

instance rounds_defined : ℒₛₑₜ-function₃[V] rounds via roundSpec.resultDef := by
  constructor
  intro v
  have h := (roundRec (V := V)).result_defined.iff v
  dsimp only at h
  rw [Matrix.fun_eq_vec_two (fun x : Fin 2 => v x.succ.succ)] at h
  exact h

instance rounds_definable : ℒₛₑₜ-function₃[V] rounds := rounds_defined.to_definable

@[simp] theorem rounds_zero (k Q : V) : rounds 0 k Q = Q := roundRec.result_zero _

theorem rounds_succ {n : V} (hn : n ∈ (ω : V)) (k Q Y : V) :
    Y ∈ rounds (succ n) k Q ↔ Y ⊆ k ∧ Thin (rounds n k Q) Y := by
  rw [rounds, roundRec.result_succ _ hn]
  simp [roundRec, rounds]

def AllLengths (k Q Y : V) : Prop := ∀ n ∈ (ω : V), Y ∈ rounds n k Q

def AllLengths.dfn : SetTheorySemisentence 3 :=
  f“k Q Y. ∀ n ∈ !isω, Y ∈ !roundSpec.resultDef n k Q”

instance AllLengths.defined : ℒₛₑₜ-relation₃[V] AllLengths via AllLengths.dfn :=
  ⟨fun _ => by simp [AllLengths, dfn]⟩

instance AllLengths.definable : ℒₛₑₜ-relation₃[V] AllLengths :=
  AllLengths.defined.to_definable

theorem stationary_param (k : V) : ℒₛₑₜ-predicate (Stationary k) := by
  use (Rew.embSubsts ![&k, #0]) ▹ Stationary.dfn
  intro v
  simp [Function.comp_def, Matrix.comp_vecCons']

theorem lengths_param (k Q : V) : ℒₛₑₜ-predicate (AllLengths k Q) := by
  definability

/-- Start with stationarity, then allow all internal lengths of the next block. -/
def blockSpec : Blueprint 1 where
  zero := “z k. ∀ Y, Y ∈ z ↔ Y ⊆ k ∧ !Stationary.dfn k Y”
  succ := “u z b k. ∀ Y, Y ∈ u ↔ Y ⊆ k ∧ !AllLengths.dfn k z Y”

def blockRec : Construction V blockSpec where
  zero v := sep (℘ (v 0)) (Stationary (v 0)) (stationary_param _)
  succ v _ z := sep (℘ (v 0)) (AllLengths (v 0) z) (lengths_param _ _)
  zero_defined := ⟨fun _ => by simp [blockSpec, mem_ext_iff]⟩
  succ_defined := ⟨fun _ => by simp [blockSpec, mem_ext_iff]⟩

def blocks (b k : V) : V := blockRec.result ![k] b

instance blocks_defined : ℒₛₑₜ-function₂[V] blocks via blockSpec.resultDef := by
  constructor
  intro v
  simpa [blocks, Matrix.constant_eq_singleton] using (blockRec (V := V)).result_defined.iff v

instance blocks_definable : ℒₛₑₜ-function₂[V] blocks := blocks_defined.to_definable

@[simp] theorem blocks_zero (k Y : V) :
    Y ∈ blocks 0 k ↔ Y ⊆ k ∧ Stationary k Y := by
  rw [blocks, blockRec.result_zero]
  simp [blockRec]

theorem blocks_succ {b : V} (hb : b ∈ (ω : V)) (k Y : V) :
    Y ∈ blocks (succ b) k ↔ Y ⊆ k ∧ ∀ n ∈ (ω : V), Y ∈ rounds n k (blocks b k) := by
  rw [blocks, blockRec.result_succ _ hb]
  simp [blockRec, blocks, AllLengths]

/-- The two slots are in the order expected by Locality.reflect_bounded. -/
def Good (k b : V) : Prop :=
  Inaccessible k ∧ b ∈ (ω : V) ∧ k ∈ blocks b k

def good : SetTheorySemisentence 2 :=
  f“k b. !Inaccessible.dfn k ∧ b ∈ !isω ∧ k ∈ !blockSpec.resultDef b k”

instance good_defined : ℒₛₑₜ-relation[V] Good via good :=
  ⟨fun _ => by simp [good, Good]⟩

/-- Pure membership numeral, with no extra constant symbols. -/
def number : ℕ → SetTheorySemisentence 1
  | 0 => isEmpty
  | i + 1 => “r. ∃ p, !(number i) p ∧ !isSucc r p”

@[simp] theorem eval_number (i : ℕ) (v : Fin 1 → V) :
    (V ⊧/v (number i)) ↔ v 0 = ofNat i := by
  induction i generalizing v with
  | zero => simp [number, ofNat, isEmpty_iff_eq_empty]
  | succ i ih => simp [number, ih, ofNat]

/-- A proper class for each positive *external* block count. -/
def axiomAt (i : ℕ) : SetTheorySentence :=
  “∃ r, !(number (i+1)) r ∧ !(Locality.unbounded good) r”

theorem axiomAt_iff (i : ℕ) :
    (V↓[ℒₛₑₜ] ⊧ axiomAt i) ↔
      ∀ a : V, IsOrdinal a → ∃ k : V, a ∈ k ∧ Inaccessible k ∧ k ∈ blocks (ofNat (i+1)) k := by
  simp [axiomAt]
  have h : ofNat (i + 1) ∈ (ω : V) := ofNat_mem_ω _
  simp [Locality.unbounded, Good, h]
  constructor
  · intro e a oa
    obtain ⟨k,hk,_,ik,p⟩ := e a oa
    exact ⟨k,hk,ik,p⟩
  · intro e a oa
    obtain ⟨k,hk,ik,p⟩ := e a oa
    exact ⟨k,hk,ik.1,ik,p⟩

/-- One critical point suffices for a single positive external index. -/
theorem reflect_axiomAt {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : V → W} (hj : Elementary j) {k : W} (ik : Inaccessible k)
    (below : ∀ a : V, IsOrdinal a → j a ∈ k) (i : ℕ) (test : k ∈ blocks (ofNat (i+1)) k) :
    V↓[ℒₛₑₜ] ⊧ axiomAt i := by
  have pos : W ⊧/![k, j (ofNat (i+1))] good := by
    simp [hj.numeral, Good]
    exact ⟨ik,ofNat_mem_ω _,test⟩
  have h := Locality.reflect_param hj ik.1 below good _ pos
  simpa [axiomAt] using h

/-! ## The three bad-residual rules in the internal hierarchy -/

def Upward (k Q : V) : Prop :=
  ∀ X Y : V, X ⊆ Y → Y ⊆ k → X ∈ Q → Y ∈ Q

theorem rounds_upward {k Q : V} (p : Upward k Q) :
    ∀ n ∈ (ω : V), Upward k (rounds n k Q) := by
  apply naturalNumber_induction
  · unfold Upward
    definability
  · simpa
  · intro n hn _ X Y sub small hx
    obtain ⟨_,t⟩ := (rounds_succ hn k Q X).mp hx
    refine (rounds_succ hn k Q Y).mpr ⟨small, ?_⟩
    intro f
    obtain ⟨Z, hs, rest⟩ := t f
    exact ⟨Z, fun z hz => sub z (hs z hz), rest⟩

theorem blocks_upward (k : V) : ∀ b ∈ (ω : V), Upward k (blocks b k) := by
  apply naturalNumber_induction
  · unfold Upward
    definability
  · intro X Y sub small hx
    obtain ⟨_,t⟩ := (blocks_zero k X).mp hx
    refine (blocks_zero k Y).mpr ⟨small, ?_⟩
    intro C hc
    obtain ⟨i, hi, h⟩ := t C hc
    exact ⟨i,sub i hi,h⟩
  · intro b hb ih X Y sub small hx
    obtain ⟨_,t⟩ := (blocks_succ hb k X).mp hx
    exact (blocks_succ hb k Y).mpr
      ⟨small, fun n hn => rounds_upward ih n hn X Y sub small (t n hn)⟩

/-- A failed block yields a positive internal length before the restart. -/
theorem fail_limit {b k Y : V} (hb : b ∈ (ω : V)) (sub : Y ⊆ k)
    (bad : Y ∉ blocks (succ b) k) :
    ∃ m ∈ (ω : V), m ≠ 0 ∧ Y ∉ rounds m k (blocks b k) := by
  have fail : ¬ ∀ m ∈ (ω : V), Y ∈ rounds m k (blocks b k) :=
    fun p => bad ((blocks_succ hb k Y).mpr ⟨sub,p⟩)
  obtain ⟨m,hm,d⟩ := not_forall.mp fail |>.imp fun _ => not_imp.mp
  by_cases z : m = 0
  · subst m
    rw [rounds_zero] at d
    refine ⟨succ 0,ω_succ_closed zero_mem_ω,?_,?_⟩
    · exact (ne_of_mem (mem_succ_self _)).symm
    · intro t
      rw [rounds_succ zero_mem_ω, rounds_zero] at t
      obtain ⟨Z,hs,_,h⟩ := t.2 ∅
      exact d (blocks_upward k b hb _ _ hs sub h)
  · exact ⟨m,hm,z,d⟩

/-- A single formula for failure at the residual ω·b+n, with Y the current set. -/
def Failure (b n k Y : V) : Prop := Y ∉ rounds n k (blocks b k)

def Failure.dfn : SetTheorySemisentence 4 :=
  f“b n k Y. Y ∉ !roundSpec.resultDef n k (!blockSpec.resultDef b k)”

instance Failure.defined : ℒₛₑₜ-relation₄[V] Failure via Failure.dfn :=
  ⟨fun _ => by simp [Failure, dfn]⟩

theorem bad_list_iff {k Y n : V} (sub : Y ⊆ k) (hn : n ∈ (ω : V)) (b : V) :
    Failure b (succ n) k Y ↔
      ∃ f : V, ∀ Z : V, Z ⊆ Y → Locality.Homogeneous f Z → Failure b n k Z := by
  simp [Failure, rounds_succ hn, sub, Thin]

theorem bad_club_iff {k Y : V} (sub : Y ⊆ k) :
    Failure 0 0 k Y ↔ ∃ C : V, Club k C ∧ ∀ i ∈ Y, i ∉ C := by
  simp [Failure, sub, Stationary]

/-- Exactly the three witness choices, before any comparison with a copy.
They refer to one and the same formula at all internal residuals. -/
def rules : SetTheorySentence :=
  f“∀ k Y b n e, Y ⊆ k → b ∈ !isω → n ∈ !isω → !isEmpty e →
    (!Failure.dfn b (!succ.dfn n) k Y ↔
       ∃ f, ∀ Z, Z ⊆ Y → !Locality.homogeneousDef f Z → !Failure.dfn b n k Z) ∧
    (!Failure.dfn (!succ.dfn b) e k Y ↔
       ∃ m ∈ !isω, m ≠ e ∧ !Failure.dfn b m k Y) ∧
    (!Failure.dfn e e k Y ↔ ∃ C, !Club.dfn k C ∧ ∀ i ∈ Y, i ∉ C)”

theorem rules_in_Z : 𝗭 ⊢ rules := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  simp [rules, isEmpty_iff_eq_empty]
  intro k Y b n sub hb hn
  refine ⟨bad_list_iff sub hn b, ?_, bad_club_iff sub⟩
  have nz (m : U) : IsNonempty m ↔ m ≠ 0 := by
    rw [← not_isEmpty_iff_isNonempty, isEmpty_iff_eq_empty, zero_def]
  simp only [nz]
  change Failure (succ b) 0 k Y ↔ ∃ m ∈ (ω : U), m ≠ 0 ∧ Failure b m k Y
  simp only [Failure, rounds_zero]
  constructor
  · exact fail_limit hb sub
  · rintro ⟨m,hm,_,bad⟩ t
    exact bad (((blocks_succ hb k Y).mp t).2 m hm)

/-- The challenge f is independent of the copied relation F. After seeing F,
one can choose the two internal sets, and every subsequent copy respecting
agreement and the update retains the hit. -/
theorem fail_succ {k Y b n : V} [IsOrdinal k] (sub : Y ⊆ k) (hn : n ∈ (ω : V))
    (bad : Y ∉ rounds (succ n) k (blocks b k)) :
    ∃ f : V, ListCode k f ∧ ∀ (F : V → V → Prop) (bounds : V → Prop),
      Locality.Local bounds (fun _ => True) F → bounds (succ k) →
      ∃ A Z : V, (A ⊆ k ∧ ∀ i ∈ k, i ∈ A ↔ F k i) ∧ Locality.Update Y f A Z ∧
        Z ⊆ Y ∧ Locality.Homogeneous f Z ∧ Z ∉ rounds n k (blocks b k) ∧
        ∀ Y' A' Z' : V → Prop, (∀ i ∈ k, A' i ↔ i ∈ A) →
          (Z' k ↔ Y' k ∧ ∀ i ∈ k, F k i ↔ A' i) → Y' k → Z' k := by
  have miss : ¬ Thin (rounds n k (blocks b k)) Y :=
    fun t => bad ((rounds_succ hn k _ Y).mpr ⟨sub,t⟩)
  rw [thin_iff_lists sub] at miss
  obtain ⟨f,code,hf⟩ := not_forall.mp miss |>.imp fun _ => not_imp.mp
  refine ⟨f, code, ?_⟩
  intro F bounds loc atNext
  obtain ⟨A,Z,row,upd,s,h⟩ := Locality.step sub f loc atNext
  exact ⟨A,Z,row,upd,s,h,fun p => hf ⟨Z,s,h,p⟩,
    fun _ _ _ agree update hit => Locality.keepHit row.2 agree update hit⟩

/-- At zero, a disjoint club conflicts with the copied hit. Closure is
needed only at the critical point and agreement only below it. -/
theorem terminal {k Y : V} (sub : Y ⊆ k) (bad : Y ∉ rounds 0 k (blocks 0 k)) :
    ∃ C : V, Club k C ∧ (∀ i ∈ Y, i ∉ C) ∧
      ∀ Y' C' : V → Prop, (∀ i ∈ k, C' i ↔ i ∈ C) →
        ((∀ i ∈ k, ∃ j ∈ k, i ∈ j ∧ C' j) → C' k) →
        Y' k → (∀ i, Y' i → ¬ C' i) → False := by
  obtain ⟨C,hc,avoid⟩ := (bad_club_iff sub).mp bad
  exact ⟨C,hc,avoid,fun _ _ => Locality.clubEnd hc.2.1⟩

/-- Length zero is among the choices offered to the next block. -/
theorem blocks_lower {b k : V} (hb : b ∈ (ω : V)) :
    blocks (succ b) k ⊆ blocks b k := by
  intro Y h
  have e := ((blocks_succ hb k Y).mp h).2 0 zero_mem_ω
  simpa using e

/-- The scheme is increasing in strength, provably over Zermelo theory. -/
theorem axiomAt_lower {i j : ℕ} (le : i ≤ j) :
    𝗭 ⊢ axiomAt j 🡒 axiomAt i := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  apply Semantics.Imp.models_imply.mpr
  rw [axiomAt_iff, axiomAt_iff]
  intro h a oa
  obtain ⟨k,hk,ik,pos⟩ := h a oa
  refine ⟨k,hk,ik,?_⟩
  clear h
  induction le with
  | refl => exact pos
  | @step j _ ih =>
    exact ih (blocks_lower (ofNat_mem_ω (j + 1)) k pos)

end Cardinals.Triples.Iteration
