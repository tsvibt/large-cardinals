module

public import Cardinals.Triples.TupleLiterals

/-!
# Compiling on the original trial

Construct the field provider before constructing the program. The
equations for the packed bank identify the program's world and height
with the original inputs. No scope, program or frame is a hypothesis.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax
variable {E : RankTest L r} {le : r ≤ h} {T b c : V}
    {F G : Signs (L.prod L) (1+1)}

def Verified (E : RankTest L r) (le : r ≤ h) (D b c n : V) :=
  (∃ Y : Signs (domain L (width D n)) (rankAt b c),
    PairAt (compile b) b c n 11 12 Y ∧
    Safe ((allTest E (width D n)).raise le) Y (charge (allow b c))) ∧
  ∀ S W a, Available t H h B S → Chain t h (charge (allow b c)) S W →
    Accepts L (width D n) (point t S 0) a → Every E (width D n) S a →
    (¬(bitAt b 11 ⟪c,n,S,a⟫ ∧ bitAt b 12 ⟪c,n,S,a⟫)) ∧
    (¬(bitAt b 13 ⟪c,n,S,a⟫ ∧ bitAt b 14 ⟪c,n,S,a⟫))

theorem verify_trial (small : r ≤ 1+1+1+1+1+1) (size : Enough D N) (start : Column t H B)
    (hb : (point t B H).val = base w)
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (fr : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n)) (extra : Frame L d)
    (packed : Packed b N h (share (fields E (answers F G) D h T d)))
    (world_eq : world (compile b) = w) (height_eq : Syntax.height b = h)
    (fit : c+n ≤ N) (sf : IsSemiformula ℒₛₑₜ n c) : Verified E le D b c n := by
  subst w
  subst h
  have raw := assemble small size start hb f g fr extra
  have ins := raw.inputs packed (compiled b)
  have ok : Fit b c n := fit.trans packed.1.ge
  exact ⟨ins.correct ok sf,fun _ _ _ av path valid held =>
    compiled_exclusions ins ok sf av path valid held⟩

def Compiled (E : RankTest L r) (le : r ≤ h) (F G : Signs (L.prod L) (1+1)) (N : V) :=
  ∃ D b, Enough D N ∧ limit b = N ∧ Syntax.height b = h ∧ world (compile b) = w ∧ Room b ∧
    LiteralLaw F G D b ∧
    ∀ c n, c+n ≤ N → IsSemiformula ℒₛₑₜ n c → Verified E le D b c n

theorem compile_domains (N : V) (small : r ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h → ∀ (L : Slots t (point t B H)) (le : r ≤ h)
      (E : RankTest L r) (F G : Signs (L.prod L) (1+1)),
      Column t H B → (point t B H).val = base w → Bounded L →
      Safe (twoQualified E le) F (0+1) → Safe (twoQualified E le) G (0+1) →
      Compiled E le F G N := by
  obtain ⟨bound,build⟩ := supply N
  refine ⟨bound,fun h high L le E F G start hb bd f g => ?_⟩
  obtain ⟨D,size⟩ := enough N
  obtain ⟨d,one⟩ := bd.frame hb
  obtain ⟨T,fr⟩ := frames bd hb (width D N)
  have framesAt : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n) := by
    intro n hn
    apply fr
    unfold width
    rw [add_comm (D+1),add_comm (D+1)]
    exact add_le_add_left hn _
  let provider := fields E (answers F G) D h T d
  have dg : ℒₒᵣ-function₁ provider := fields_def E (answers_def F G) D h T d
  obtain ⟨b,packed⟩ := build h high (share provider) (share_def dg)
  have hw : world (compile b) = w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world E _ _ _ _ _)
  exact ⟨D,b,size,packed.1,packed.2.1,hw,packed.2.2.1,literals size f g framesAt packed hw,fun c n fit sf =>
    verify_trial small size start hb f g framesAt one packed hw packed.2.1 fit sf⟩

theorem compile_on (N : V) (small : r ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h → ∀ (le : r ≤ h)
      (E : RankTest L r) (F G : Signs (L.prod L) (1+1)),
      Column t H B → (point t B H).val = base w → Bounded L →
      Safe (twoQualified E le) F (0+1) → Safe (twoQualified E le) G (0+1) →
      Compiled E le F G N := by
  obtain ⟨bound,go⟩ := compile_domains (t := t) (B := B) (H := H) N small
  exact ⟨bound,fun h hi => go h hi L⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
