module

public import Cardinals.Triples.SelectLowCopy

/-!
# Inserting a subset copy between the endpoints of a membership chain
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

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable {P : V → Prop} {ar : ℒₒᵣ-relation[V] Wire.rel} {t j : V}

/-- Keep the readings on the whole prefix including the subset parameter t.
Only the endpoints x and y have to bound space for the new label. -/
theorem Realized.insert_meet (real : Realized Wire.rel ar N D (cutCondition s) P)
    (size : Enough D N) (sat : Compositional N P) (room : probesFit N)
    (bd : hopCode+(0+1+1) ≤ N) (cost : meetCode+(1+1+1+1+1) ≤ N)
    (hx : x < s+1+1+1+l) (hu : u < s+1+1+1+l) (hv : v < s+1+1+1+l)
    (hy : y < s+1+1+1+l) (ht : t < s+1+1+1+l) (steps : Steps P x u v y)
    (agree : ∀ z, Tokens.Legal N (s+1+1+1+l) z →
      (P z ↔ Tokens.sat N (s+1+1+1+l) j ⟪z,0⟫)) :
    ∃ w, Complete N (s+1+1+1+l) j w ∧ Active Wire.rel ar N D
      (inside ((fixedCuts s l).both (lock N 0 (s+1+1+1+l) j)) meetCode (meetArgs hx hy ht) hx hy) w := by
  let a := s+1+1+1+l
  let C := fixedCuts s l
  let args := meetArgs hx hy ht
  have tc : Test Wire.rel ar N D C := (cutTest Wire.rel ar N D s).more le_self_add
  have op : Open Wire.rel N (restrict Wire.rel ar N D
      (inside (C.both (lock N 0 a j)) meetCode args hx hy)) := by
    intro h k
    obtain ⟨M,b,F₀,Y,run,high,path,view⟩ := real l h (k+1)
    have eq : Seen P N a D b F₀ := view
    have lockV : (lock N 0 a j).holds M D b F₀ := by
      apply (lock_iff run).mpr
      intro z ok
      exact ⟨fun yes => (view z ok).1.mp ((agree z ok).mpr yes),
        fun no => (view z ok).2.mp (mt (agree z ok).mp no)⟩
    have kept : Realizes Wire.rel N ((restrict Wire.rel ar N D C).both (lock N 0 a j))
        M D b F₀ := ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen,lockV⟩
    obtain ⟨Z,front,_⟩ := path.split_at (show blocks M.h (0+1+1) ≤ blocks M.h (k+1+1) from
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add zero_le le_rfl) le_rfl) zero_le)
    have space := eq.steps_gap run (run.seen.2.1 0 zero_le) front sat room bd hx hu hv hy steps
    obtain ⟨U,first,_⟩ := path.split_at (show blocks M.h (k+1) ≤ blocks M.h (k+1+1) from
      mul_le_mul_of_nonneg_left (lt_add_one _).le zero_le)
    obtain ⟨G,V',out,rest⟩ := place_inside kept ⟨cost,meet_sf⟩ args hx hy space first
    exact ⟨M,D,b,G,V',⟨out.rel,out.baseCol,out.bank,out.av,out.ledger,out.below,out.names,
      out.seen.1.1.1,⟨out.seen.1.1.2,out.seen.1.2⟩,out.seen.2⟩,high,rest⟩
  obtain ⟨w,next⟩ := start_active ((tc.locked j).between meetCode args hx hy) size op
  refine ⟨w,?_,next⟩
  obtain ⟨M,d,b,F₀,Y,rfl,run,_,path⟩ := next.2.2.1
  have old : Realizes Wire.rel N C M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,
      fun _ hi => run.ledger _ (hi.trans (lt_add_one _)),
      fun _ hi => run.below _ (hi.trans (lt_add_one _)),
      fun _ hi => run.names _ (hi.trans (lt_add_one a)),run.seen.2.1.1⟩
  exact exact_of_lock old run.seen.2.1.2 (k := 0) (by rw [zero_add]; exact path)

theorem Realized.low_copy_at (real : Realized Wire.rel ar N D (cutCondition s) P)
    (size : Enough D N) (sat : Compositional N P) (room : probesFit N)
    (bd : hopCode+(0+1+1) ≤ N) (cost : lowCode+(1+1+1) ≤ N)
    (hx : x < s+1+1+1+l) (hu : u < s+1+1+1+l) (hv : v < s+1+1+1+l)
    (hy : y < s+1+1+1+l) (ht : t < s+1+1+1+l) (steps : Steps P x u v y) :
    ∃ z, interp P 0 z y ∧ Intersection P x t z := by
  let a := s+1+1+1+l
  have cheap := meet_bound (low_test_budget cost)
  obtain ⟨j,_,agree⟩ := real.active (cutTest Wire.rel ar N D s) size l
  obtain ⟨w,same,next⟩ := real.insert_meet size sat room bd cheap hx hu hv hy ht steps agree
  obtain ⟨Q,real',truth,read⟩ := next.complete_model (zero_le.trans_lt (lt_add_one a)) room
  have keep (z) (ok : Tokens.Legal N a z) : P z ↔ Q z := by
    have ok' : Tokens.Legal N (a+1) z :=
      ⟨ok.1,ok.2.1,fun i => (ok.2.2 i).trans (lt_add_one a)⟩
    exact (agree z ok).trans (((same z ok).1.trans (same_sat ok ok' w 0)).trans (read z ok').symm)
  have root : Rooted ((fixedCuts s l).both (lock N 0 a j)) := fun _ _ _ _ h => h.1.1 0 zero_le
  have part := real'.intersection hx hy ht root room truth cheap
  have pos : ¬ Tagged Q y := by
    have fit : fitsAt N hopCode (0+1+1) := ⟨bd,hop_code_form⟩
    have hz : 0 < a := zero_le.trans_lt hx
    intro hit
    exact steps.h₃.2 ((sat.hop_meaning bd y).mp ((keep _ (fit.legal (((zero_below hz).cons hz).cons hy))).mpr
      ((truth.hop_meaning bd y).mpr hit)))
  have low := real'.low_meet hx hy ht truth room bd pos
  have fit : fitsAt N lowCode (1+1+1) := ⟨cost,by simpa [lowCode] using low_body_sf (V := V)⟩
  exact (sat.low_copy cost x y t).mp ((keep _ (fit.legal (copy_below hx hy ht))).mpr
    ((truth.low_copy cost x y t).mpr ⟨_,low,part⟩))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
