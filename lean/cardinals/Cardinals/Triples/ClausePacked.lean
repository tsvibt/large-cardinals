module

public import Cardinals.Triples.ClauseRecipes

/-!
# Compiler equations on every certified page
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

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

variable {E : RankTest L r} {le : r ≤ h} {F G : Signs (L.prod L) (1+1)}

theorem packed_recipes (small : r ≤ 1+1+1+1+1+1) (size : Enough D N)
    (start : Column t H B) (hb : (point t B H).val = base w)
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (fr : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n)) (extraL : Frame L d)
    (packed : Packed b N h (share (fields E (Tuples.answers F G) D h T d)))
    (hw : world (compile b) = w) (he : Syntax.height b = h)
    (up : F.Increasing (pairs R)) (down : G.Increasing (pairs R))
    (self : ∀ x a, R.rel x a a) :
    Recipes E le D b := by
  have litLaw := literals size f g fr packed hw
  subst w
  subst h
  have ins := (assemble small size start hb f g fr extraL).inputs packed (compiled b)
  suffices A : Kit b D E le F G R from kit_recipes A
  have enough' : Enough D (limit b) := by rw [packed.1]; exact size
  refine ⟨ins,enough',litLaw,up,down,self,?_,?_,small⟩
  · intro m hm
    unfold extra
    rw [packed.field (((lt1.trans lt2).trans lt3).trans lt4).le (hm.trans packed.1.le)]
    norm_num [share,mux]
    rw [field_extra]
    exact extraL
  intro u m du room lo
  have short := room.trans packed.1.le
  rw [packed.guard (du.depth.trans packed.1.le) (du.code.trans packed.1.le)]
  norm_num [share,mux]
  rw [field_guard]
  have fp := fr (m+1) short
  rw [width_next,domain_next] at fp
  have high := ((lt_add_one (allow b u)).le.trans (lt_add_one _).le).trans
    (ins.room.high du.code).le
  exact uniform (guardTest_def E) (fresh (domain L (width D m)) E) fp
    (fun _ _ => Iff.rfl) _ high lo


variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {A : Trial V}
    {C : Condition V m s} {F₀ : Page V}

theorem recipes (run : Realizes R N (restrict R ar N D C) A D b F₀) :
    Recipes A.E A.high D b := by
  have col := run.baseCol
  have size := run.bank.1.1
  obtain ⟨_,o,t,hb,hi,rfl,ok⟩ := run.seen.1
  let M := trial R ar t hb hi
  obtain ⟨T,d,baseFrame,tuples,packed⟩ := ok
  have one : Frame M.L d := (label_iff t hb d).mp baseFrame
  have frameAll : ∀ n ≤ N, Frame (domain M.L (width D n)) (frameAt T D n) :=
    fun n hn => (tuple_iff t hb _ _).mp (tuples n hn)
  rw [feed_eq R ar t hb hi] at packed
  let provider := fields M.E (Tuples.answers (firstSigns M) M.other) D M.h T d
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  have f := first_safe M
  have g := Cell.predecessor_safe M.t 5 M.B M.H M.hb (plain V) M.h col M.high M.two_lt
  have hw : world (compile b) = M.w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world M.E _ _ _ _ _)
  exact packed_recipes six size col M.hb f g frameAll one packed hw packed.2.1
    (first_increases M) (second M) (self M)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
