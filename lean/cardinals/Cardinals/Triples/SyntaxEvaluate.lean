module

public import Cardinals.Triples.SyntaxLayout
public import Cardinals.Triples.SyntaxDecode

/-!
# Evaluation of compound formulas

These equations hold on every legal query. For a universal or a
disjunction, the sign addresses are exchanged at both ends.
The rejection proof requires no availability assumption at the image.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {o : Labels (carrier (world p))} {L K : Slots t o}
    {A C : RankTest L r}
variable {P N : V} {F : Signs L (rankAt b u)} {G : Signs L (rankAt b v)}

def PairAt (p b c n P N : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {o : Labels (carrier w)} {L : Slots t o} {r : V} (F : Signs L r) :=
  Gives p (addr b c n P) (frame b n) F.pos ∧
  Gives p (addr b c n N) (frame b n) F.neg

theorem PairAt.flip {Y : Signs L r} (f : PairAt p b c n P N Y) :
    PairAt p b c n N P Y.flip := ⟨f.2,f.1⟩

structure Polarity (P N : V) : Prop where
  pos : 11 ≤ P
  neg : 11 ≤ N
  pmax : P < 16
  nmax : N < 16

theorem normal : Polarity (11 : V) 12 := ⟨le_rfl,lt11.le,fit11,fit12⟩
theorem dual : Polarity (12 : V) 11 := ⟨lt11.le,le_rfl,fit12,fit11⟩

theorem ConjBlock.eval (q : ConjBlock b p c n u v P N)
    (fr : Frame L (frame b n)) (hb : o.val = base (world p)) (pol : Polarity P N)
    (hn : n ≤ limit b) (uc : u < c) (vc : v < c)
    (ru : rankAt b u ≤ allow b c) (rv : rankAt b v ≤ allow b c)
    (l : PairAt p b u n P N F) (r : PairAt p b v n P N G) :
    PairAt p b c n P N ((F.raise ru).conj (G.raise rv)) := by
  have a1 := q.posL.copy fr ru (byCode uc hn pol.pmax) l.1
  have a2 := q.negL.copy fr ru (byCode uc hn pol.nmax) l.2
  have a3 := q.posR.copy fr rv (byCode vc hn pol.pmax) r.1
  have a4 := q.negR.copy fr rv (byCode vc hn pol.nmax) r.2
  have a5 := q.posPair.both fr (byOffset (((lt1.trans lt2).trans lt3).trans lt4)) (byOffset (lt3.trans lt4)) a1 a3
  have a6 := q.posK.reject fr hb (byOffset lt5) a5
  have a7 := q.leftK.reject fr hb (byOffset ((((lt2.trans lt3).trans lt4).trans lt5).trans lt6)) a2
  have a8 := q.rightK.reject fr hb (byOffset (((lt4.trans lt5).trans lt6).trans lt7)) a4
  have a9 := q.negPair.both fr (byOffset (lt7.trans lt8)) (byOffset lt8) a7 a8
  exact ⟨q.pos.reject fr hb (byOffset (((((lt6.trans lt7).trans lt8).trans lt9).trans lt10).trans_le pol.pos)) a6,
    q.neg.reject fr hb (byOffset ((lt9.trans lt10).trans_le pol.neg)) a9⟩

theorem BindBlock.eval {L K : Slots t (point t B H)}
    {Y : Signs (L.prod K) (rankAt b u)} {E : RankTest (L.prod K) (allow b c)}
    (q : BindBlock b p c n u P N) (fr : Frame L (frame b n))
    (fp : Frame (L.prod K) (frame b (n+1))) (fx : Frame K (extra b n))
    (hb : (point t B H).val = base (world p)) (pol : Polarity P N)
    (hn : n+1 ≤ limit b) (uc : u < c) (ru : rankAt b u ≤ allow b c)
    (guard : Data E (guardAt b n c)) (body : PairAt p b u (n+1) P N Y) :
    PairAt p b c n P N ((Y.raise ru).existential E) := by
  have a1 := q.posArg.copy fp ru (byCode uc hn pol.pmax) body.1
  have a2 := q.negArg.copy fp ru (byCode uc hn pol.nmax) body.2
  have a3 := q.guard.load fp guard
  have a4 := q.later.copy fp (lt_add_one _).le (byOffset lt3) a3
  have a5 := q.posPair.both fp (byOffset (lt3.trans lt4)) (byOffset (((lt1.trans lt2).trans lt3).trans lt4)) a3 a1
  have a6 := q.posSome.project fr fx (byOffset lt5) a5
  have a7 := q.posK.reject fr hb (byOffset lt6) a6
  have a8 := q.negK.reject fp hb (byOffset (((((lt2.trans lt3).trans lt4).trans lt5).trans lt6).trans lt7)) a2
  have a9 := q.negPair.both fp (byOffset ((((lt4.trans lt5).trans lt6).trans lt7).trans lt8)) (byOffset lt8) a4 a8
  have a10 := q.negSome.project fr fx (byOffset lt9) a9
  unfold PairAt Signs.existential
  rw [Signs.bind_eq,Signs.bind_eq]
  exact ⟨q.pos.reject fr hb (byOffset ((((lt7.trans lt8).trans lt9).trans lt10).trans_le pol.pos)) a7,
    q.neg.reject fr hb (byOffset (lt10.trans_le pol.neg)) a10⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
