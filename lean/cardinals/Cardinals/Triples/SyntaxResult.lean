module

public import Cardinals.Triples.SyntaxCertificate
public import Cardinals.Triples.SyntaxEvaluate

/-!
# Meaning of the numeric certificate

Only the supplied input context and the signed outputs need to be
identified. Both rejection rows are verified directly from their
instruction words. This works for all syntactically legal nodes.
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
    {L K : Slots t (point t B H)}

structure Scope (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H h : V) where
  dom : Slots t (point t B H)
  ctx : RankTest dom h

variable {Z : Scope t B H (height b)}

def Result (b c n : V) (Z : Scope t B H (height b)) :=
  ∃ F : Signs Z.dom (rankAt b c), PairAt p b c n 11 12 F ∧ Safe Z.ctx F (charge (allow b c))

structure Site (b c n : V) (Z : Scope t B H (height b)) : Prop where
  hb : (point t B H).val = base (world p)
  common : Common b p c n
  fr : Frame Z.dom (frame b n)
  ctx : Data Z.ctx (hold b n)
  high : rankAt b c < height b

theorem Site.packet (s : Site b c n Z) {F : Signs Z.dom (rankAt b c)}
    (pair : PairAt p b c n 11 12 F) :
    Packet p (directory b c n) 0 (entry Z.ctx F (charge (allow b c))) := by
  obtain ⟨cost,ctx,pos,neg,kp,kn⟩ := listed b c n
  refine ⟨cost,s.high,?_,?_,?_,?_,?_⟩
  · rw [ctx]; exact (s.common.ctx.load s.fr s.ctx).stored s.fr
  · rw [pos]; exact pair.1.stored s.fr
  · rw [neg]; exact pair.2.stored s.fr
  · rw [kp]
    exact (s.common.posK.reject s.fr s.hb (byOffset (lt11.trans lt12)) pair.1).stored s.fr
  rw [kn]
  exact (s.common.negK.reject s.fr s.hb (byOffset (lt12.trans lt13)) pair.2).stored s.fr

theorem Site.iff_cert (s : Site b c n Z) : Result b c n Z ↔ Cert t B H b c n := by
  have read : ∀ i, RowOK p i (frame b n) (rankAt b c) ↔
      ∃ T : RankTest Z.dom (rankAt b c), Gives p i (frame b n) T :=
    fun _ => row_iff s.hb s.fr
  constructor
  · rintro ⟨F,pair,ok⟩
    exact ⟨(read _).mpr ⟨_,pair.1⟩,(read _).mpr ⟨_,pair.2⟩,(s.packet pair).iff_clear.mpr ok⟩
  rintro ⟨yes,no,clear⟩
  obtain ⟨Y,hy⟩ := (read _).mp yes
  obtain ⟨N,hn⟩ := (read _).mp no
  let F : Signs Z.dom (rankAt b c) := ⟨Y,N⟩
  have pair : PairAt p b c n 11 12 F := ⟨hy,hn⟩
  exact ⟨F,pair,(s.packet pair).iff_clear.mp clear⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
