module

public import Cardinals.Triples.MatrixDirectory

/-!
# One PA bound for rank and edge cost across an internal list

Use the same input allowance for every earlier operand. Padding a
rank costs one edge. The binary rule after padding dominates both
unary rules and the rank increment of two.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Signs
variable {a n i j k x m r B H h p w : V}

def charge (x : V) := binary (0+1+x)

instance charge_def : ℒₒᵣ-function₁[V] charge := by
  unfold charge Signs.binary
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·))
        · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
        apply DefinableFunction₂.comp (F := (· + ·))
        · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
        infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  infer_instance


theorem charge_bounds (x : V) :
    x+1+1 ≤ charge x ∧ unary (0+1+x) ≤ charge x := by
  have one (v : V) : v ≤ 0+1+v := by rw [add_comm]; exact le_self_add
  have u : unary (0+1+x) ≤ charge x :=
    (show unary (0+1+x) ≤ unary (0+1+x) + (0+1+x) from le_self_add).trans
      (lt_add_one _).le
  have step : x+1 ≤ 0+1+x := by rw [zero_add,add_comm]
  have more : x+1 ≤ 0+1+(0+1+x) := step.trans (one _)
  exact ⟨(add_le_add_left more 1).trans u,u⟩

def Scale (n a x : V) :=
  ∀ i < n, zget a i ≤ x ∧ ∃ y, zget a i = charge y ∧ ∀ j < i, zget a j ≤ y

instance Scale_def : ℒₒᵣ-relation₃[V] Scale := by
  unfold Scale
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₁.comp (F := charge); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := (· ≤ ·))
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance


theorem scale_exists : ∀ n : V, ∃ a x, Scale n a x := by
  refine Descent.induction ?_ ⟨0,0,by simp [Scale]⟩ ?_
  · apply Definable.exs
    apply Definable.exs
    apply DefinableRel₃.comp (P := Scale) <;> infer_instance
  rintro n ⟨a,x,ok⟩
  obtain ⟨d,old,last⟩ := snoc a n (charge x)
  have grow : x ≤ charge x :=
    ((lt_add_one x).le.trans (lt_add_one (x+1)).le).trans (charge_bounds x).1
  refine ⟨d,charge x,fun i hi => ?_⟩
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
  · obtain ⟨le,y,eq,prev⟩ := ok i lt
    rw [old i lt]
    exact ⟨le.trans grow,y,eq,fun j hj => by rw [old j (hj.trans lt)]; exact prev j hj⟩
  rw [last]
  exact ⟨le_rfl,x,rfl,fun j hj => by rw [old j hj]; exact (ok j hj).1⟩

theorem Scale.room (s : Scale n a x) (hi : i < n) (high : x < h) :
    ∃ y : V, (∀ j < i, zget a j ≤ y) ∧ y+1+1 < h ∧
      binary (0+1+y) ≤ zget a i ∧ unary (0+1+y) ≤ zget a i := by
  obtain ⟨le,y,eq,prev⟩ := s i hi
  rw [eq] at le ⊢
  exact ⟨y,prev,(charge_bounds y).1.trans_lt (le.trans_lt high),le_rfl,(charge_bounds y).2⟩

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {D : RankTest L h}
    {F : Signs L r} {G : Signs L j}

theorem join_at (base : Column t H B) (high : charge x < h)
    (rx : r ≤ x) (jx : j ≤ x) (mx : m ≤ x) (kx : k ≤ x)
    (f : Produces p F) (g : Produces p G) (fs : Safe D F m) (gs : Safe D G k) :
    Produces p ((F.raise rx).conj (G.raise jx)) ∧
      Safe D ((F.raise rx).conj (G.raise jx)) (charge x) := by
  have top := (charge_bounds x).1.trans_lt high
  have mid := (lt_add_one x).trans ((lt_add_one (x+1)).trans top)
  exact ⟨(f.raise rx).conj (g.raise jx),
    ((fs.weaken mx).pad base rx mid).conj ((gs.weaken kx).pad base jx mid) base top⟩

theorem bind_at {A : Signs (L.prod K) r} {E : RankTest (L.prod K) x}
    (base : Column t H B) (high : charge x < h)
    (rx : r ≤ x) (mx : m ≤ x) (l : Bounded L) (k' : Bounded K)
    (f : Produces p A) (e : Produce p E)
    (ok : Safe ((D.left K).both (E.raise (((lt_add_one x).le.trans
      (lt_add_one (x+1)).le).trans ((charge_bounds x).1.trans high.le)))) A m) :
    Produces p ((A.raise rx).existential E) ∧
      Safe D ((A.raise rx).existential E) (charge x) := by
  have top := (charge_bounds x).1.trans_lt high
  have mid := (lt_add_one x).trans ((lt_add_one (x+1)).trans top)
  refine ⟨(f.raise rx).existential e l k',?_⟩
  apply Safe.weaken (mk := (charge_bounds x).2)
  apply Safe.existential base top
  exact (ok.weaken mx).pad base rx mid

end Cardinals.Triples.Code.Internal.MatrixPA
end
