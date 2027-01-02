module
public import ReplaySteel.OmegaBinary
public import Replay.Parameters

@[expose] public section
/-! Interpret each external formula by a definable predicate of the model.
Only individual coordinates of the assignment need be definable. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host Replay.Host.Arith
namespace ReplaySteel.Internal.Numerals
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {m : ℕ}

/-- The union of the possible first indices also gives zero for no hit. -/
def readIndex (w t : V) : V :=
  sUnion (sep omega fun i => i ⊆ t ∧ Bit w i ∧ ∀ j, j ∈ i → ¬ Bit w j)

@[defn] theorem dtReadIndex {w t : (Fin m → V) → V} (hw : DT w) (ht : DT t) :
    DT fun c => readIndex (w c) (t c) := by unfold readIndex; prove_def

theorem readIndex_eq (w t : NatObj V) : readIndex w.val t.val = (decode w t).val := by
  have spec (i : NatObj V) : First w t i ↔
      i.val ⊆ t.val ∧ Bit w.val i.val ∧ ∀ j, j ∈ i.val → ¬ Bit w.val j := by
    rw [First,digit_true]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
    · intro h j hj b
      let k : NatObj V := ⟨j,mem_omega_subset i.mem _ hj⟩
      exact Bool.false_ne_true ((h k hj).symm.trans ((digit_true w k).2 b))
    exact fun h j hj => Bool.eq_false_iff.mpr fun b => h _ hj ((digit_true w j).1 b)
  apply SetModel.ext
  intro x
  rw [readIndex,mem_sUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [mem_sep] at hi
    rw [decode_first w t ⟨i,hi.1⟩ ((spec _).2 hi.2)]
    exact hx
  intro hx
  unfold decode at hx
  split at hx
  · rename_i h
    exact ⟨_,by rw [mem_sep]; exact ⟨h.choose.mem,(spec _).1 h.choose_spec⟩,hx⟩
  exact (notMem_empty _ hx).elim

def value (ρ : ℕ → V) : Tm Empty → V
  | .var i => ρ i
  | .param p => p.elim
  | .zero => ∅
  | .next a => succ (value ρ a)
  | .add a b => addN (value ρ a) (value ρ b)
  | .mul a b => times (value ρ a) (value ρ b)
  | .power a => powTwo (value ρ a)
  | .key a b => key (value ρ b) (word (value ρ b) (value ρ a))
  | .dec a b => readIndex (value ρ a) (value ρ b)

theorem dtValue (a : Tm Empty) {ρ : (Fin m → V) → ℕ → V}
    (h : ∀ i, DT fun c => ρ c i) : DT fun c => value (ρ c) a := by
  induction a with
  | var i => exact h i
  | param p => exact p.elim
  | zero => exact DT.const _
  | next _ ih => exact DT.succ ih
  | power _ ih => exact dtPowTwo ih
  | add _ _ ih jh => exact DT.addN ih jh
  | mul _ _ ih jh => exact dtTimes ih jh
  | key _ _ ih jh => exact dtKey jh (dtWord jh ih)
  | dec _ _ ih jh => exact dtReadIndex ih jh

theorem value_eq (ρ : ℕ → NatObj V) (a : Tm Empty) :
    value (NatObj.val ∘ ρ) a = (a.eval (binary V) Empty.elim ρ).val := by
  induction a with
  | param p => exact p.elim
  | var | zero => rfl
  | next _ ih | power _ ih => rw [value,ih]; rfl
  | add _ _ ih jh | mul _ _ ih jh | key _ _ ih jh => rw [value,ih,jh]; rfl
  | dec _ _ ih jh => rw [value,ih,jh,readIndex_eq]; rfl

def holds (ρ : ℕ → V) : Fm Empty → Prop
  | .lt a b => value ρ a ∈ value ρ b
  | .eq a b => value ρ a = value ρ b
  | .bit b w i => Bit (value ρ w) (value ρ i) ↔ b = true
  | .same w v i j => Bit (value ρ w) (value ρ i) ↔ Bit (value ρ v) (value ρ j)
  | .neg p => ¬ holds ρ p
  | .conj p q => holds ρ p ∧ holds ρ q
  | .imp p q => holds ρ p → holds ρ q
  | .all p => ∀ x, x ∈ (omega : V) → holds (Arith.push x ρ) p
  | .ex p => ∃ x, x ∈ (omega : V) ∧ holds (Arith.push x ρ) p

omit [IsZFC V] in
/-- Weakening and binding one new coordinate in the finite context. -/
theorem dtBind {ρ : (Fin m → V) → ℕ → V} (h : ∀ i, DT fun c => ρ c i) :
    ∀ i, DT fun c : Fin (m+1) → V => Arith.push (c (Fin.last m)) (ρ (Fin.init c)) i
  | 0 => DT.var _
  | i+1 => DT.comp_init (h i)

theorem dpHolds (p : Fm Empty) {ρ : (Fin m → V) → ℕ → V}
    (h : ∀ i, DT fun c => ρ c i) : DP fun c => holds (ρ c) p := by
  induction p generalizing m with
  | lt a b => exact DP.mem (dtValue a h) (dtValue b h)
  | eq a b => exact DP.eq (dtValue a h) (dtValue b h)
  | bit b w i => exact (dpBit (dtValue w h) (dtValue i h)).iff (DP.const _)
  | same w v i j =>
    exact (dpBit (dtValue w h) (dtValue i h)).iff
      (dpBit (dtValue v h) (dtValue j h))
  | neg _ ih => exact (ih h).not
  | conj _ _ ih jh => exact (ih h).and (jh h)
  | imp _ _ ih jh => exact (ih h).imp (jh h)
  | all p ih =>
    apply DP.all (P := fun c x => x ∈ (omega : V) → holds (Arith.push x (ρ c)) p)
    exact (DP.mem (DT.var _) (DT.const _)).imp (ih (dtBind h))
  | ex p ih =>
    apply DP.ex (P := fun c x => x ∈ (omega : V) ∧ holds (Arith.push x (ρ c)) p)
    exact (DP.mem (DT.var _) (DT.const _)).and (ih (dtBind h))

theorem holds_push (ρ : ℕ → NatObj V) (x : NatObj V) (p : Fm Empty) :
    holds (Arith.push x.val (NatObj.val ∘ ρ)) p ↔ holds (NatObj.val ∘ Arith.push x ρ) p := by
  have e : Arith.push x.val (NatObj.val ∘ ρ) = NatObj.val ∘ Arith.push x ρ := by
    funext i; cases i <;> rfl
  rw [e]

theorem holds_eval (ρ : ℕ → NatObj V) (p : Fm Empty) :
    holds (NatObj.val ∘ ρ) p ↔ p.eval (binary V) Empty.elim ρ := by
  induction p generalizing ρ with
  | lt => rw [holds,value_eq,value_eq]; rfl
  | eq =>
    rw [holds,value_eq,value_eq,Fm.eval]
    exact ⟨NatObj.ext,congrArg NatObj.val⟩
  | bit =>
    simp only [holds,value_eq,← digit_true,Fm.eval]
    exact Bool.eq_iff_iff.symm
  | same =>
    simp only [holds,value_eq,← digit_true,Fm.eval]
    exact Bool.eq_iff_iff.symm
  | neg _ ih => exact not_congr (ih ρ)
  | conj _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | imp _ _ ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all p ih =>
    rw [holds,Fm.eval]
    exact ⟨fun h x => (ih _).1 ((holds_push ρ x p).1 (h _ x.mem)),
      fun h x hx => (holds_push ρ ⟨x,hx⟩ p).2 ((ih _).2 (h _))⟩
  | ex p ih =>
    rw [holds,Fm.eval]
    constructor
    · rintro ⟨x,hx,t⟩
      exact ⟨⟨x,hx⟩,(ih _).1 ((holds_push ρ ⟨x,hx⟩ p).1 t)⟩
    rintro ⟨x,t⟩
    exact ⟨_,x.mem,(holds_push ρ x p).2 ((ih _).2 t)⟩

theorem binary_scheme (V : Type) [L.Structure V] [IsZFC V] : Arith.Scheme (binary V) := by
  intro p ρ hz hs x
  let P := fun i => holds (Arith.push i (NatObj.val ∘ ρ)) p
  have e (y : NatObj V) : P y.val ↔ p.eval (binary V) Empty.elim (Arith.push y ρ) :=
    (holds_push ρ y p).trans (holds_eval _ p)
  apply (e x).1
  refine omega_induction (P := P) ?_ ((e zero).2 hz) ?_ x.mem
  · apply dpHolds p (ρ := fun c : Fin 1 → V => Arith.push (c 0) (NatObj.val ∘ ρ))
    rintro (_|i)
    · exact DT.var 0
    exact DT.const _
  intro i hi t
  exact (e (next ⟨i,hi⟩)).2 (hs _ ((e ⟨i,hi⟩).1 t))

end
end ReplaySteel.Internal.Numerals
