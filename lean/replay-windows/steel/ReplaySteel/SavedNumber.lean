module
public import ReplaySteel.Ledger

@[expose] public section
/-! Save before a move. Any new representative of the saved job
preserves both its remaining tests and its known tail. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V]

theorem insert_saved (U : Uniform.Spec (NatObj V)) (S p a w i Z : NatObj V) :
    ∃ T, Format.old (probe V) S T ∧ Uniform.saved (binary V) U T p a w i Z ∧
      ∀ q b v j Y, Uniform.saved (binary V) U T q b v j Y →
        Uniform.saved (binary V) U S q b v j Y ∨
          (i = j ∧ prefixKey p U.cap = prefixKey q U.cap ∧
           prefixKey a U.cap = prefixKey b U.cap ∧ prefixKey w U.N = prefixKey v U.N ∧ Z = Y) := by
  let tag (p a w i Z : NatObj V) := (probe V).pair i
    ((probe V).pair (prefixKey p U.cap) ((probe V).pair (prefixKey a U.cap)
      ((probe V).pair (prefixKey w U.N) Z)))
  obtain ⟨T,old,read⟩ := insert_digit S (tag p a w i Z)
  refine ⟨T,old,(read _).2 (.inr rfl),?_⟩
  intro q b v j Y h
  rcases (read (tag q b v j Y)).1 h with prior|e
  · exact .inl prior
  right
  have eq := e.symm
  unfold tag at eq
  rwa [addr_inj,addr_inj,addr_inj,addr_inj] at eq

theorem key_word {n w v : NatObj V} (e : prefixKey w n = prefixKey v n) :
    word n.val w.val = word n.val v.val :=
  (key_inj n.mem n.mem (word_mem _ w.val) (word_mem _ v.val) (congrArg NatObj.val e)).2

theorem saved_aliases (n d S p a w i Z : NatObj V) {s σ : V} (ha : PolicyCode n s σ a) :
    ∃ T, Format.old (probe V) S T ∧ ∀ L J H,
      let U := Uniform.Spec.mk n (capacity n d) d L J H
      Uniform.saved (binary V) U T p a w i Z ∧
      ∀ q b v j Y, Uniform.saved (binary V) U T q b v j Y →
        Uniform.saved (binary V) U S q b v j Y ∨
          (i = j ∧ Y = Z ∧ PolicyCode n s σ b ∧ word n.val v.val = word n.val w.val ∧
            ∀ u r, OutputDigits d n q u r ↔ OutputDigits d n p u r) := by
  obtain ⟨T,old,yes,read⟩ := insert_saved ⟨n,capacity n d,d,zero,zero,zero⟩ S p a w i Z
  refine ⟨T,old,fun _ _ _ => ⟨yes,?_⟩⟩
  intro q b v j Y h
  rcases read q b v j Y h with prior|⟨e,f,g,l,m⟩
  · exact .inl prior
  exact .inr ⟨e,m.symm,policy_congr (d := d) ha g,(key_word l).symm,output_congr f.symm⟩

theorem Tables.append_word {h : NatObj V} {U : Uniform.Spec (NatObj V)} (t : Tables h U)
    (i w Y : NatObj V) {r : V} (hr : r ∈ states i.val) (le : i ≤ U.D) :
    Uniform.add (binary V) U i (FullSuffix i h r) w Y ↔
      Y.val = suffix (succ i.val) h.val (push r (word U.N.val w.val)) ∅ := by
  rw [t.append_exact i w Y hr le,suffix_push i.mem h.mem,suffix_push i.mem h.mem,
    stream_key h.mem,t.horizon]
  have eq : columnKey h.val (cut (word (next h).val w.val) (succ h.val)) =
      prefixNumber w.val h.val := column_word (next h) w h (mem_succ.2 (.inr rfl))
  rw [eq]

def Child (U : Uniform.Spec (NatObj V)) (h i x Y : NatObj V)
    (F k c l B t S R s P m r : V) : Prop :=
  Y.val = suffix (succ i.val) h.val (push r (word U.N.val x.val)) ∅ ∧
    Continue U.N.val U.D.val F k c l B t S R s P i.val m r (word U.N.val x.val)

/-- The move obligations of Uniform.check with actual internal continuations.
The new save is chosen before branching on the numerical word. -/
theorem saved_step {h : NatObj V} {U : Uniform.Spec (NatObj V)} (tab : Tables h U)
    (p a w i A : NatObj V) (F k c l B t S R s P m r : V)
    (hi : i < U.D) (hr : r ∈ states i.val) (side : (probe V).digit a zero = true ↔ s = ∅)
    (win : WinsTail U.N.val U.D.val F (ctx (succ k) c l B t S R) (job s P i.val (succ m) r)) :
    ∃ T, Format.old (probe V) A T ∧
      Uniform.saved (binary V) U T p a w i (FullSuffix i h r) ∧
      ((probe V).digit a zero ≠ (probe V).digit i zero →
        ∃ x, ∀ Y, Uniform.add (binary V) U i (FullSuffix i h r) x Y →
          Child U h i x Y F k c l B t S R s P m r) ∧
      ((probe V).digit a zero = (probe V).digit i zero →
        ∀ x Y, Uniform.add (binary V) U i (FullSuffix i h r) x Y →
          Child U h i x Y F k c l B t S R s P m r) := by
  obtain ⟨T,old,yes,_⟩ := insert_saved U A p a w i (FullSuffix i h r)
  refine ⟨T,old,yes,?_⟩
  have bit : Bit a.val ∅ ↔ s = ∅ := (digit_true a zero).symm.trans side
  have par : (probe V).digit a zero = (probe V).digit i zero ↔
      (Bit a.val ∅ ↔ Bit i.val ∅) :=
    Bool.eq_iff_iff.trans (iff_congr (digit_true a zero) (digit_true i zero))
  rcases (numerical_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U.N.mem bit).1 win with
    ⟨ne,x,hx,ok⟩|⟨e,all⟩
  · exact ⟨fun _ => ⟨⟨x,hx⟩,fun Y add =>
      ⟨(tab.append_word _ _ _ hr hi.le).1 add,ok⟩⟩,fun eq => (ne (par.1 eq)).elim⟩
  exact ⟨fun ne => (ne (par.2 e)).elim,fun _ x Y add =>
    ⟨(tab.append_word _ _ _ hr hi.le).1 add,all _ x.mem⟩⟩

end
end ReplaySteel.Internal.Numerals
